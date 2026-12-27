import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s26573 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116978477548503068) (lf 155653) (lf 155653)) (node (lf 12148056197) (lf 1035930175990972474) (lf 12148056197) (lf 12148056197)) (node (lf 113263053914246) (lf 1130514567211335702) (lf 113263053914246) (lf 113263053914246)) (node (lf 991351) (lf 1071961177267748926) (lf 991351) (lf 991351))) (node (node (lf 95118293082253) (lf 954857684640301100) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693858444) (lf 15435874376) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916691) (lf 1130507971886301232) (lf 14295916691) (lf 14295916691)) (lf 3260685)) (node (node (lf 12147925125) (lf 1116991671688036404) (lf 12147925125) (lf 12147925125)) (node (lf 1482805) (lf 8855473099850629562452) (lf 1482805) (lf 1482805)) (node (lf 15101321437) (lf 666607518621007880) (lf 15101321437) (lf 15101321437)) (lf 1026906483658555403)) (node (node (lf 1302559) (lf 954863182198439990) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 134702523547656) (lf 4362592303) (lf 4362592303)) (node (lf 60480320979018) (lf 7305793435686459179020) (lf 60480320979018) (lf 60480320979018)) (lf 15435874315))) (node (node (node (lf 1335443) (lf 136349911810076) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 981890277923455040) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 1103500666699710496) (lf 1663051) (lf 1663051)) (node (lf 141303956054201) (lf 130854232637544) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1302663) (lf 11543593004) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 126450951569480) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834406084) (lf 138003608961118) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3178785)) (node (node (lf 10134659209) (lf 125356405981236) (lf 10134659209) (lf 10134659209)) (node (lf 531458844581576726) (lf 126459138850916) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 7181459491) (lf 7453232278088559411208) (lf 7181459491) (lf 7181459491)) (lf 98965107064884)) (node (node (lf 14966841503) (lf 12214681654) (lf 14966841503) (lf 14966841503)) (node (lf 35738356162593) (lf 1103463281961631756) (lf 35738356162593) (lf 35738356162593)) (node (lf 7449927759) (lf 882787997316579350) (lf 7449927759) (lf 7449927759)) (lf 1117015861950873696))) (node (node (node (lf 10000375941) (lf 7822230229749414133804) (lf 10000375941) (lf 10000375941)) (node (lf 101166882259080) (lf 136352327729216) (lf 101166882259080) (lf 101166882259080)) (node (lf 5167939596) (lf 1130525563267301412) (lf 5167939596) (lf 5167939596)) (node (lf 1941725) (lf 909835983359918150) (lf 1941725) (lf 1941725))) (node (node (lf 1187981) (lf 1080958476085968940) (lf 1187981) (lf 1187981)) (node (lf 11879702701) (lf 868428) (lf 11879702701) (lf 11879702701)) (node (lf 52232909905995) (lf 1103500669115629636) (lf 52232909905995) (lf 52232909905995)) (lf 3178801)) (node (node (lf 14564139145) (lf 9150620987438333214772) (lf 14564139145) (lf 14564139145)) (node (lf 12416639157) (lf 8855473103149164445786) (lf 12416639157) (lf 12416639157)) (node (lf 1099008066820260004) (lf 7305766411889671651336) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1116994970222805003)) (node (node (lf 106113677893777) (lf 9150620988537844842550) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033730115) (lf 137998105378828) (lf 5033730115) (lf 5033730115)) (node (lf 17248952559) (lf 891800694129475616) (lf 17248952559) (lf 17248952559)) (lf 810733699665920028))) (node (node (node (lf 1188959098322862084) (lf 837764095804915756) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1417261) (lf 116553870311496) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 1103512761730449446) (lf 16040714439) (lf 16040714439)) (lf 3187075)) (node (node (lf 1220629) (lf 864790089333997620) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 125358553464916) (lf 3691421747) (lf 3691421747)) (node (lf 1826911) (lf 134704670769240) (lf 1826911) (lf 1826911)) (lf 3342697)) (node (node (lf 119857371906194) (lf 7822284278442500816950) (lf 119857371906194) (lf 119857371906194)) (node (lf 2039993) (lf 1117019159479009382) (lf 2039993) (lf 2039993)) (node (lf 1108016365720617126) (lf 1071931485487693832) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 125351037075467)) (node (node (lf 15235113123) (lf 1116994970222919738) (lf 15235113123) (lf 15235113123)) (node (lf 55531042054213) (lf 1103490770289606676) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056439) (lf 972868785957175334) (lf 2056439) (lf 2056439)) (lf 819740901202378780)))) (node (node (node (node (lf 286731) (lf 1116978477548535836) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 1116994970223198266) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177349128326) (lf 137998776467478) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974903) (lf 972886383511928902) (lf 974903) (lf 974903))) (node (node (lf 94567664820356) (lf 1035922479140929580) (lf 94567664820356) (lf 94567664820356)) (node (lf 4228259887) (lf 1008926169741606984) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 1103500667773452336) (lf 1744981) (lf 1744981)) (lf 3244303)) (node (node (lf 117108525670533) (lf 1026919677798481972) (lf 117108525670533) (lf 117108525670533)) (node (lf 29140413874196) (lf 9150666041026793046100) (lf 29140413874196) (lf 29140413874196)) (node (lf 15101305049) (lf 675614717875765256) (lf 15101305049) (lf 15101305049)) (lf 1008900880973791243)) (node (node (lf 4228112407) (lf 1035927976699068470) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405495) (lf 1103489669972656136) (lf 106115691405495) (lf 106115691405495)) (node (lf 16175177957) (lf 972878684514615316) (lf 16175177957) (lf 16175177957)) (lf 16644104312))) (node (node (node (lf 872488965) (lf 8486511165991677591580) (lf 872488965) (lf 872488965)) (node (lf 11208532105) (lf 116561118134336) (lf 11208532105) (lf 11208532105)) (node (lf 58829979639883) (lf 1130534359092019232) (lf 58829979639883) (lf 58829979639883)) (node (lf 1121531563521802424) (lf 891817186803892286) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1695903) (lf 8486484153190006341676) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 136347495776328) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834291348) (lf 138004682702958) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3178789)) (node (node (lf 12416376969) (lf 8265123228703135580212) (lf 12416376969) (lf 12416376969)) (node (lf 105015777091735) (lf 15435907174) (lf 105015777091735) (lf 105015777091735)) (node (lf 15504007363) (lf 7453250292487068925960) (lf 15504007363) (lf 15504007363)) (lf 1116991671687872523)) (node (node (lf 53330676293661) (lf 8486484158687564480566) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362469408) (lf 1130493675819008012) (lf 4362469408) (lf 4362469408)) (node (lf 131957436235982) (lf 972859989864153110) (lf 131957436235982) (lf 131957436235982)) (lf 131948912394251))) (node (node (node (lf 13221666949) (lf 819749695013699628) (lf 13221666949) (lf 13221666949)) (node (lf 58827831877675) (lf 8855419045659984740416) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 1130496976098770982) (lf 7449731147) (lf 7449731147)) (node (lf 7449862207) (lf 8781650089261079969866) (lf 7449862207) (lf 7449862207))) (node (node (lf 1319057) (lf 819754093060210740) (lf 1319057) (lf 1319057)) (node (lf 16174686383) (lf 119853881704524) (lf 16174686383) (lf 16174686383)) (node (lf 6107578442) (lf 1103512763743715396) (lf 6107578442) (lf 6107578442)) (lf 3309873)) (node (node (lf 972878684649324680) (lf 7084387493895012302902) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 136902151184567) (lf 1026943867457142880) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892455) (lf 7305793433487435923464) (lf 1892455) (lf 1892455)) (lf 981890277923356683)) (node (node (lf 15101075617) (lf 105565599039546) (lf 15101075617) (lf 15101075617)) (node (lf 14161584323) (lf 1130491477332590612) (lf 14161584323) (lf 14161584323)) (node (lf 1153054011731837104) (lf 8781505953182282924068) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 8043591149838238384156))) (node (node (node (lf 1188989885118226438) (lf 7822284272944942678060) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 26941055082509) (lf 126450682921032) (lf 26941055082509) (lf 26941055082509)) (node (lf 16107962574) (lf 138001058709546) (lf 16107962574) (lf 16107962574)) (lf 3285391)) (node (node (lf 46732801187861) (lf 8412580087702768582708) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959873587) (lf 136353669906516) (lf 3959873587) (lf 3959873587)) (node (lf 12913153249393756454942) (lf 1130534363252768862) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3219847)) (node (node (lf 1286173) (lf 864791191127326774) (lf 1286173) (lf 1286173)) (node (lf 4161232946) (lf 1130480481410842632) (lf 4161232946) (lf 4161232946)) (node (lf 57731273498697) (lf 7010528436916257636364) (lf 57731273498697) (lf 57731273498697)) (lf 136348502523980)) (node (node (lf 55528357404707) (lf 8486457139288823463994) (lf 55528357404707) (lf 55528357404707)) (node (lf 125358554259650) (lf 134700107366420) (lf 125358554259650) (lf 125358554259650)) (node (lf 2056419) (lf 1071957877793341482) (lf 2056419) (lf 2056419)) (lf 7822284264148849655836)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848890023739420) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 981890277923422272) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333745223) (lf 1130496975696117792) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781943) (lf 972888582535184458) (lf 16577781943) (lf 16577781943))) (node (node (lf 385035) (lf 8412670155297269645356) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 1035951066443415624) (lf 7449468971) (lf 7449468971)) (node (lf 48384216547396) (lf 1130534360165761072) (lf 48384216547396) (lf 48384216547396)) (lf 3195157)) (node (node (lf 10256632915856606773254) (lf 116560312827956) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1098979476296319124) (lf 14630600794) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 141302345441441) (lf 8191075019440519381000) (lf 141302345441441) (lf 141302345441441)) (lf 1116987273641295883)) (node (node (lf 10805829783) (lf 8265096208204882935862) (lf 10805829783) (lf 10805829783)) (node (lf 105015911309471) (lf 1130514566271811592) (lf 105015911309471) (lf 105015911309471)) (node (lf 1957999) (lf 7969885233938512265236) (lf 1957999) (lf 1957999)) (lf 1008926169741606923))) (node (node (node (lf 1409392645) (lf 1026906484061798428) (lf 1409392645) (lf 1409392645)) (node (lf 12416589989) (lf 954868681233039424) (lf 12416589989) (lf 12416589989)) (node (lf 13826089154) (lf 1130500274499485732) (lf 13826089154) (lf 13826089154)) (node (lf 2105595) (lf 1071961172301643838) (lf 2105595) (lf 2105595))) (node (node (lf 1140957193) (lf 8486511174787770613804) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446959) (lf 1026937269984591948) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526426865737) (lf 1130514569895690302) (lf 66526426865737) (lf 66526426865737)) (lf 3211559)) (node (node (lf 12416458901) (lf 1008905279691817012) (lf 12416458901) (lf 12416458901)) (node (lf 135802505322663) (lf 16643981418) (lf 135802505322663) (lf 135802505322663)) (node (lf 57731139264549) (lf 792708308187611144) (lf 57731139264549) (lf 57731139264549)) (lf 1008906378532012043)) (node (node (lf 87046201075363972919820304) (lf 8412724203990356328502) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115288670369) (lf 1103478675124649996) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407076245678) (lf 7305703374689027883040) (lf 131407076245678) (lf 131407076245678)) (lf 6715389547731715719196))) (node (node (node (lf 188423) (lf 8043600165833586163756) (lf 188423) (lf 188423)) (node (lf 90068884532267569981440010) (lf 1026926275271098432) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695947) (lf 1103489671985922086) (lf 1695947) (lf 1695947)) (lf 7382745150)) (node (node (lf 5570207763) (lf 8412535051706494795828) (lf 5570207763) (lf 5570207763)) (node (lf 106114751766673) (lf 1035953265466703948) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569931) (lf 1130525565549002822) (lf 14698569931) (lf 14698569931)) (lf 3227975)) (node (node (lf 12550660253) (lf 102266795671606) (lf 12550660253) (lf 12550660253)) (node (lf 12953526453) (lf 1117015860944126048) (lf 12953526453) (lf 12953526453)) (node (lf 61029808136231) (lf 8781532959386884407304) (lf 61029808136231) (lf 61029808136231)) (lf 1105992)) (node (node (lf 2885984291) (lf 9150449853951027707962) (lf 2885984291) (lf 2885984291)) (node (lf 15235342531) (lf 1103475377126588436) (lf 15235342531) (lf 15235342531)) (node (lf 811091) (lf 101166210678822) (lf 811091) (lf 811091)) (lf 9150395794262824747036))) (node (node (node (lf 614411) (lf 9150449846254446313516) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 1026937269984591944) (lf 97318390292621) (lf 97318390292621)) (node (lf 16107962512) (lf 1130514568553513002) (lf 16107962512) (lf 16107962512)) (lf 3178761)) (node (node (lf 12147925139) (lf 98961147363380) (lf 12147925139) (lf 12147925139)) (node (lf 12148170915) (lf 8412724220483030745172) (lf 12148170915) (lf 12148170915)) (node (lf 123160269275294) (lf 7305541231908302716936) (lf 123160269275294) (lf 123160269275294)) (lf 126452897726475)) (node (node (lf 1946320908) (lf 12214403126) (lf 1946320908) (lf 1946320908)) (node (lf 12819325099) (lf 1130485978969063432) (lf 12819325099) (lf 12819325099)) (node (lf 66528037642341) (lf 7453277316283856453644) (lf 66528037642341) (lf 66528037642341)) (lf 1026937272333533268)) (node (node (lf 11611185315) (lf 126456320278586) (lf 11611185315) (lf 11611185315)) (node (lf 125358554259588) (lf 1130493676490096662) (lf 125358554259588) (lf 125358554259588)) (node (lf 1859763) (lf 972878686393663536) (lf 1859763) (lf 1859763)) (lf 9150449837458353291292)))) (node (node (node (node (lf 1597573) (lf 125354795368476) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 1080969471201968192) (lf 15503515811) (lf 15503515811)) (node (lf 48933166948361) (lf 1103489671583268896) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528373178456) (lf 118759604682840) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 1187975) (lf 119858310889516) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 1035953265466703944) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530437) (lf 138001998348358) (lf 119311307530437) (lf 119311307530437)) (lf 3227927)) (node (node (lf 12282159251) (lf 954862084163272756) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 126458870415456) (lf 1499191) (lf 1499191)) (node (lf 6913040483) (lf 7453223270889304653832) (lf 6913040483) (lf 6913040483)) (lf 12080021515)) (node (node (lf 1564831) (lf 119858981978166) (lf 1564831) (lf 1564831)) (node (lf 864796144299262110) (lf 134699302060040) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7584211023) (lf 999880488116797460) (lf 7584211023) (lf 7584211023)) (lf 1026943867054456843))) (node (node (node (lf 4630814725) (lf 9150666010240467468316) (lf 4630814725) (lf 4630814725)) (node (lf 101166882275492) (lf 125357211287616) (lf 101166882275492) (lf 101166882275492)) (node (lf 42336231399437) (lf 1130511269615927332) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105581) (lf 972885278631592004) (lf 2105581) (lf 2105581))) (node (node (lf 3288473609) (lf 1026915280154820652) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446929) (lf 14630469708) (lf 62126769446929) (lf 62126769446929)) (node (lf 16711885013) (lf 138001460822078) (lf 16711885013) (lf 16711885013)) (lf 3162411)) (node (node (lf 14564139157) (lf 1026919678201331764) (lf 14564139157) (lf 14564139157)) (node (lf 9076626847213796245654) (lf 8855446081551400173658) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 55531914428452) (lf 999900281473581064) (lf 55531914428452) (lf 55531914428452)) (lf 102261695397895)) (node (node (lf 15100813471) (lf 8855464076158700388406) (lf 15100813471) (lf 15100813471)) (node (lf 1153027620231053472) (lf 1103489670241091596) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 62129789796400) (lf 7305766425083811184672) (lf 62129789796400) (lf 62129789796400)) (lf 8412490002516081475612))) (node (node (node (lf 1237127) (lf 819749697295401004) (lf 1237127) (lf 1237127)) (node (lf 95669055742114) (lf 9150620994035402981440) (lf 95669055742114) (lf 95669055742114)) (node (lf 13893198023) (lf 1103500667102363686) (lf 13893198023) (lf 13893198023)) (lf 17248952545)) (node (node (lf 12013723795) (lf 9150404814656219037748) (lf 12013723795) (lf 12013723795)) (node (lf 16174817457) (lf 136347495776332) (lf 16174817457) (lf 16174817457)) (node (lf 14832853149) (lf 1130525565817438282) (lf 14832853149) (lf 14832853149)) (lf 3342675)) (node (node (lf 14698373277) (lf 837769593363054646) (lf 14698373277) (lf 14698373277)) (node (lf 16711622837) (lf 1080989262411546724) (lf 16711622837) (lf 16711622837)) (node (lf 1108016365720846534) (lf 909801898499457032) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 9060565064)) (node (node (lf 12013838499) (lf 1008908577555415098) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 138001058529300) (lf 1613893) (lf 1613893)) (node (lf 2023669) (lf 855775195645329446) (lf 2023669) (lf 2023669)) (lf 7822239228152575868956))) (node (node (node (lf 80999653353768227677749252) (lf 1026915279751938092) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 1117009263874179144) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5704933395) (lf 138000118644778) (lf 5704933395) (lf 5704933395)) (lf 3326217)) (node (node (lf 117110136283283) (lf 1026919677798449204) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388627) (lf 8486529211176512684116) (lf 12282388627) (lf 12282388627)) (node (lf 6510329944) (lf 7231790284410349322248) (lf 6510329944) (lf 6510329944)) (lf 864776894657298443)) (node (node (lf 14832378013) (lf 1035927976699035702) (lf 14832378013) (lf 14832378013)) (node (lf 35738356244535) (lf 1103473177297993736) (lf 35738356244535) (lf 35738356244535)) (node (lf 13282196226605860028488) (lf 7231979437793722482700) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 14630469643)) (node (node (lf 125906229436579) (lf 1008908578226700346) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217785703672605851654) (lf 138001058545686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007269) (lf 972874283515314224) (lf 2007269) (lf 2007269)) (lf 1026906483658915868))))) (node (node (node (node (node (lf 286725) (lf 10469605404) (lf 286725) (lf 286725)) (node (lf 15369412773) (lf 8855473085556978401338) (lf 15369412773) (lf 15369412773)) (node (lf 1035941177349128326) (lf 1103500666028621846) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121147495) (lf 891820490707484740) (lf 8121147495) (lf 8121147495))) (node (node (lf 95118293049477) (lf 11543347244) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 868424) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 1103489672657010736) (lf 14698569923) (lf 14698569923)) (lf 3293453)) (node (node (lf 14295408773) (lf 954862082686812212) (lf 14295408773) (lf 14295408773)) (node (lf 29140480991253) (lf 9150621005030519259220) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101321433) (lf 7231799291609604079624) (lf 15101321433) (lf 15101321433)) (lf 85769020735499)) (node (node (lf 2214846487) (lf 12214435894) (lf 2214846487) (lf 2214846487)) (node (lf 4362592287) (lf 138001058430984) (lf 4362592287) (lf 4362592287)) (node (lf 60480320978986) (lf 891789699013197836) (lf 60480320978986) (lf 60480320978986)) (lf 868363))) (node (node (node (lf 1597587) (lf 8855419025868775440412) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 1008911876090331200) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829040083011) (lf 1130525562998865952) (lf 58829040083011) (lf 58829040083011)) (node (lf 1153058410315284696) (lf 7969876249829001691198) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1433735) (lf 131952938975276) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 1080990361923141704) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834406036) (lf 16443179112) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3211553)) (node (node (lf 14563860629) (lf 126455917625396) (lf 14563860629) (lf 14563860629)) (node (lf 531454995955236886) (lf 15301689444) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 15504023779) (lf 7969741112153366380552) (lf 15504023779) (lf 15504023779)) (lf 1080962875676033076)) (node (node (lf 1318945) (lf 136351656640566) (lf 1318945) (lf 1318945)) (node (lf 4362584112) (lf 1130485979237498892) (lf 4362584112) (lf 4362584112)) (node (lf 7449927727) (lf 7969885235038023893014) (lf 7449927727) (lf 7449927727)) (lf 1035953267681312868))) (node (node (node (lf 11074117765) (lf 8412526040109193527340) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 8265123235300205346880) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 134701181108260) (lf 1695823) (lf 1695823)) (node (lf 1153058959936815324) (lf 8191327255104513048646) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 11879456905) (lf 1116987273641803820) (lf 11879456905) (lf 11879456905)) (node (lf 106114751783085) (lf 16107044940) (lf 106114751783085) (lf 106114751783085)) (node (lf 51683154083914) (lf 1103503967650562116) (lf 51683154083914) (lf 51683154083914)) (lf 3211569)) (node (node (lf 828750302433935496) (lf 1080962874132480052) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12416639157) (lf 9150621008329054142554) (lf 12416639157) (lf 12416639157)) (node (lf 1099004218327990436) (lf 8191210127429340741640) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 105562176553024)) (node (node (lf 123705863938193) (lf 9150666024534118629430) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033746499) (lf 1130534357749841932) (lf 5033746499) (lf 5033746499)) (node (lf 16175194289) (lf 972878685588357156) (lf 16175194289) (lf 16175194289)) (lf 810733699934355484))) (node (node (node (lf 9740205138888510980100) (lf 9150422824656682041388) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 622664) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 1130534359494672422) (lf 16040845519) (lf 16040845519)) (lf 3195139)) (node (node (lf 29139004465171) (lf 864790089602433076) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959857203) (lf 126458065109076) (lf 3959857203) (lf 3959857203)) (node (lf 6510338139) (lf 1103512765085892696) (lf 6510338139) (lf 6510338139)) (lf 3285391)) (node (node (lf 119859250970780) (lf 105565330604086) (lf 119859250970780) (lf 119859250970780)) (node (lf 1531963) (lf 9150666050922397696102) (lf 1531963) (lf 1531963)) (node (lf 9076870067985174806694) (lf 5903624713299868942348) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 7114162187)) (node (node (lf 8338730055520019054755) (lf 1116994970222952506) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 1130514567077117972) (lf 55531042086981) (lf 55531042086981)) (node (lf 2023651) (lf 972878685991010346) (lf 2023651) (lf 2023651)) (lf 9150404801462079504412)))) (node (node (node (node (lf 548875) (lf 116558702215196) (lf 548875) (lf 548875)) (node (lf 125906229436549) (lf 9150666026733141884986) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964805) (lf 1130534358420930582) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798647) (lf 999907981276201030) (lf 7986798647) (lf 7986798647))) (node (node (lf 94568470126724) (lf 1116987273641558060) (lf 94568470126724) (lf 94568470126724)) (node (lf 7449485359) (lf 1026940568519524424) (lf 7449485359) (lf 7449485359)) (node (lf 48933972369429) (lf 1130525564072607792) (lf 48933972369429) (lf 48933972369429)) (lf 3260687)) (node (node (lf 117110136348821) (lf 1035926877187440692) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557064724) (lf 123159932829786) (lf 3557064724) (lf 3557064724)) (node (lf 15101304993) (lf 7231844327605877866504) (lf 15101304993) (lf 15101304993)) (lf 1035922479140667399)) (node (node (lf 6375596055) (lf 1116992771199696950) (lf 6375596055) (lf 6375596055)) (node (lf 106115691405471) (lf 1103490769484300296) (lf 106115691405471) (lf 106115691405471)) (node (lf 16175177901) (lf 7305793440084505690132) (lf 16175177901) (lf 16175177901)) (lf 16643981323))) (node (node (node (lf 1409359877) (lf 1008892085552283676) (lf 1409359877) (lf 1409359877)) (node (lf 12416589991) (lf 8043735284817523802176) (lf 12416589991) (lf 12416589991)) (node (lf 58829979607107) (lf 1103475378200330276) (lf 58829979607107) (lf 58829979607107)) (node (lf 1153058410180837560) (lf 8781541996272953114686) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1695919) (lf 981879283881033772) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 1117024657037197384) (lf 16040583343) (lf 16040583343)) (node (lf 1777753) (lf 1103489673596534846) (lf 1777753) (lf 1777753)) (lf 3195173)) (node (node (lf 14563860617) (lf 9150566944242804670516) (lf 14563860617) (lf 14563860617)) (node (lf 105015642841239) (lf 131956831289446) (lf 105015642841239) (lf 105015642841239)) (node (lf 15504007331) (lf 7231916385199915925512) (lf 15504007331) (lf 15504007331)) (lf 864791188308672523)) (node (node (lf 53330676293649) (lf 981884781439172662) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691389105) (lf 1130494775330652172) (lf 106115691389105) (lf 106115691389105)) (node (lf 131957436235950) (lf 7305649331493499338784) (lf 131957436235950) (lf 131957436235950)) (lf 136347495776267))) (node (node (node (lf 13221798021) (lf 819749695282135084) (lf 13221798021) (lf 13221798021)) (node (lf 58827831894059) (lf 9150566950839874437184) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989319) (lf 1130500274633703462) (lf 6375989319) (lf 6375989319)) (node (lf 7919747166) (lf 999917871512141912) (lf 7919747166) (lf 7919747166))) (node (node (lf 1450129) (lf 100067638165556) (lf 1450129) (lf 1450129)) (node (lf 132504104607919) (lf 1035951066443415628) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510733439179) (lf 1130534361507938372) (lf 121510733439179) (lf 121510733439179)) (lf 3309887)) (node (node (lf 972878685320429704) (lf 837769591081353270) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1515703) (lf 9150612004428334268512) (lf 1515703) (lf 1515703)) (node (lf 61029942616135) (lf 7453367386077380771848) (lf 61029942616135) (lf 61029942616135)) (lf 1008911876090232843)) (node (node (lf 8265006124671624773776) (lf 8043645209526441345082) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235326147) (lf 1103472078591655956) (lf 15235326147) (lf 15235326147)) (node (lf 974947) (lf 891813892429758502) (lf 974947) (lf 974947)) (lf 8412526031313100505116))) (node (node (node (lf 1187977) (lf 105564659515436) (lf 1187977) (lf 1187977)) (node (lf 26391299309580) (lf 136347495530568) (lf 26391299309580) (lf 26391299309580)) (node (lf 15034073232) (lf 1130507971483648042) (lf 15034073232) (lf 15034073232)) (lf 3293443)) (node (node (lf 10182836931262867980292) (lf 8486367063997741006900) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959840787) (lf 981901274113589332) (lf 3959840787) (lf 3959840787)) (node (lf 123160269373646) (lf 134706147213416) (lf 123160269373646) (lf 123160269373646)) (lf 9060319243)) (node (node (lf 18143888187405) (lf 9150449851752004452406) (lf 18143888187405) (lf 18143888187405)) (node (lf 4161232938) (lf 1103463281693196296) (lf 4161232938) (lf 4161232938)) (node (lf 66528037642343) (lf 7453250294686092181516) (lf 66528037642343) (lf 66528037642343)) (lf 136347495530507)) (node (node (lf 55528894275619) (lf 9150539925943575281722) (lf 55528894275619) (lf 55528894275619)) (node (lf 116561454579844) (lf 137998642249748) (lf 116561454579844) (lf 116561454579844)) (node (lf 2056403) (lf 7231979454286396899370) (lf 2056403) (lf 2056403)) (lf 105563585773596)))) (node (node (node (node (lf 1106053) (lf 9150539909450900865052) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 1008911876090298432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964745) (lf 1130500274231050272) (lf 48933166964745) (lf 48933166964745)) (node (lf 136356019617974) (lf 999910180299456586) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 647175) (lf 8486457131592242069548) (lf 647175) (lf 647175)) (node (lf 4228243495) (lf 123152416637000) (lf 4228243495) (lf 4228243495)) (node (lf 48384216547348) (lf 138001461477438) (lf 48384216547348) (lf 48384216547348)) (lf 3227925)) (node (node (lf 1252017190627065862) (lf 8265096207105371308084) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 9002839869819446395028) (lf 131956025983066) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 17248821409) (lf 720650714149552136) (lf 17248821409) (lf 17248821409)) (lf 864790093561856052)) (node (node (lf 12819112095) (lf 8486457137089800208438) (lf 12819112095) (lf 12819112095)) (node (lf 7084410014100092207262) (lf 1103500665089097736) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 62129856929895) (lf 8191246162823429537812) (lf 62129856929895) (lf 62129856929895)) (lf 1026940568519524363))) (node (node (node (lf 2483134469) (lf 9150611967044938924060) (lf 2483134469) (lf 2483134469)) (node (lf 11879620745) (lf 9150539929242110165056) (lf 11879620745) (lf 11879620745)) (node (lf 14631420107) (lf 138001058660388) (lf 14631420107) (lf 14631420107)) (node (lf 2056429) (lf 7969885260326791331908) (lf 2056429) (lf 2056429))) (node (node (lf 2214731789) (lf 1008900881645305900) (lf 2214731789) (lf 2214731789)) (node (lf 35737416605713) (lf 1035944469373550668) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526963769417) (lf 1103500668712976446) (lf 66526963769417) (lf 66526963769417)) (lf 3227943)) (node (node (lf 14563942549) (lf 8855446060660679245876) (lf 14563942549) (lf 14563942549)) (node (lf 7010591510958326464662) (lf 136355548954736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 57731139018789) (lf 882806691161735176) (lf 57731139018789) (lf 57731139018789)) (lf 864793387331960843)) (node (node (lf 10805829789) (lf 1008906379203444790) (lf 10805829789) (lf 10805829789)) (node (lf 869299194036617376) (lf 1130500272888872972) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1974385) (lf 891813892027105312) (lf 1974385) (lf 1974385)) (lf 774704902646890524))) (node (node (node (lf 319495) (lf 8264961094718503436332) (lf 319495) (lf 319495)) (node (lf 102816082665643) (lf 9150611986836148224064) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695943) (lf 1103490771497566246) (lf 1695943) (lf 1695943)) (lf 17249018097)) (node (node (lf 10134659219) (lf 8486322028001467220020) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607917) (lf 125351439925324) (lf 132504104607917) (lf 132504104607917)) (node (lf 9224371956933029675210) (lf 134703462809670) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260743)) (node (node (lf 14698143901) (lf 8043618185729653817398) (lf 14698143901) (lf 14698143901)) (node (lf 12953526453) (lf 1035953265735155812) (lf 12953526453) (lf 12953526453)) (node (lf 127008828350631) (lf 7969885227341442498568) (lf 127008828350631) (lf 127008828350631)) (lf 123154362794056)) (node (node (lf 2886000675) (lf 954865381221662778) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 1130496974890811412) (lf 14161633475) (lf 14161633475)) (node (lf 811059) (lf 1071957877524906022) (lf 811059) (lf 811059)) (lf 6863008536317934354460))) (node (node (node (lf 1155085) (lf 954857684640268332) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 1035944469373550664) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 1103500667370799146) (lf 1728595) (lf 1728595)) (lf 3211529)) (node (node (lf 14295408787) (lf 954862082686779444) (lf 14295408787) (lf 14295408787)) (node (lf 12148170899) (lf 8486511196778003169364) (lf 12148170899) (lf 12148170899)) (node (lf 122610177917086) (lf 7453115184498247565320) (lf 122610177917086) (lf 122610177917086)) (lf 774704900767711243)) (node (node (lf 17594132365324) (lf 981884780365283382) (lf 17594132365324) (lf 17594132365324)) (node (lf 12550824107) (lf 1103469878763061256) (lf 12550824107) (lf 12550824107)) (node (lf 62129454227529) (lf 972878683977744396) (lf 62129454227529) (lf 62129454227529)) (lf 1026937269984591883)) (node (node (lf 12148056227) (lf 136351925076026) (lf 12148056227) (lf 12148056227)) (node (lf 1630279) (lf 1130494776001740822) (lf 1630279) (lf 1630279)) (node (lf 1728691) (lf 101166881767472) (lf 1728691) (lf 1728691)) (lf 954848888547246108)))) (node (node (node (node (lf 1204359) (lf 126454307012636) (lf 1204359) (lf 1204359)) (node (lf 12282355879) (lf 1116998268757803072) (lf 12282355879) (lf 12282355879)) (node (lf 57729259970569) (lf 1103490771094913056) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121139304) (lf 1071975470918910040) (lf 8121139304) (lf 8121139304))) (node (node (lf 1302673) (lf 123156845821996) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 125351439925320) (lf 11879702695) (lf 11879702695)) (node (lf 121510599237829) (lf 134703731900490) (lf 121510599237829) (lf 121510599237829)) (lf 3277079)) (node (node (lf 12282224791) (lf 9150539922645040398388) (lf 12282224791) (lf 12282224791)) (node (lf 34638307581975) (lf 15033253984) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181475939) (lf 738665112659066888) (lf 7181475939) (lf 7181475939)) (lf 981883683873701940)) (node (node (lf 1826975) (lf 123157516910646) (lf 1826975) (lf 1826975)) (node (lf 864796144030826654) (lf 137997836943368) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7449960551) (lf 7305631311597431685142) (lf 7449960551) (lf 7449960551)) (lf 123154362876000))) (node (node (node (lf 9463472261) (lf 6715425585324827770924) (lf 9463472261) (lf 9463472261)) (node (lf 96768164659336) (lf 126456722931776) (lf 96768164659336) (lf 96768164659336)) (node (lf 5167988804) (lf 1130512369127571492) (lf 5167988804) (lf 5167988804)) (node (lf 2105565) (lf 999906876395864132) (lf 2105565) (lf 2105565))) (node (node (lf 3288604689) (lf 9150611975841031946284) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 15033172044) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711950553) (lf 1130534361105285182) (lf 16711950553) (lf 16711950553)) (lf 3195179)) (node (node (lf 12416458889) (lf 9150611980239078457396) (lf 12416458889) (lf 12416458889)) (node (lf 9076653869361651826838) (lf 9150593986731289870426) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 57181383196708) (lf 101164197412872) (lf 57181383196708) (lf 57181383196708)) (lf 102263641948218)) (node (node (lf 10805813393) (lf 9150611981338590085174) (lf 10805813393) (lf 10805813393)) (node (lf 1153027619828400288) (lf 1103490769752735756) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7584202800) (lf 7305793446681575456800) (lf 7584202800) (lf 7584202800)) (lf 8486276978811053899804))) (node (node (node (lf 1368199) (lf 9150404810258172526636) (lf 1368199) (lf 1368199)) (node (lf 102266259734699) (lf 1080969471202246720) (lf 102266259734699) (lf 102266259734699)) (node (lf 14966972619) (lf 1130525563401519142) (lf 14966972619) (lf 14966972619)) (lf 17248952513)) (node (node (lf 14161207443) (lf 837768491569725492) (lf 14161207443) (lf 14161207443)) (node (lf 16174686353) (lf 1117024657037197388) (lf 16174686353) (lf 16174686353)) (node (lf 15101305045) (lf 134703731245130) (lf 15101305045) (lf 15101305045)) (lf 3277151)) (node (node (lf 14698373279) (lf 9150422830154240180278) (lf 14698373279) (lf 14698373279)) (node (lf 1581241) (lf 1117018059967381604) (lf 1581241) (lf 1581241)) (node (lf 1108016365720846502) (lf 8191327221019652587528) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 116557292929100)) (node (node (lf 15235063971) (lf 1026922976333332538) (lf 15235063971) (lf 15235063971)) (node (lf 42336097181763) (lf 1103486372243030036) (lf 42336097181763) (lf 42336097181763)) (node (lf 2056437) (lf 8781505954281794551846) (lf 2056437) (lf 2056437)) (lf 8043600157037493141532))) (node (node (node (lf 81000833945388945089052676) (lf 1035922479140896812) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907620) (lf 14630469704) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12470404363979179180050) (lf 1130534359763107882) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 3178765)) (node (node (lf 10537312389) (lf 1035926877187407924) (lf 10537312389) (lf 10537312389)) (node (lf 12550824099) (lf 1026937270387376212) (lf 12550824099) (lf 12550824099)) (node (lf 53332622901280) (lf 7305577260705321746440) (lf 53332622901280) (lf 53332622901280)) (lf 10469212171)) (node (node (lf 10537312397) (lf 100062672257078) (lf 10537312397) (lf 10537312397)) (node (lf 4362592315) (lf 1103475376321282056) (lf 4362592315) (lf 4362592315)) (node (lf 61030076801099) (lf 7453340366678639755276) (lf 61030076801099) (lf 61030076801099)) (lf 15033491552)) (node (node (lf 12148121765) (lf 9150593969139103825978) (lf 12148121765) (lf 12148121765)) (node (lf 12027736542807803314182) (lf 1130507970141470742) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2007253) (lf 891817192172601406) (lf 2007253) (lf 2007253)) (lf 1035913683047874588))))) (node (node (node (node (node (lf 548869) (lf 1026906483658948636) (lf 548869) (lf 548869)) (node (lf 15369281669) (lf 9150620990736868098106) (lf 15369281669) (lf 15369281669)) (node (lf 126457193447558) (lf 1130525562327777302) (lf 126457193447558) (lf 126457193447558)) (node (lf 8121147447) (lf 972885284000301124) (lf 8121147447) (lf 8121147447))) (node (node (lf 774704907479523460) (lf 1008900880974053420) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3288719403) (lf 16107044936) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 1130512369932877872) (lf 14698569875) (lf 14698569875)) (lf 3162383)) (node (node (lf 14295670933) (lf 12080218164) (lf 14295670933) (lf 14295670933)) (node (lf 3557179428) (lf 1080980466318524500) (lf 3557179428) (lf 3557179428)) (node (lf 17248821471) (lf 7305586267904576503816) (lf 17248821471) (lf 17248821471)) (lf 1080949679992307723)) (node (node (lf 4228128799) (lf 1008906378532192310) (lf 4228128799) (lf 4228128799)) (node (lf 4228341815) (lf 1103486371437723656) (lf 4228341815) (lf 4228341815)) (node (lf 60480320782378) (lf 8191264172823892541452) (lf 60480320782378) (lf 60480320782378)) (lf 16107233392))) (node (node (node (lf 1597603) (lf 9150566931048665137180) (lf 1597603) (lf 1597603)) (node (lf 11879637157) (lf 105560230428736) (lf 11879637157) (lf 11879637157)) (node (lf 58829979623499) (lf 134700912672800) (lf 58829979623499) (lf 58829979623499)) (node (lf 1153058410315284664) (lf 882809987549134910) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1695879) (lf 136350985551916) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 1117019159478976584) (lf 16040452267) (lf 16040452267)) (node (lf 9002984002601856041108) (lf 16845832296) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244321)) (node (node (lf 10805764233) (lf 12080463924) (lf 10805764233) (lf 10805764233)) (node (lf 101717107957927) (lf 131956697071716) (lf 101717107957927) (lf 101717107957927)) (node (lf 15369789635) (lf 747672311913824264) (lf 15369789635) (lf 15369789635)) (lf 1116991671687872519)) (node (node (lf 35736342749213) (lf 8265123229802647207990) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362584096) (lf 1130491476795719692) (lf 4362584096) (lf 4362584096)) (node (lf 132507192058063) (lf 8191246163922941165590) (lf 132507192058063) (lf 132507192058063)) (lf 1080989262411497483))) (node (node (node (lf 13221601413) (lf 810742498040643628) (lf 13221601413) (lf 13221601413)) (node (lf 32438747504683) (lf 8486484164185122619456) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 137999715991588) (lf 5302214727) (lf 5302214727)) (node (lf 7986864223) (lf 972886378143219782) (lf 7986864223) (lf 7986864223))) (node (node (lf 1187977) (lf 9150666019036560490540) (lf 1187977) (lf 1187977)) (node (lf 132503030849709) (lf 16643981388) (lf 132503030849709) (lf 132503030849709)) (node (lf 6308978770) (lf 1130525565414785092) (lf 6308978770) (lf 6308978770)) (lf 3244337)) (node (node (lf 972865490509791368) (lf 1116991671688314932) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12953526455) (lf 1080983764853407834) (lf 12953526455) (lf 12953526455)) (node (lf 9003074083391570215076) (lf 855758702970912776) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 12886007872)) (node (node (lf 123708011454621) (lf 864793387868880954) (lf 123708011454621) (lf 123708011454621)) (node (lf 13356277955) (lf 1130485979774369812) (lf 13356277955) (lf 13356277955)) (node (lf 16175177905) (lf 1071957877390688292) (lf 16175177905) (lf 16175177905)) (lf 7822230220953321111580))) (node (node (node (lf 9740205138888510980100) (lf 864785691287486508) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 123151745384520) (lf 26941055131661) (lf 26941055131661)) (node (lf 16175079631) (lf 1103478677137915946) (lf 16175079631) (lf 16175079631)) (lf 3219847)) (node (node (lf 46732801122323) (lf 105565196386356) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557187619) (lf 14227947604) (lf 3557187619) (lf 3557187619)) (node (lf 6510338127) (lf 134705073422430) (lf 6510338127) (lf 6510338127)) (lf 3252619)) (node (node (lf 119859250954386) (lf 8043645207327418089526) (lf 119859250954386) (lf 119859250954386)) (node (lf 34638576115755) (lf 1117024657037197418) (lf 34638576115755) (lf 34638576115755)) (node (lf 62129454243941) (lf 7305631306099873546252) (lf 62129454243941) (lf 62129454243941)) (lf 131948912148491)) (node (node (lf 1351717) (lf 116560715481146) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 1103500665894404116) (lf 125908377182403) (lf 125908377182403)) (node (lf 2023635) (lf 999900283755282474) (lf 2023635) (lf 2023635)) (lf 837755297430192156)))) (node (node (node (node (lf 286739) (lf 8412670146501176623132) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 954868679756546112) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 1130493677161185312) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712130791) (lf 108864000032838) (lf 16712130791) (lf 16712130791))) (node (node (lf 253969) (lf 116559775957036) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 1035947767908483144) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 134701986414640) (lf 46734814781461) (lf 46734814781461)) (lf 3293455)) (node (node (lf 117110136283269) (lf 98963160662068) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517816152213) (lf 125358956118106) (lf 99517816152213) (lf 99517816152213)) (node (lf 17248821465) (lf 7305631303900850290696) (lf 17248821465) (lf 17248821465)) (lf 1116987273641295879)) (node (node (lf 6375858207) (lf 116560447045686) (lf 6375858207) (lf 6375858207)) (node (lf 106115691372719) (lf 1130512367248523272) (lf 106115691372719) (lf 106115691372719)) (node (lf 15906676909) (lf 7969876226739257507860) (lf 15906676909) (lf 15906676909)) (lf 1008926169741606919))) (node (node (node (lf 2483101701) (lf 9150593952646429409308) (lf 2483101701) (lf 2483101701)) (node (lf 11879637129) (lf 8265096213702441074752) (lf 11879637129) (lf 11879637129)) (node (lf 120410416439491) (lf 1130496975964553252) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056411) (lf 8191327250706466537534) (lf 2056411) (lf 2056411))) (node (node (lf 927837191354318982) (lf 8855419034664868462636) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1450033) (lf 14227767372) (lf 1450033) (lf 1450033)) (node (lf 53332287332425) (lf 1130511271360757822) (lf 53332287332425) (lf 53332287332425)) (lf 3227941)) (node (node (lf 14564139159) (lf 8412724202890844700724) (lf 14564139159) (lf 14564139159)) (node (lf 100617327796375) (lf 136354877866086) (lf 100617327796375) (lf 100617327796375)) (node (lf 1035953273856082082) (lf 7305703361494888349704) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 100064618414134)) (node (node (lf 10625612834976808796176) (lf 8855419040162426601526) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691389089) (lf 1103475376589717516) (lf 106115691389089) (lf 106115691389089)) (node (lf 1080995317645164718) (lf 7305658338692754096160) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1117024657037197323))) (node (node (node (lf 1105927) (lf 7822239236948668891180) (lf 1105927) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 1008911876761583680) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 138001058676774) (lf 7449731143) (lf 7449731143)) (lf 7919747134)) (node (node (lf 1204243) (lf 8043600170231632674868) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 123152416637004) (lf 12953460909) (lf 12953460909)) (node (lf 14832853195) (lf 1130514570432561222) (lf 14832853195) (lf 14832853195)) (lf 3350935)) (node (node (lf 972878685320413320) (lf 837769591349788726) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 16711622839) (lf 1035951066711900256) (lf 16711622839) (lf 16711622839)) (node (lf 61029942616103) (lf 7969876220142187741192) (lf 61029942616103) (lf 61029942616103)) (lf 105560230330375)) (node (node (lf 1335331) (lf 8412580091001303466042) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 1103473178103300116) (lf 13624729795) (lf 13624729795)) (node (lf 974931) (lf 972878685722574886) (lf 974931) (lf 974931)) (lf 8486313007608072929308))) (node (node (node (lf 106507) (lf 8043645201829859950636) (lf 106507) (lf 106507)) (node (lf 24741830492172) (lf 14227767368) (lf 24741830492172) (lf 24741830492172)) (node (lf 16107815056) (lf 1103489672254357546) (lf 16107815056) (lf 16107815056)) (lf 3318163)) (node (node (lf 10182981046450943836164) (lf 864790091615698996) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12282405043) (lf 8855419056655101018196) (lf 12282405043) (lf 12282405043)) (node (lf 123160269373598) (lf 138004682096744) (lf 123160269373598) (lf 123160269373598)) (lf 116557292929035)) (node (node (lf 2147721236) (lf 100060658991158) (lf 2147721236) (lf 2147721236)) (node (lf 3959832618) (lf 1130484879457419272) (lf 3959832618) (lf 3959832618)) (node (lf 62129454243913) (lf 8191120057635816423436) (lf 62129454243913) (lf 62129454243913)) (lf 14228185172)) (node (node (lf 55528894341157) (lf 119859250413626) (lf 55528894341157) (lf 55528894341157)) (node (lf 125357547602052) (lf 1130534358286712852) (lf 125357547602052) (lf 125357547602052)) (node (lf 2056371) (lf 7969849217236121141290) (lf 2056371) (lf 2056371)) (lf 8043645193033766928412)))) (node (node (node (node (lf 1204357) (lf 119857237147676) (lf 1204357) (lf 1204357)) (node (lf 10847144912193109417990) (lf 1026926274868215872) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259986953) (lf 138001058627616) (lf 57729259986953) (lf 57729259986953)) (node (lf 2039929) (lf 111063023288394) (lf 2039929) (lf 2039929))) (node (node (lf 385055) (lf 954857686116761644) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 1080987063388209224) (lf 7449468967) (lf 7449468967)) (node (lf 46734747664404) (lf 134703329247300) (lf 46734747664404) (lf 46734747664404)) (lf 3162391)) (node (node (lf 1252030385236402182) (lf 8412670159695316156468) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1098977826827436180) (lf 136354072559706) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9445746397716005191840) (lf 7231862342004387381256) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 98965106786356)) (node (node (lf 14966595743) (lf 954863183674900534) (lf 14966595743) (lf 14966595743)) (node (lf 864796144299327662) (lf 1130522262853320712) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 7584211051) (lf 891794097059708948) (lf 7584211051) (lf 7584211051)) (lf 1080983764853276683))) (node (node (node (lf 2483200005) (lf 9150620974244193681436) (lf 2483200005) (lf 2483200005)) (node (lf 12416491657) (lf 119859653066816) (lf 12416491657) (lf 12416491657)) (node (lf 14631395522) (lf 1130507971080994852) (lf 14631395522) (lf 14631395522)) (node (lf 2056413) (lf 891820485338775620) (lf 2056413) (lf 2056413))) (node (node (lf 3288473613) (lf 9150593961442522431532) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446957) (lf 116555346772044) (lf 62126769446957) (lf 62126769446957)) (node (lf 136904298930389) (lf 1130525565012131902) (lf 136904298930389) (lf 136904298930389)) (lf 3260711)) (node (node (lf 12416360585) (lf 9150593965840568942644) (lf 12416360585) (lf 12416360585)) (node (lf 9076653869361651925158) (lf 8486511200076538052698) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 57181383442500) (lf 891813890416492552) (lf 57181383442500) (lf 57181383442500)) (lf 102263641669690)) (node (node (lf 123705863954589) (lf 9150593966940080570422) (lf 123705863954589) (lf 123705863954589)) (node (lf 1153027620231119024) (lf 138001058463756) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 62129856913457) (lf 972878685319921696) (lf 62129856913457) (lf 62129856913457)) (lf 774704902915325980))) (node (node (node (lf 581639) (lf 8412535047308448284716) (lf 581639) (lf 581639)) (node (lf 102815948431523) (lf 1035933474525855808) (lf 102815948431523) (lf 102815948431523)) (node (lf 1827023) (lf 1130512369261789222) (lf 1827023) (lf 1827023)) (lf 17249018081)) (node (node (lf 1220755) (lf 819754095341912116) (lf 1220755) (lf 1220755)) (node (lf 132503030833297) (lf 1117018059967332428) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101305051) (lf 1103512763877933126) (lf 15101305051) (lf 15101305051)) (lf 3293511)) (node (node (lf 12550643859) (lf 8264979114614571089974) (lf 12550643859) (lf 12550643859)) (node (lf 1515701) (lf 8855473108646722584676) (lf 1515701) (lf 1515701)) (node (lf 131407143297191) (lf 8191246156226359771144) (lf 131407143297191) (lf 131407143297191)) (lf 125353386082376)) (node (node (lf 11208532131) (lf 12482838586) (lf 11208532131) (lf 11208532131)) (node (lf 15235375299) (lf 1103478675661520916) (lf 15235375299) (lf 15235375299)) (node (lf 679987) (lf 7231979452087373643814) (lf 679987) (lf 679987)) (lf 819740898920677404))) (node (node (node (lf 42333143932933) (lf 11543314476) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318390243469) (lf 116555346772040) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 1130525563669954602) (lf 6107603027) (lf 6107603027)) (lf 3227913)) (node (node (lf 99516339626131) (lf 12080185396) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550856883) (lf 1008922871877861460) (lf 12550856883) (lf 12550856883)) (node (lf 1843297) (lf 630578721601978376) (lf 1843297) (lf 1843297)) (lf 810733698323546123)) (node (node (lf 10805813397) (lf 1008906378532159542) (lf 10805813397) (lf 10805813397)) (node (lf 1126004372998078634) (lf 1130491476527284232) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66527500738633) (lf 101164465848332) (lf 66527500738633) (lf 66527500738633)) (lf 1080980466318344203)) (node (node (lf 15369281699) (lf 981886980462428218) (lf 15369281699) (lf 15369281699)) (node (lf 56630151028807) (lf 1130496975025029142) (lf 56630151028807) (lf 56630151028807)) (node (lf 9224480056518695862450) (lf 7969885249331675054128) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 10469572636)))) (node (node (node (node (lf 1335431) (lf 10469851164) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 954868679756578880) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745161) (lf 1130512368859136032) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121139288) (lf 122058139566174) (lf 8121139288) (lf 8121139288))) (node (node (lf 1433745) (lf 125355869110316) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 1080989262411497544) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 138002266783818) (lf 119311307415701) (lf 119311307415701)) (lf 3293463)) (node (node (lf 100615985488019) (lf 119858847760436) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633159703) (lf 131956428636256) (lf 65424633159703) (lf 65424633159703)) (node (lf 7181492323) (lf 7231871349203642138632) (lf 7181492323) (lf 7181492323)) (lf 1008905281637974068)) (node (node (lf 12819095703) (lf 125356540198966) (lf 12819095703) (lf 12819095703)) (node (lf 860289795624386718) (lf 1103512759717183496) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7449960527) (lf 972878684648833046) (lf 7449960527) (lf 7449960527)) (lf 123152416636939))) (node (node (node (lf 11074084997) (lf 810742495758942252) (lf 11074084997) (lf 11074084997)) (node (lf 101166211170440) (lf 12885770304) (lf 101166211170440) (lf 101166211170440)) (node (lf 5167988748) (lf 1130514568150859812) (lf 5167988748) (lf 5167988748)) (node (lf 2007277) (lf 1071964470836527172) (lf 2007277) (lf 2007277))) (node (node (lf 9731940489) (lf 1035922479409578028) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 15301640268) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 136354476007636) (lf 1103490773510832196) (lf 136354476007636) (lf 136354476007636)) (lf 3244331)) (node (node (lf 14563942537) (lf 1035926877456089140) (lf 14563942537) (lf 14563942537)) (node (lf 9076653868811560468630) (lf 9150612001129799385178) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 125909316706469) (lf 1071957875511640072) (lf 125909316706469) (lf 125909316706469)) (lf 102261695397899)) (node (node (lf 12953329821) (lf 1035927976967716918) (lf 12953329821) (lf 12953329821)) (node (lf 1597507) (lf 1130514566540247052) (lf 1597507) (lf 1597507)) (node (lf 7584153648) (lf 882793494874718240) (lf 7584153648) (lf 7584153648)) (lf 774704904928591900))) (node (node (node (lf 1630343) (lf 7084387488397454164012) (lf 1630343) (lf 1630343)) (node (lf 102266125508770) (lf 1116998268758081600) (lf 102266125508770) (lf 102266125508770)) (node (lf 16040714443) (lf 134701315325990) (lf 16040714443) (lf 16040714443)) (lf 17248821441)) (node (node (lf 1466515) (lf 837768493851426868) (lf 1466515) (lf 1466515)) (node (lf 8855301943827497320592) (lf 119860995244116) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101304989) (lf 1130534361910591562) (lf 15101304989) (lf 15101304989)) (lf 3318163)) (node (node (lf 14698373267) (lf 864791188845625398) (lf 14698373267) (lf 14698373267)) (node (lf 16711688377) (lf 9150666049822886068324) (lf 16711688377) (lf 16711688377)) (node (lf 1071983720075411622) (lf 972852293282758664) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 123154362794060)) (node (node (lf 11476983971) (lf 1035930175722291258) (lf 11476983971) (lf 11476983971)) (node (lf 46734412161093) (lf 1130507970007253012) (lf 46734412161093) (lf 46734412161093)) (node (lf 2007267) (lf 7969885243834116915238) (lf 2007267) (lf 2007267)) (lf 8412535038512355262492))) (node (node (node (lf 81000834017446539126980612) (lf 1080958476085690412) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907596) (lf 15033172040) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698586323) (lf 134702523875376) (lf 14698586323) (lf 14698586323)) (lf 3195149)) (node (node (lf 12147990677) (lf 98963160629300) (lf 12147990677) (lf 12147990677)) (node (lf 12550824083) (lf 9150611997831264501844) (lf 12550824083) (lf 12550824083)) (node (lf 6510329888) (lf 7969660047360073564168) (lf 6510329888) (lf 6510329888)) (lf 981870486713761803)) (node (node (lf 14832345229) (lf 1080963973643829302) (lf 14832345229) (lf 14832345229)) (node (lf 35738356211759) (lf 1130496974085505032) (lf 35738356211759) (lf 35738356211759)) (node (lf 61030076604459) (lf 8191210129628363997196) (lf 61030076604459) (lf 61030076604459)) (lf 15033171979)) (node (node (lf 11611185285) (lf 1026922976736215098) (lf 11611185285) (lf 11611185285)) (node (lf 12027736546106338197510) (lf 1103489670912180246) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2007221) (lf 972881985465417790) (lf 2007221) (lf 2007221)) (lf 85769021095964))))) (node (node (node (node (node (lf 286727) (lf 1035913683047907356) (lf 286727) (lf 286727)) (node (lf 125906229502117) (lf 1080966172667363386) (lf 125906229502117) (lf 125906229502117)) (node (lf 126457663250566) (lf 134700241584150) (lf 126457663250566) (lf 126457663250566)) (node (lf 974951) (lf 107764488405060) (lf 974951) (lf 974951))) (node (node (lf 85771571798148) (lf 1026915279751970860) (lf 85771571798148) (lf 85771571798148)) (node (lf 3288719399) (lf 16643981384) (lf 3288719399) (lf 3288719399)) (node (lf 981901281160872082) (lf 1130514568956166192) (lf 981901281160872082) (lf 981901281160872082)) (lf 3211535)) (node (node (lf 99516339626117) (lf 1008905279020564532) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557179412) (lf 1117009263874359380) (lf 3557179412) (lf 3557179412)) (node (lf 15101321377) (lf 7969669054559328321544) (lf 15101321377) (lf 15101321377)) (lf 1116978477548142603)) (node (node (lf 6375612447) (lf 1026920777310109750) (lf 6375612447) (lf 6375612447)) (node (lf 96111964126363120197550110) (lf 1130507969201946632) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 58830449360938) (lf 8781559983183671934988) (lf 58830449360938) (lf 58830449360938)) (lf 16643981319))) (node (node (node (lf 873787397950718084) (lf 8412724189696705167388) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12416508069) (lf 1116998268757835840) (lf 12416508069) (lf 12416508069)) (node (lf 58829174300739) (lf 137999447556128) (lf 58829174300739) (lf 58829174300739)) (node (lf 9445854497302812229816) (lf 7969885257028256448574) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1433759) (lf 8265123224305089069100) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 131948912394312) (lf 12819226791) (lf 12819226791)) (node (lf 9003002017000365523092) (lf 134706147819630) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3277089)) (node (node (lf 14563942551) (lf 136351522422836) (lf 14563942551) (lf 14563942551)) (node (lf 105015777091751) (lf 136354743648356) (lf 105015777091751) (lf 105015777091751)) (node (lf 15369789603) (lf 7305676339897124077576) (lf 15369789603) (lf 15369789603)) (lf 1116991672695062580)) (node (node (lf 35736342732817) (lf 8412697182392592056374) (lf 35736342732817) (lf 35736342732817)) (node (lf 35738289045536) (lf 1103472078054785036) (lf 35738289045536) (lf 35738289045536)) (node (lf 132507192058031) (lf 891795196571336726) (lf 132507192058031) (lf 132507192058031)) (lf 1117018060974129252))) (node (node (node (lf 11074183301) (lf 9150395803058917769260) (lf 11074183301) (lf 11074183301)) (node (lf 58827026571307) (lf 981890278997311552) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989323) (lf 1130534359360454692) (lf 6375989323) (lf 6375989323)) (node (lf 7986733119) (lf 999907975907491910) (lf 7986733119) (lf 7986733119))) (node (node (lf 11879587985) (lf 6863008549512073887796) (lf 11879587985) (lf 11879587985)) (node (lf 12953460911) (lf 1035947767908483148) (lf 12953460911) (lf 12953460911)) (node (lf 6308978762) (lf 134703328591940) (lf 6308978762) (lf 6308978762)) (lf 3260721)) (node (node (lf 972878685320429716) (lf 9150666023434607001652) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12953526455) (lf 1117012562409242714) (lf 12953526455) (lf 12953526455)) (node (lf 1099008066820014244) (lf 8781505937789120135176) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 12885426187)) (node (node (lf 12953329809) (lf 7822284280641524072506) (lf 12953329809) (lf 12953329809)) (node (lf 13624713411) (lf 1103469879568367636) (lf 13624713411) (lf 13624713411)) (node (lf 17248952497) (lf 7231979450987862016036) (lf 17248952497) (lf 17248952497)) (lf 98966515908636))) (node (node (node (lf 1188989884648439812) (lf 864785691555921964) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 24741897609229) (lf 125351037075528) (lf 24741897609229) (lf 24741897609229)) (node (lf 16175079569) (lf 1130500274902138922) (lf 16175079569) (lf 16175079569)) (lf 3252619)) (node (node (lf 29139004465157) (lf 8043645206227906461748) (lf 29139004465157) (lf 29139004465157)) (node (lf 3557187603) (lf 131955623329876) (lf 3557187603) (lf 3557187603)) (node (lf 6510338079) (lf 138003608305758) (lf 6510338079) (lf 6510338079)) (lf 3187075)) (node (node (lf 119859250970770) (lf 8412580088802280210486) (lf 119859250970770) (lf 119859250970770)) (node (lf 34088820293674) (lf 1103458883646619656) (lf 34088820293674) (lf 34088820293674)) (node (lf 66527500755045) (lf 7453205258689818394636) (lf 66527500755045) (lf 66527500755045)) (lf 136347495530503)) (node (node (lf 29140078338083) (lf 8265096210403906191418) (lf 29140078338083) (lf 29140078338083)) (node (lf 125908377182341) (lf 1103503964429336596) (lf 125908377182341) (lf 125908377182341)) (node (lf 2023603) (lf 101166479114282) (lf 2023603) (lf 2023603)) (lf 9150422815860589019164)))) (node (node (node (node (lf 548899) (lf 8486457122796149047324) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 12885491776) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 1130494776672829472) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712130743) (lf 1071965575314260038) (lf 16712130743) (lf 16712130743))) (node (node (lf 253963) (lf 8265096202707324796972) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 1026943867054456904) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 138000521297968) (lf 48933972254741) (lf 48933972254741)) (lf 3178773)) (node (node (lf 7822230220957683957892) (lf 1116991671688069172) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098979476296319140) (lf 126458467762266) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101272225) (lf 7453205256490795139080) (lf 15101272225) (lf 15101272225)) (lf 1116987274648551468)) (node (node (lf 1319071) (lf 8043735279319965663286) (lf 1319071) (lf 1319071)) (node (lf 105015911309487) (lf 1103492968507588616) (lf 105015911309487) (lf 105015911309487)) (node (lf 131957302001836) (lf 882786897804951572) (lf 131957302001836) (lf 131957302001836)) (lf 1008926172358901850))) (node (node (node (lf 4630585349) (lf 8486529180390187106332) (lf 4630585349) (lf 4630585349)) (node (lf 12416508041) (lf 8486457142587358347328) (lf 12416508041) (lf 12416508041)) (node (lf 119860593516738) (lf 1103478676735262756) (lf 119860593516738) (lf 119860593516738)) (node (lf 2056379) (lf 999903577860980798) (lf 2056379) (lf 2056379))) (node (node (lf 1187857) (lf 9150566939844758159404) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 981901273039798348) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526963769429) (lf 1130512370872401982) (lf 66526963769429) (lf 66526963769429)) (lf 3162407)) (node (node (lf 10805747849) (lf 8486511179185817124916) (lf 10805747849) (lf 10805747849)) (node (lf 105015642742935) (lf 16107044970) (lf 105015642742935) (lf 105015642742935)) (node (lf 1876069) (lf 7453277314084833198088) (lf 1876069) (lf 1876069)) (lf 12214919222)) (node (node (lf 10625756950164884652048) (lf 9150566945342316298294) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691323553) (lf 1130496974353940492) (lf 106115691323553) (lf 106115691323553)) (node (lf 131957436039342) (lf 7305676353091263610912) (lf 131957436039342) (lf 131957436039342)) (lf 6641602571436743295004))) (node (node (node (lf 73735) (lf 100067101294636) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 9150593972437638709312) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 1130507971215212582) (lf 7449862223) (lf 7449862223)) (lf 7919616062)) (node (node (lf 1543675923) (lf 8264961099116549947444) (lf 1543675923) (lf 1543675923)) (node (lf 16174686381) (lf 1117015860944044108) (lf 16174686381) (lf 16174686381)) (node (lf 14967070931) (lf 1103500669249847366) (lf 14967070931) (lf 14967070931)) (lf 3162439)) (node (node (lf 10671595667) (lf 7822257256844736544822) (lf 10671595667) (lf 10671595667)) (node (lf 16711622839) (lf 9150621011627589025888) (lf 16711622839) (lf 16711622839)) (node (lf 57731273252903) (lf 882780300735184904) (lf 57731273252903) (lf 57731273252903)) (lf 9060319304)) (node (node (lf 2617548835) (lf 864793390150582330) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 1130494775867523092) (lf 14161600707) (lf 14161600707)) (node (lf 974899) (lf 999900283486847014) (lf 974899) (lf 974899)) (lf 810733701947621404))) (node (node (node (lf 352267) (lf 864785693569187884) (lf 352267) (lf 352267)) (node (lf 26391299260428) (lf 1008922871206674504) (lf 26391299260428) (lf 26391299260428)) (node (lf 131956429406352) (lf 1130512369530224682) (lf 131956429406352) (lf 131956429406352)) (lf 3326211)) (node (node (lf 10537312403) (lf 9150449850652492824628) (lf 10537312403) (lf 10537312403)) (node (lf 12550840499) (lf 9150566961834990714964) (lf 12550840499) (lf 12550840499)) (node (lf 1008928926708908190) (lf 7231754255613330292744) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 1105931)) (node (node (lf 2147721228) (lf 954863182198407222) (lf 2147721228) (lf 2147721228)) (node (lf 12819325107) (lf 1103464381204840456) (lf 12819325107) (lf 12819325107)) (node (lf 66527500755017) (lf 8781415867995595816972) (lf 66527500755017) (lf 66527500755017)) (lf 14227767307)) (node (node (lf 10773132750418740527108) (lf 123157785346106) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026937276495052932) (lf 1130491477466808342) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1859795) (lf 8781505956480817807402) (lf 1859795) (lf 1859795)) (lf 8412580074508629049372)))) (node (node (node (node (lf 1335429) (lf 123155772080156) (lf 1335429) (lf 1335429)) (node (lf 12282290339) (lf 1035933474257174592) (lf 12282290339) (lf 12282290339)) (node (lf 57730333745221) (lf 1130507970812559392) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528440295513) (lf 999917876880851032) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 81605370723245044590002182) (lf 9150539918246993887276) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 1117015860944044104) (lf 7449600047) (lf 7449600047)) (node (lf 48384216432660) (lf 134703463465030) (lf 48384216432660) (lf 48384216432660)) (lf 3211543)) (node (node (lf 10256632915856606773254) (lf 8486457135990288580660) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1098979476296204436) (lf 125359358771296) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1859683) (lf 7305649318299359805448) (lf 1859683) (lf 1859683)) (lf 98965106819124)) (node (node (lf 1302679) (lf 9150539923744552026166) (lf 1302679) (lf 1302679)) (node (lf 864796144299327646) (lf 1130525561388253192) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7584211047) (lf 972858890352525332) (lf 7584211047) (lf 7584211047)) (lf 1117012562409111559))) (node (node (node (lf 4630683653) (lf 1116978477548781596) (lf 4630683653) (lf 4630683653)) (node (lf 12416589961) (lf 123158187999296) (lf 12416589961) (lf 12416589961)) (node (lf 119860593516738) (lf 1103489671851704356) (lf 119860593516738) (lf 119860593516738)) (node (lf 2105589) (lf 8191327254005001420868) (lf 2105589) (lf 2105589))) (node (node (lf 2214731785) (lf 8486529189186280128556) (lf 2214731785) (lf 2214731785)) (node (lf 62125695672337) (lf 1117009263874179148) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101272277) (lf 134702925938750) (lf 15101272277) (lf 15101272277)) (lf 3309863)) (node (node (lf 14563844233) (lf 8486529193584326639668) (lf 14563844233) (lf 14563844233)) (node (lf 9076653869361651925142) (lf 1008926170412744794) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 57181383442468) (lf 972878683709308936) (lf 57181383442468) (lf 57181383442468)) (lf 12482723851)) (node (node (lf 12953329823) (lf 8486529194683838267446) (lf 12953329823) (lf 12953329823)) (node (lf 1153027620231119008) (lf 1130507969470382092) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584202856) (lf 1071957877122252832) (lf 7584202856) (lf 7584202856)) (lf 7822194192156302082076))) (node (node (node (lf 1122439) (lf 8486322023603420708908) (lf 1122439) (lf 1122439)) (node (lf 837765199746654370) (lf 8855473088855513284672) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1958095) (lf 1130514568285077542) (lf 1958095) (lf 1958095)) (lf 17249018049)) (node (node (lf 1237139) (lf 8855256909476329340980) (lf 1237139) (lf 1237139)) (node (lf 12953460881) (lf 1117019159478976588) (lf 12953460881) (lf 12953460881)) (node (lf 14832853205) (lf 1130534361642156102) (lf 14832853205) (lf 14832853205)) (lf 3342663)) (node (node (lf 14698127507) (lf 8412553067204515938358) (lf 14698127507) (lf 14698127507)) (node (lf 16711622837) (lf 9150621013826612281444) (lf 16711622837) (lf 16711622837)) (node (lf 135805189808295) (lf 891787499989942280) (lf 135805189808295) (lf 135805189808295)) (lf 126452897726536)) (node (node (lf 11476967587) (lf 981886979388538938) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 1130500273425743892) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 64877763379250) (lf 7305766428382346068006) (lf 64877763379250) (lf 64877763379250)) (lf 819740899189112860))) (node (node (node (lf 42334217805837) (lf 1008900880974020652) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577765) (lf 1080980466318344264) (lf 130304007577765) (lf 130304007577765)) (node (lf 5704933443) (lf 134701583761450) (lf 5704933443) (lf 5704933443)) (lf 3293449)) (node (node (lf 117108525670547) (lf 1008905279020531764) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388643) (lf 9150593983432754987092) (lf 12282388643) (lf 12282388643)) (node (lf 53332690018337) (lf 5903624711100845686792) (lf 53332690018337) (lf 53332690018337)) (lf 819740897712504843)) (node (node (lf 10805813389) (lf 1026920777310076982) (lf 10805813389) (lf 10805813389)) (node (lf 1564735) (lf 1130493675550572552) (lf 1564735) (lf 1564735)) (node (lf 66528037642313) (lf 1071957875780075532) (lf 66528037642313) (lf 66528037642313)) (lf 1117009263874179083)) (node (node (lf 125905692565667) (lf 9150566947541339553850) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027628456416746422278) (lf 1130500273559961622) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2040053) (lf 891809490222497840) (lf 2040053) (lf 2040053)) (lf 1008892084880998428)))) (node (node (node (node (lf 1597575) (lf 131951865233436) (lf 1597575) (lf 1597575)) (node (lf 15503646887) (lf 12885524544) (lf 15503646887) (lf 15503646887)) (node (lf 468422744657674248) (lf 1130514567882424352) (lf 468422744657674248) (lf 468422744657674248)) (node (lf 8121024600) (lf 1071978769453793374) (lf 8121024600) (lf 8121024600))) (node (node (lf 1695889) (lf 126455380754476) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 1117018059967332424) (lf 16040468655) (lf 16040468655)) (node (lf 121510330671253) (lf 134704671424600) (lf 121510330671253) (lf 121510330671253)) (lf 3326231)) (node (node (lf 819742003734659206) (lf 123157382692916) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 531458844581576742) (lf 136354475212896) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 7181459523) (lf 7305658325498614562824) (lf 7181459523) (lf 7181459523)) (lf 1035926879402246196)) (node (node (lf 14966579351) (lf 126456051843126) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 1130534357481406472) (lf 1581121) (lf 1581121)) (node (lf 7449960495) (lf 1071957876451164182) (lf 7449960495) (lf 7449960495)) (lf 1080987063388209163))) (node (node (node (lf 13221568645) (lf 810742496027377708) (lf 13221568645) (lf 13221568645)) (node (lf 101166882275464) (lf 131954281152576) (lf 101166882275464) (lf 101166882275464)) (node (lf 42336164282380) (lf 1103500666968145956) (lf 42336164282380) (lf 42336164282380)) (node (lf 2007261) (lf 7969903275824812474438) (lf 2007261) (lf 2007261))) (node (node (lf 11879456909) (lf 9150620983040286703660) (lf 11879456909) (lf 11879456909)) (node (lf 11216124835161333678096) (lf 15435874380) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1794139) (lf 1103492972534120516) (lf 1794139) (lf 1794139)) (lf 3309867)) (node (node (lf 14564139169) (lf 8855473082258443518004) (lf 14564139169) (lf 14564139169)) (node (lf 106115288719541) (lf 1035947768177016922) (lf 106115288719541) (lf 106115288719541)) (node (lf 1099008066820260036) (lf 7231979435594699227144) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1116994970222804999)) (node (node (lf 15100813469) (lf 8855473083357955145782) (lf 15100813469) (lf 15100813469)) (node (lf 4765294659) (lf 134699570495500) (lf 4765294659) (lf 4765294659)) (node (lf 16175194349) (lf 7969885240535582031904) (lf 16175194349) (lf 16175194349)) (lf 9150359765465805717532))) (node (node (node (lf 1122313) (lf 837764093523214380) (lf 1122313) (lf 1122313)) (node (lf 102266259726498) (lf 9150666030031676768320) (lf 102266259726498) (lf 102266259726498)) (node (lf 14966972615) (lf 137999850209318) (lf 14966972615) (lf 14966972615)) (lf 3162371)) (node (node (lf 1728659) (lf 9150422829054728552500) (lf 1728659) (lf 1728659)) (node (lf 1466419) (lf 123159530176596) (lf 1466419) (lf 1466419)) (node (lf 14832803997) (lf 1103503968992739416) (lf 14832803997) (lf 14832803997)) (lf 3342687)) (node (node (lf 102265185861778) (lf 864791189114060854) (lf 102265185861778) (lf 102265185861778)) (node (lf 16711688377) (lf 1080990361923174502) (lf 16711688377) (lf 16711688377)) (node (lf 1108012517094375590) (lf 999873891047030792) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 125353386082380)) (node (node (lf 12013887651) (lf 1080966172667084858) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 1103489670777962516) (lf 55530505183301) (lf 55530505183301)) (node (lf 2007219) (lf 891803992664358950) (lf 2007219) (lf 2007219)) (lf 8486322014807327686684))) (node (node (node (lf 95117487743109) (lf 1116987273641525292) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062944631225090188) (lf 15301640264) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916739) (lf 138001058758704) (lf 14295916739) (lf 14295916739)) (lf 3244301)) (node (node (lf 14295474325) (lf 1080962874132201524) (lf 14295474325) (lf 14295474325)) (node (lf 6863008549520194945170) (lf 1035944469642133588) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510280736) (lf 8191020976244990836744) (lf 6510280736) (lf 6510280736)) (lf 1008892084880637963)) (node (node (lf 990879889489035404) (lf 1116992771199664182) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362592311) (lf 1130500272620437512) (lf 4362592311) (lf 4362592311)) (node (lf 58830516477995) (lf 8781505939988143390732) (lf 58830516477995) (lf 58830516477995)) (lf 15436144742)) (node (node (lf 15369347237) (lf 9150611983537613340730) (lf 15369347237) (lf 15369347237)) (node (lf 127007486173379) (lf 1130512368188047382) (lf 127007486173379) (lf 127007486173379)) (node (lf 2023543) (lf 999903583229689918) (lf 2023543) (lf 2023543)) (lf 1080949679992668188))))))
set_option maxRecDepth 524288 in
private def p26573 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1acc761831919d93bfe0478efb19220ebc614862f016e2e7c77f819d1e0633b667683949e0717b42f0823706713bfe14e862f059a0e6277dc397011e18cc31782ad04f63ab61518efa872f3bf404782610c5e09cc13a8c7b192201bc1428397030206840ce819319d2302c6148ebf00a202ec04b86890cce1acc7568c631d8a3b8e761839f06320e52756c39703023bf4047827318f601bc13a8c91050a06846748ebf033a302c0288193185202ec04b86850cc21b0413082bb0c5e0e7c7568394872f0e5c0b48ebc9db33b6435743979dfa0e5c6148bed82ee3af21fac06100562fb21cbc3971e062e7a1cbcefd011e09cc63d8eff054e318c0e9827519220a14037862f072e0e541cf83f4872f3bf40478275192209cc63d81d3050a0c6477183969e0708d46544e7b857639ec1084f018dce1aba77fc1a31dfa023c13a86310c5e0e741cc834507753bf60cc808f1dea0a743178ced07313bee12f80211dc93bd6319862f04fa0a041518ef49df3023c319862f013602741cc82d1018209f477bc2811deb075c12f4ef3832618bc31684f309d602ac0e283989de31b9c3674eef8dd21a1a1d7c1930c5e0a741d78398811f023c6544eed835a025c33486a09d7b18bc316816299970e7414e83ba865317b42f0805900b60ce475e408f9d7631ec3178ccb1dce30a40478c9107560e5418c8329064e302c631805103a60a3411882370422311c5cf86af005a02dc775c6610ce20182773c62f03260eb41cc408f9d7631ec0478263188e09945e18043199618bc3168c29046a2e7c7738169010a026c0b14ee783323b9a774c0970d12199c34c81129dcf0a14037862f073a0e64193839f18c6074c1fa4ee583323ad2665c08f1d7631ec037862f013a0a0c153829d18c632440e9826304ca311c5e18043010a05a47728395073e0eb461483f5046a2e7a1fac0bb1d92014c0d686a10d4a198433386850d5e19d404b821300d201842a483f5005e335c2018cca9dcb027475d8c7b011e0a746488263188e09945e18043010a0a9c63181d305060c641948c0b046a2e7c771817718513b8e02982110d5e198433880b91d923b8c00080609dc7014c0888ee184223b7e34d86e30d693b7608880611db71a5476cc6e70ce13b5e37486909dab0d2c19c4ced875632a20d8c4550159023e047811783323b2a047c1990c5e18b408b8ce9011e0e6405584f2811f045c6748c0b00a20664047862d073e33b40558283053a0a8c6488c7b00de06c47318c2899db06643178ed6822f302c0288199011e18bc3168ebf19da01c40b38ebb019a31ec08b839f1daa3b5e1ce834519513b56316862f02c6023c0558283053a32440d88ec5185202d40bb8bc2822f0144317839507320c6414182a7022e318c769c69d03a60844768c66d0d6d33b6676889d11423b3e28d85809d9b1adc04b866d0d193b2e317862d1d8d3aee31782a304b5023e7648c290302023c046862f0c5a058c0ba816902ee2fb45e1803100f219f433286c31d9230a40c08095011a18bc75d8399073e0ebc15d8c909d930604317862d03063b22761c1d304213aee0c0862d01563b2c757c4f319d10e5e1cb8c0a99db18bc3168ced072a3aec76180a701560a0c153829d0546318c6488c7b00a601bc7578ecb19d213bc317862d02c6059c0e280d71852060c6054ecb8c5e18b40c58ec998163b1e06b81669d5f0e7c31681b11852398c6748ebf1d8a02d405c8bc3173e3abc0444ec585761b1e04b86c10cd31b9c34241b18c5e18b405d82bb0d821b1c33086690d0a1a9c04b8ebf19d213bc27a81b102d2058a761cced0c5e3b060cc839c9d7f18b4225844719ae116466e4ebd8c5e0284051839c9d7718bc04d809d073933b667686310bc2176c1a686249d5f18cc2f485db007a00fc2a24ced86ee3abc2f485db0c66150429f887f1d7622fc67686330c6215b446285c9080608cc66b8415173d3aee2f485e1043e156a75cc6070c993ade1018e7c9d6b18bc31681669d67117c2794eb18c02186a757c6010c993ab61938ca8872f0ca46544395872e029c1ca4eab86ee18243264ea98c5e0aac2d880a907310e363198631071a0b64753c5c91d4b115c2d84ea38c0615bc30c4ea18c02193a74ec5fd1d393a7e06481ca9d3b0bb41884e9b8bee194c31246238bee194c3114e998bee0d3c3144e9783b2009a74ac0fd1d2717dc177835906213a460d483a49d1f0d547454e8d8c12193a745c5fb05de04141884e8981ba17d2743c5f70c453a1615182569d070a8412c44718bc6177425a86550c4511a6234809f08e13a06304837f063d39fe00a802307d5116622c83cd086d39f62fe8351061d18ae32a862a9cf71abc37386c0880301742004e798dc61a6a73bc2ef061d076e052802683b307640ed85f49ceb017422c84009ce7118c0564e718cae18aa737c60d0c5139b601183c90796043c18685f49cd717dc3154e6988aa11ba289c5130a16190a733c5050a02190a732c5fd0406151a276c3c7085d100e229805d078a100a275c4ed015213aa731c1950a0e11542774e6180ae114c201442f88a210ba72fc4530801397610581f9004d396e21284c29cb30a9412d4e57884a132272ac6050c39394e23f8481004d394630e85cf0609393e174837906cd39360ee82a1044528de50784b3146d266e4b884b31335) (q (ReplayFast.packedGroup 6 0x315c22c8c54822f014477d4007822e024c3168ef51e2a3ccc05583ad1dea001c64e4a578732199e1a2839c8ccb06641cc466181520e721d6c43700463b9215bc0bb01722dd2003c0af0126023c62f80071d5a15f433080bb056e0eb475d42b78cc2317c75681d3011e15f40298071015e0a2c31986310c5e0e5418c8ec30d62199435d824f05660adc2e48a5a8cc3023c756857d1e72001c62f844900e202bc14580930cce06040c1866104ca3aec1d686330c6217a42f085c90ab6295c15a8b5f0a9a2fb45e04a5794aa165c52b466183a6014c317824f0d721aec33086650d821ac477182ba9deb18bc1ad8f349d7718cc31885e90bc217242ad8f11184d199e029828b0c5e025c34286890cc2199c36086b3191e3cb47614ead9e72001c62f8053011e112403880af05163ab475d8ef51e7630440c180970d12199c3598f3d16fa08d463c8c2d0a9a073c1094f3d80a6060c04b86890cce1acc34286610ce201840018c790a9a084a79dc0070c5e0eb479a4ef59d7602ec05c8c1102762df2756cf39000e317c029808f089201c4057828b0c66098477a8ead04f608d463c8b7d0b6a02e4363818103062fb46084ead8c5e3ab279ccc5f011e045c05780930c5e3ce47568bf49e7315f479c4f079e0e0af279cc6330c6217a42f085c90ab63024788c5b50a9a2d7a003c11717f2024c08b8f151e6602ac0c9862f0bc217b419c8395000e062c3168f111941001e04981171e2a3ccc151862f0bc217b419c8395073e064c0478449015e31a40038bed17692ea61318ba898bf024c62f8c4c9e6f00ac0304f119e223af262fc08f012602bc1bb8f37181e0eb431986310bd217842e4855b18be16d41d28a569e6f023c04980af022e2fcc028844900e20a2c31780bb0306025c34286610d82317c2da82bf073e3cd61a583949e6718bc2f685e103263b9c19c839c9e63315c2a88ccc9e5f1ba433e46c78d8e0af2796c319072a0e7c2cb82be9e57010c0424f2980de014c0e98c8f049e1ac437486ba9dfb3bf43594f27838a0eea792c053191d3c8e34286e70cf53c8601d80849e3f1eec3e681ed105d3c76317859514013c6e228832e889b11242268ccc8cdb1abc35b86610cda19c436a800480cb1a2404b4005800a019278cc6e50da13c5e0e6825e991f074c109432f8c5a10ca057cc8f065e06640578b7f016e1b0a73cce790d6902be049832f03323c5c64780af18fe00ec319823504f6022278ac6310c5e17b42f0833907760e5276ac3c307f9323e0cc832f0126312c0478f151daa323a78bc62f0546096c1398399073a0d1411c4f158c5e01bc6338eb505463be6010825e991f321414a80530c5e025c34486670d663be418c839d0546319c0e98c8e9df3014c31782111d8607346338ef38546097a76acef90d872fb4609432f811e32140498c4b052a014c317862d1dea2ecc75d806d18ce0cbc1ca8ed51de61b0c04b839d01563be46098ecb17ee062c75e8c8b1e2307142774ef983063b2c5fb4ef383a60a5402986890cce1acc647c2130a9a323a76ac32f0c5e0e545d980b318260eb463f432f8126312c77a8ebb18ce074c5d9808f190a0a54029831904221acc3338689065e1b0e03681810326025c0598c12865f312c77a8ebb18ce074c14a80530632084435986670d122ecc0368c850bda178419780970166304c3618ed4990b18b4224844d190e116464246c3976601b43168e631916113c04b80b1024a2dfa197cecb065d0e5e31684f2865f06045fb818303163af46098ef31915024e047862f054e3be4788809303020e641ce834518fe18c41dd839f03020234148806f00b62ed413282bb0d821b0c33086650d7219f406480ad1d7a05d4228816900f2000c018824f0afa2f8a049c08f1e223be477a8ebb054e016c317809303263b9c1cc839d065e31fc5da839f000e110c06480ac81270a9c318862f01260eec1ca8399065e068463f829100de2ed413280b519422fe42278051012e1a1433086c1057a16d46524093852201bc77a8ebb054e18bc1138327045e0e541ce839f034206740498397000e2e945d18ba918722da21cbcc1318622dfc61c8bf6800f01bc13280b5000d024e31680930892113c22683971e2711646684f119df23bd475d82a70c5e31a41938ec09e1f1a640884f0d80c200040884f0b80f20aec784c67d1e0f1ba43614f059dfe025a77dcefb012d3c0e372869894af296c2cd8a569dff1a6477ec6e50d113bee3458e799cf20442364c66d0d91001600283f8800f0a2c31682bb1d8a1b04003805100aa19845fa8bff0d721164127857d18013be615386310c5e06641cc839d064e2fb41dd4ec99866098c6344ced8dce1a5261cc051005a02dc334c061012e19a43384b7798722ddc2078c3a872f0a440378c87187a307c66c82630176113c76240958c5e3b22047c6330c5e023c1cb8095054e33b413d8ec983ba097a676c09519da32a273dc54907f933b631783ab064e0e5204ac397188e318c0e78053011e0984319862f19da023404a81811d9230a41d78c9104f60a8c1ce839906320e7c73d4ced872e311c63181cf00a63bf477c808f0c5e3bec648829d04e231ec037828d1dfe33b41ce839906320eac10886b30dca0ca434480ad0886025a676c08f1dfa09c463d828d00de014c31781a119d23afc04b86890cce) (ReplayFast.packedGroup 6 0x1a9239cc4ab0a291aee05f82751e550a860ee82a104bd1ae635f80110bd71b7433545db9d9602a40cd85af180a0ec63248c0a8567170c2d742518d1a025a127cecb17f502be1718306812b18b431780af04a217ac76582b319022fec02883b1182e02ec0c1824f014e02a40cd8cb50d7231ac12f8095004a313c21b8287196201c422386c70b6616bc2ed8cba8d7302ec03782850d7232ec2d785b10b6615243638f290896313c2aa8cae8d73113c35c424f9d960acc5fd83b1182e060c0288c810c6a18b4317816702c6008400d802301aa05fc39e8c6b049e1aec65d86b90886112421b8cb08d730a1403780bb0d711aee22b80c10159093e6408c6b050a01bc05d862d015610dc65887390552313c79481d30a92093c2d486bb0b663c1a39ccc8118d60a1403780bb0e7232ea39ececb17f6060c05d80510c5a18bc12f80ab05060a942198cbb196201c439cc4490d731b1c2edc5b519710ec61598ecb17f60144640862d0c5e063c0b3816317da008401180d502d22edc5ee806d016a00c403c867d0cf61ba437386870d720ec412f80ab05060a9421b8cbb1962112404b8e63031632d21d8cbb700da32046358285049e074c0e88c4f186a089c64942b39d9618c415987390bda1784319833d066e086c04a8227068a09ec39d42b38bda1784319839f0e760ec419e83370436025415943b1873e18bc2ed83b08e731a4431787388e7718bc430837b10dd1ce62ed89ce8ceb0d2c19a45eb84a23d1a159c22704f5094605785ed0bc218bc128893d1d9631140cc8a5707320ce416682d9043e23042d58f431179094612885ed0bc23b2c2f5822b067a0acc2ed82cd070a21622edc38506f625a2159c5eb055a32e41d185e90bb608c431985410cea08ac2f0886f14a20b3c1608a5b0aca0acc52a4675859a0d7416c88c1117215c446145eb9d9609442f685e1066e17ac166867510b117ae2f685e1066e09442f589690ceb0e1464945eb84a20dec64942518bda17843178861059e0b3416089cf04a23b2c2f583371e9517ae3178a070bb617b42f485e10c6608ac118833d0a8225644fe837f1972159450082b38ab6157c23085ae84a318bc33240af8bda178431780af04a20acc49e8ecb188a066452b839906720b6410f8a07140216ac7a142b384a202bc15943b186fe2562159c5ed0bc218bc76582b3066e25641d88f49139d0ec6317873b0c5a27d431883b7058e0b5c0c78163015a07144fc84e308aa3282159cecb055a176c2f685e90bc218cc317822b04620cf42a0895913fa0abc4e7835d06a20b6450488dd0bd6281a157c37f0745094605785db0bda17a42f086330c5e3d1c7658f4d04a2320415789cf06fe256419e8341044e2374618854103da27f2157c261048a319c7658bf719023d34318862f068a0ee44ac818f07620c6c1138c4a84a33d34317825106b6273a128cf4d1d9617b42f086310c6618bc15a8a0704a20dfc4ac833d043e086c753425185660abc13082450c5e1cf439c8c6b1e8a098c6278c3503a608d41288b870d7a250c372867500c13d3676585ed0bc218c431783b5066e273c7a5c9591e930dfc6494f47927a06641c68a5718fd3d16113822b186a098c64042458c5e0912622c62f127a3b02348c35b0769091612e825b0042029c75a40af815e0e1412245eb83da15c462243b184860ec45f68ba91766099c61842459d960ddc2f685e106f609142f58227067a1a422f5cecb0c5a17b42f086310c5e0cdc4b483b7031e06f40b142459d9618d42ed862d0bda1784318862f0bd6091419b89ab12d20edc0d1818f02ce058c06a81c51366138c26284fb08ea12ac2518994848b3b2c122869186b625a2175c18f17d909162ed85ed0bd21784319833d068a0d3410f8a5d0a8229543008a5101d7159c30d40af86d20dac17582e905c6091434880af04c22e1c7a28bb71d962fec05e8f2102ee305c0c1817b17ba014408886950d361b9c371868f0d6a03ac7618035189e08a461a4f4584ce099461a823319011a460578f45182e063c5f68bb701621a427a2c0b70d213b2e0cb8eca8d23250c027826100c219c433986e70dd21abc3488ec3189e03ac5db826704ca30d41128c8081d718b4317817b17ba03ac0b4816302ca026c00a808482f718b4317817a928718b4317802900562edc5ee817b81aa05ec0b240af927a18d4316862f03323cd40b1838d14ae0e64057807302fe0ebc63f493d85560a7400340af83323b2c79a85db0bda178431780af05b20b1c1d5839d06220ce410f89430b5624f47a1c597011d02be0cc8631015e2ecc1558bed14ae0eea7a0c2e9070a0da279fc2e306d13bd623a85d6871b3bd415686310c5e001c155838d072a0e740c983ba871b3bd41c682ad000e0aac2f685e10c6218bc19c819d07320eec092823e9e7b17a42f0855f0b613cee22b80ac9e730a141438c48871b0ab400382ab0c6218bc79c83bb03260e7410f838d0b553ce63178395043e3aa2673c0511e7a0a143638f3919a22e5c79d8ce69e7b01445be8c7918de3cee20a80689e73112c223832f19990eb6225844707593cd606a8ee494af18bc52b4f2d85c60c1262fc6e70d712ea662f8ba9175d3c463168c7108b231ba771c6e50d653aee0888bf49d5b02e405a8b6898bf09a41328c2c98ab1a945e0c6e50ce92d7e0298f36875b))) (q (q (ReplayFast.packedGroup 6 0xfec3688247065d1b4603780711e3631c2197c8bd022a00140c781990302013c1978c6b182202dc39980970d121b4437280011e1d1cce45e80a9014e0a5c1448c7b0566319a368c18f117a304405b86ce865f0cbc08a80050332060402786d10002250c088828f1e090cbe0c7805f016e0adc1978c128da3063c02f86d11e1a066436886d303021cae02786688da70a3c1428c808da306640c080a9014e013c19786cf012e0a3c14882b319751b3e0278eea8d6b2e940bd8bc8865f02540c780a9014e02dc78d832f183d0fee45e8115000a063c0cd81990302013c65a8c2318ea02dc037828f07f6025c34286890dce1b9435086990e660e84650822b19150fee0cd86b51e36336208ac0050122063c0cd8199030202a405380a1009e18b418c811518b632d461188bd016e31d4650806f051e089c620802d1872018433886e70d9e1ad466c8459086e334401283bd078e088c6628549081e0fea35ac0a9014e11142248cd119d21a562aa85b086fb15f466c41158122063c0cc81810152029c027862d0c5e04541758c4f181e0eb41d885db1892091412f8261004200940b2843702d2315c038837d0dd219f403c8bab04e2312c1d082891d890df634386a3012e0df40d645db81220ec41d68199189e0bac0c0804f00de0a3c33443b1805200ac5d5817b179d0eb631683ac822b02a4053862d022a091e223844f08963afc2d885550866333208ac18f0332013c08a86cf0dce19c4123802d0762176c60b43b1848e00b408a86cf0dce19c445e818f009e0ec460885db816e01821fbc29718f50ec608a86d10dca1a240c78181009e017c037828f07ee025c05b82b70456304a197c57d0d29091e08a86d10dca1a240c781990302013c12382270d6a30d4606806f051e0ec2123c1150da21b9434488bd031e06640c08c69048e01bc1fb8c34848f066400288bd18d2045436986e30d361b4437286890d9e1b9c3388319012a063c0cd81810152029c050805f03aa088c112832f193a01c42be85db0b5e15542d983f7182e311464080b7048e339a1fbc04f051e30541d8c0b7012d0afe1d082be865f02a41974115863202a405380a1009e18b408a83b107ee07541138223193a152422c8437194a32641de841507f10fde054804f00be18b461e8459086e30ec1de83c716ee0fda35ac8bd18d2089c61643b1809e066418c81150e5622f4054862d0d6a31c47888437076231e2395c0a9014e02843168cb108b210dc6578025077a39ec11146b580de0454002818f030202a4027862d051e30e460f8459086e309c60e83b1877a10541fb4115917a001404a818f0332060403881150afa31ac608829718d2089c61c8c2c822b0c6402781150762152476a85db0aaa30ec1138c988bb7311c1138ca8876302a405380a1044616c40ea8c46822b01c445e8005031e06640c080a9014e0ec42d88071117a013c2a48ed50aaa32bc60e811518dd0ec665d8c2918f604561478c38800b3b2c0cd8c05176e06645fd809117e622f45fa828f031e2fbc05b8181009e01bc04b86890dca1b4434286e70ce20ec405480a7009e16c42aa854917fe302420a80048123063c0cd81991d960604053804f012204545f78bfb180a02dc1498bb70bb63a9c04b86890dca1acc053862f1d86084478b8bf48bb73b2c0cc811517f60a4c0c78bef016e02442f685e1041e0cf4027863107722fdc1d0872b0bb504560c7805f0d6a0454786c0b7056e304a08ac09103020454783c2931cf13b76053862f1d86084478b8c109cf3013c34e86dd0d6e084400680031db91ad6048819b0302029c027862f022a0a4c73c86b50d3a1b7435b8ec304223c5c63a469d809e19dc34e8f0c9cf304541498091031e0604053804f016e02c45d2817b04e22f2460880cf1cf23b0a35ac115052602440c080a9014e013c78386e30d161ad410882150012152404b85b11e47113c75f4f078122315277ecefd04291a561598c28822b02440cc818f0302013c4a18c17016e018433886e70d2a0452777c62d0c5e0dec4a94c558d36060402781148e670604027862d0c5e04440d680cd18a90246048818f03323b2c02786310c5e2fbc5fd80b705263bbc1dc8a5b0742176c1c287328bb73b2c0c78bef03322fec1d0819b180a2edc0c080a7012e1a1437386c1057e16cc2ed4eef9d963bbc5d18029033630145db819917f60a4c0c78bef016e060402780a71d4e19a2775ceeb0d093bbe765819b180a2edc0cc8bfb0526063c5f780b70302013c0538ea7012e1a14373867102f63cdc5e24ea780de01b45fa827117452ede31684470896300422c8bfe8123063c0cc80a7009e18b4317831b1286305c05b80610ce219cc37386e90d0a1a5433e8c4501220a1c1468c8118d60914138825f04c22edc010807918ab05a40b24c45833206040278c4517ba033c0894c458332063c60b80b7033632d40c080a9009e05ec5db806d012e111c1978cb094b7320418d8bf694ab18bc14e8ec0940f004404b8eef0cc51afe36e86be940302ac23746d78d9a1b5a138c62f04e2096a4fecf23012d0bae05b80b1181e0bac5d549f9819e3b2c5f949f598aa06b24e7c62f03320a741cc424d80de09324b4ceb501aa05fa46ec37b0745230614c825e917b18bc15048619d9617b42f081431e6a0cda39ec04f016e060c0d681111e06) (ReplayFast.packedGroup 6 0x31c361828f009e01c40c080970886111c2248eae8303025445e804f0d0a1b9c33881810afa3cdc5e941818d0a1b9c338804f07e9045e08b80050c5a3b2c0c08189031a3acc5ff4181818e0eb414b86c31d9631bc1d68297018e3b2c2f685e1067a02541758243030232142238449085232420c0c24500e218b4317800502ce03343618ecb009e025c34286890dce1b9433886991cf611340c083b100c10606038804f012e1a2437286b30d0a1b9c360867b04c2025415e8ec50b2606041fd8215084a000c0e7831b00fa2fc41398ba2889b013c5fb8c2918950bae316862f000a059c0668ecb0d36304208bc3ad018e025408b88bd1d961b0c673828f0c5a18bc0028167019a3b2c1f9844d012a013c1758071012e1a24372869907ee1a7666b8c0a85d7013c6388c0100de3ba208bc117031a11545d24117818e0eb414b862d0c5e00140b380cd00423b2c361869d09e60eb414b80c71d961b0c316862f000a059c06683f3089a013c36980970d121b9434c8bc5075a031c14b8ecb0da618b4317800502ce033436183f3089a0bac08b824504c21b1a369c5e107e617a42b1807119ba3cc43c046c787e617842f48563009e31a476286c70aa23c741bc8c54822f321c52d8bf700e2045a175c6c307e61134027873313962f0c03782ea8d3b18bc055825f19510eb6002862d0c5e115c1d6805b05523af40b380ad01aa31ea1d6c457174a115c002862d09e6031c22b80051d7a1b0c316862f02ce006c06a8ebb054a3024027869d18920ec462d806f075a19a234ec0c708ae1b4c76580051d7a1b0c316862f02ce006c06a8ebb054a008c6048ca519a210245d581d300de013c2a48b77191e111c35b8c050dba0c6c34e4ebb800a33a663d80ac99a330745ff4c7b8c6a31ea652cc1d17e9130626085d68da7115c00286350c5a18bc75e81670036035436982a9015a31ee06480c102fd1b4e22b8ecb174a031c3618c090da60a943998c6f98ae2eae60e8c00974b001431684f303191b0e00280b701721b0c5d54733878611140388c090c5a18bc0028167019a3b2c02780970d0a1a1c34486e70dd21b9433886630d321acc3998ba5178b044c5f94ba58c5a18bc002816701aa0334765804f03a600440158bc506363b0a399c62d0c5e00140b380d517a62d7c62446d387e63cf21bec6d30e66319a063c095000a18b43178cbb018e2f3c0b3802306fa15f42edc42f19610df60638ca5053231aa063c005174a0df414d80c686fb0df465d8297174a001431680c709e6176a608c04f181631ec631818906363b4c73d45db853206345e185db0d3718b4317800502ce03347658095009e01c4224857d18922fd418d81110d361b8c3458097016e02c46088bed175d2f0e0c6862d0c5e00140b380cd1d96013c63d8ce91cf601bc791869b0dc61a2c5e1809686fb2e94002862d09e62e94002862d06fa10dc0118eb486fb32ec1f98297174a0254002844d018e0a644e5806f06fa31a6316862f000a059c0668ecb031a302c631831b022e2f0e05b80b11785031e31a862d0c5e031a5d2c095000a02ac63488bd19a22e946374cd18156029465d8ecb0c5a18bc0028167004233442f485e107e61562666cbf50e7a3042634c4551d752e96634857d174a114c6664ebb815600145d2818d19760a5c0558095000a18b43178ecb02ce0084066825f195202dc05889cb178615f460f8bed1779176e32485da9d4f0c6c77d4ca9888602540278ca900de025c34486e50d3239ec2be8c571852300273dc04f181630a46314ca9888602ac0278ca918922fd4038831b012e3bfc75d4ce78312302c6008cd78afa2fd2614c31b02212f0e6148bed178533462f685e1044608ac19b40c79d7a059c00d80d5015a02fc063817e998b3bc43384cbb88ae0aca652c0050c5a18bc6528c6a99530014316862f18e2329677c8166831b06240c68ecb18090ca615584571dce0ca2650c4f3196904560c0811499330e8408a45db8c5a176a648c62d0bda17843188bcf18f633a445e8e63077230a41d08675022932166428c909917115c2d74001800231e6027806098eb3ce41468c4a98df115c2298cd698d3114c6374c559dfa025a159c29f0565311e14c80ac85ab0b540564c458c5a31067318c16987718b421b4329865202b2616c05b053602b234ac2a90d292dde0278b7685d73cc41754c2788aa13ca60ec31b1cf13026144829318952fee23184f284e30a641384ba58c5a11440658ba5086d2f3e0478cba976f2f0435e4bab817202c45d94ba5803e02b25bbc54907f527e64fc8cdc86fb19241be49f98c9233624e5c9cb18f50fde0278112851f0a3c1fb49cb8c9231d2226c44d19ae111466e49518d0a025a399c6d3051231aa175c1d307f50736053862f039a074c17546818c5a111c2258cb108b232ba14bc681052a0a5c627468198c60a4c65d45db9e2633621fdcecd04250cbe18d8f0685d7097c608424786fe25420c0c37f1ddd0456316862f12ca0e144e54091809e0242034c04f00d102460168060800b060405480a70c5a18bc0cc819b031e02440028115048e0bac6278c5b181e0ec42ed8c49048a097c1308021004a059421b816918ae01c419783a11896315413886e317561a0403c432f87620bac0d6873d0d4e27e43718bcf0d0205ec03c8baa848f02a4053862d117a)) (q (ReplayFast.packedGroup 6 0x1292215c5fb094110a62fd84a6862317f418843178bfa0c5a187c5fd061d109e2fb8624881317dc31444078bee189a1bac62f06e9101602e8404876301742034095884202521d6c60d0c450df62fe8e7685d70f3473a42b780b63932127c005172909160028b90842700145c641cd800a2dfa0d6c00516e106360028b9a80c327d4030417b89ca192a08bc0b916bd045614480bb07420aea066c05d0811031e064846c812f1b743654095812617b42f08ecb0319024e04b8c9d0126025c6494093819a063c75e817517da01c42f685e11d96025c19b80950c62024c1da84c1022a10a421280c7117a0df45fc80510312045c1148ba918662f645da8035016a01f208bc093012e31fa066c0971926024c04b827100e217b42f08ecb066e025431883b5022a10a406388bd04520df4066837d18fe30540c4805101760e847648ec4819b01c47658bef17ee0adc1d083ac818f17b42f08ecb012e0cdc04a863101260ed4224409781263b2c0028097172232c46438c01045e08d4604805118ae30f418d81cf04221adc36e8683018e063c5f68ebd177a05a403680b504d200cc03c40c78126025c0028b91045e315c11a8c3d039e32c46048ecb1802014418d82110d5e1b9c36085ed0bc20cf464380950c6218bc1dc8c1f01760e844a482bb049209841228c70812f031c117823502763b2c21780c700e2025c1278c4f182e320465c8c3503060a1c05d81cf019a3ad405380a9033632d434083fb0a9215342d88bce819b073c1438071012a008c06680d517ba00d408b83fb0426109c2f541178a92153c7308cae812f18c41dc8ecb085e17b42f0833d018e01c404a8c09022a10a42158425056e06242ed80a7013605ec6098c0f181a0c6c0e68edd0d6e1b74346866b012e02d435a80cf022d05ee0c48c091d9610bc175817b0afe02ec1d080971d8a1a1413086e71e421a840b481ac85d70ec4175863307422ea47624633976630c46338267006601f22edcecb085e302415b862d0c5e059c06680d50bb6303c6068bc90636073c01a82110bd700442f586b68bb718b4317816701aa3af40b4818918123b2c217857f01760e84776457f885e312c5eb8c3114b6073c770828e856f3b2c5f78bf717e2061405d83a11d8a0984131824517e9031e03880951d9600142f685e10c622e1c5bf8b7109820a24028818907720adc5ba80c70742091445e8261067a3b142148c98898301c40c78ebd02ea05a45f68ecb000a18b45bf8b711d5a2da45b6828900a2062401884c100f219f43748687012e111c7318b96898300141308265048a2df21d6c8bd00aa1d345ff83ad0d39031e0388ecb000a2dfc15b8b7116ea01440c483a1018e2db406784c103362e5c2238ee8898300147658b7100a201c43168ebd02d206b435386e30d16025c221844709e62e5a063c00516fa2dfc31686330c5e05ec06a8b6904fa3ad4132873b10da066c42e857f018e2e5a147c0cf0221024e0028093045608b45c14117806a0042049cecb000a17b42f0833d022e024c316862f031e059c01084c1012a3b2c2ed8cbb1cc60a3c4fc45db831e06f475e44c18c5e2302138c0051705045e00280930c6a18b4318862f022e030c260824504e20a6412f82cf00423ad40b280a9033605fc09b851508dd11262248114898318c476585ed0bc20cf408b823719760edc08b8237193a3b2c1478094889b0354013428f822a1a74212828f063631242be8c62889310945fc828f06363132147c28f12bd10be028805317e5045e04a80050c5e2e4465d8b9f0afa2df414c825f00423ad40cd811687eb0b8c2eb43b1817602cc5d943ad88c21a521d5c6090bad0d9615285b0851f0dec147432980a6084a175c6330c5e3bdc12d42978d16025a147c62d0c5e25644a9842512990a0e06584530159060606581b0822f19245cb407d93fa01f2049c093170d031e32383650981024e11b8c92800f0b2405640058c5e00140638093022e031c00380c7000a3b2c316862f05560e641ce8f33073e0c645fd862d0c5e00140b380cd1d7a05a4765818105061cf40c58c2285072fbc0c38c048303031c0c080050c5e024e153839d064e0e643188ebd0506024c1dd81c106510a0e3178005018e0e7402f83af10c1060606385ed0bc2060476586c3031b273c52a83ab0671060606380050c5a17b42f0862f03020a0c1cc839d073e0c647658ebd02ce3ccc19c8169004203341d5825f18ea33320c0c117018e001c0c084430c5a18bc002816700363af40638f35055633a20c0c0c7127a18b4317800502ce03340108ebd02d23b2c063804f07320e74799825f073e0c64666806f012e1a1434486e70dca1a8434c81ad02222fba08bc0c7000a17b42f0862f053a0e641ce83ab1d960ce2063c0050c5a18bc08b81670046176c08b824f0c5a031c3618943012a01c40c08c4f117a31ac1be857d179e0634395818b0306310465a418d8886111434a8cae8303045c12781810316060c6228cb48303031c08b8c810c5a18bc002816701aa2f743618b5f0ce21b9c342828700e2013c04b8443088e328208bc1170c5a00143178167004610ba08bc095075a045c45e8ecb19ce0eb408b88bd0c5a18bc002816701aa031c361828f009e06045f18c71005601bc367809708863c8c2798cd883030eb408b88bd0c5a18bc002816701aa) (ReplayFast.packedGroup 6 0x15bc2ba87a287f706ac1fd4ecd86aa043a2b0c65b1c9915762b085e30ab919a601486689d970174764cec9083a104c7064ec99c12105470c4ec59d8a106c2078e0c9d8b380c20a8e069d8718043254ec189661e2275fc1cf1ce51e9e00f80130b120fb2393c0a5003e10c2387c47509211b8e387872703da1e9a001c00f00061b8a75ec58909513aee3078349190d3ab62c686429b9f0d847568eb31b9d387630385970c95373e02e805b1c16373c204860d0efe153c70e4eb3814a02842784eaf814a02642354ead895613e43bd4e8586fe3a3273dc4d90c852e1e2c68207170e0c3a73bc05d00b639d6291855e9ce70a1c1fd466d8cda0ca214ac1cf052a0ca2738c09f013a16c2267c4cf02cd39be1ea85f49cdb036c08f4e6388ba0f542184e6180b2015c0e481449cbf01dc0b94e4d8c5e190a30cc6030c3137ce2b88eb09aeb19743214ce987c2339e28d853499bb0d0c74e4cd987be15d429a44c3898617442c0408f811e0aac2d54cd78c021862246c5d1091a14e2668c523095133362b48cc58a3214d25c8c4d30952012c5c84cbb85e603e418a44c389c6130a65cc37f074932d6022808a996318346434caf81c20c22654c1fb062d329632b84b9080d3286259861c993b379c6ba82651be5326625d8bd29927182c28e85d6992318342134c8f86b6321e32b8426990b12ec2034c8183920eea63fc2e918f70e1461c4c7583920eda638c3e3092131be2c4864298d713847504c698c0a186a633c2e1060d318e0f68f2c98b7146c29b4c57895e257a62ac0e1060d313e2128586989b08cc1dd4c4b89c61312624c1bd076d31161bc83a4988301140444c3d8b363ae261cc24906cd077e0ef81e10be90946037828504a130d603884470c6530ce0808316986306641b8815e8327064c0564c298aea15c45514c238ad615bc2b38a9c983f11d4262475f8a3614e23a7cc1f0e9e0f843af4c1f87c60f743aa4c17856a0e8a60ac5550445304e283846a98230a8c0564c0f81ba059a606c0511dd1302e13281d3049930260258026980b0744133824c980314a45ffc6110be90af678482bc97f7065c06b811e872706641b882a307252fe61b88e8497ef01dc2204bf58b062fce1bb8bf184860dd25f7c0bf01112fb61c48be385ea0dd20c0c18107752f7625d8544972f072426d8b9697b3146429b4bd7859a0eea5e9c35d0a812f261ac8bc581fa0c425e1c1fb061d2f06082835306212ef632b8642976f136c3214bb589b610aa5d9c0d502bd2eae2ca864c9753179c1ac8310974b17bc2544ba386ee0eda5cfc35d076a109c1bb85ff0c992e6e23e842a972f14541dd8181076d2e56329864287e3174c29c43e987d200641f84b91878e0faa5c6ce870bc6134a5c3c5f109412e0e26b847d09452dfe23e842896fb01b4037894296ef080c1894b758cb60b642e44b71895e18725b6c60112a12da6101831696bf19643214a5b89c2192a52ac2e106fe0c821e4c5ef09a612a402583c907d528de2ca858493fb19740e283b693f30f6421549f589c6131a4e7c6010c39272e32d82d90775257e24985cd0c3925662938525004d1ce623e84c085ab0b1416a41c383461ce20dac1c3036a02b24a8c4ab0c392536255894981fe128a4a1c2b504d524f607481709183080c187436d85c60db245ec1d704b12186038806d08792176038806f0dcd1d361a883168e7b0b341da473b80da1cce0d4816e8e571154374c46701591b9e28d85868dab11d4264406585460dc4760400980a61b5478c8ed100ca002419441b1808a021a0cac195019206c21c3c16b00f1025e1288097070d1b9626e817e8dc70fe466280628dc300ec04346df813e02742d746dd81ba0bbc0af46db8a8215140e541d98bea0764013852504191b661a5811e8223062418d81108da7115427846cf89be190a1e8c3d1079e17d2033c4150a9e019c76c83288d9b1a141f546cb8bc6109a363c2ed061d171e2e385c50c851abe05886ae8d8702ac2354181853a06840c046b583421ad235ec0d3023d1a8e0d7807b1e5e1a8a35bc68507dd1ad61558e728d67114c35346af805231e2356c2e306cd1aae04e809b07311a9e1e284008d430f141f5469d804a0fb234dc2e906d11a6615583988d2b01e433f8693978231e2346c0c101111a2e1e283ee8d132edc63c46879db631e2342c3cb079217d2341c2ab07351a0617083048cfb194c735465f83de197c35e467b816a00cc134867a8677032423543338666179c19d467b80da3c2a03ec06d00f90fee02983fa8cdf0124736466d80aa19b2335c18318710afe14482be8cc728dc520428f83060a3a141c05d05050fde0c183f680cf013c0334063809e018a108c05304210fe602a83f880f301b403c43fd80aa0ff210ac0530429044e028811282230144088407b80da01ea32fc6e50d59191e37286928c671b9c4a845478dce151a23dc6cd08f518ae36686e08c531b3436f46278dc61b6a2bfc6e90afd189637486aa88f71b6423d40118cde00422edc66b002115fe33180108a8f197c0084061816e013c03045458bee18aa2a1c5f71cdd15062fb8e708a7f017472f44d38bf21502189c5fd06250c562fe83148447016c11144a38bf6128a260c62d09a5047e02c811e895317e429f44a78bf2151a252c5f90a8512862fc8544889317ec254442f8bf6)))) (q (q (ReplayFast.packedGroup 6 0x36e4197c189065d19de00d80a102be0d8c02e8c311b5e19dc13382311b5519de02d805d1b5a074c14680b10d12093215dc00100ba01640d78d9b019e016c6d6808d0142006c08b82870ce2317c67681111b721dfc0b482bb1aca30c40af8daf06c6302a15dc001011a06bc02e877f02d201646cd80cf00b636b408b867119da044433b86c9050e02e404c8013010a09841d282ba8eff017402c8d9b019e016c6d681170ce63b5c01580ed091236646dd841b1b811a4e00080e100b2015c0a141af835e060c02c805d030e3694000805701c23abc2818144835f029404c81af08d5191e0158692835f023400080b70056191c0d746a58a12348a323c6930d4906be27a808d016e06bc050816900360174000808d0c8e058426a816b01c21dfc3d38d810836360a3bfc05900ba2eec02b82130c8614340a2464782d202640098086811b017402b8213000201645c58d351a0a033c0468d530c8e34340c181131e061a94757850919e202cc3bf4cf18a1213d402b805d00b234140c18b8b042606bc0b5877f9a4633c2347c06f03a615fa323c05d00ae023409f8d52811b015c02e801f00260234244848f07d63522046c05700ba016425580e10142006c3bf808d19e205840bb8144811b00c402b805d00b23414067805b1a3e028400d816102ce05a4076868f0c8e33b433f811102263504046837100f2345c693477f89562e0c3b646a3803e004c26d83ea87fb05ac351400f80ae01640a2400b974a10a2004c54f050e02ec00483fd0016003c73940018efe33f402e8057000234ec69a40018efe000402e805719f204e467d4d238a1a348a68bc26504ce34b41188d169a47029404c8e3b08d9340e052809908da16243a74cf999fa1dfc67c80009a03028400d8eb499ff016402b8d03081a342267cccff00ae103409c8cf899ff015c09c8d008eff353420d8cff1a461dfc02e8d949a4733f46914d558a1e3aba6a6c05d19fa33fc70180010272362a699c58919a1348e02e8ec499ff33f402e8ec5000233f420784150272363a67ec001199f007c00983eb014a026425b846a983b04fc0bf477f8272000224fc2491c9d0e5e2cb837f1d7106362ba861e812b14343214001814a026400f8013000202540c6839707d6136c235439780ba015c1cb8d350832380a1cbc413081634ca0c6c0950002017402b8d891a6e382424f840f1c090256000801f0036004c75784dd09b60fac0c68ecd0129063600d8013031a043c1ac876d09621e220c6c05d00ae063467d84191b150636209840b19f1025602e805719fa36442078d8c800b06a427f400180b206340028415082636a41cb8095031a001420a84130efe00046fc477f80b63782002c18d00ba016c0028ddd083a377a002c18d00ba016400286ef9b4610746d34005812a063402e8005063b37d420e8df6800b0a1c0c680b9072e062c3bf8eaf1cf2307418c831d000a10741b0861b0f110016002805d199e389c37786430f0b1e9c67b46ef8146028432e839a8003112c026818b0dde02e41438633181a19c4000477f9d960636757805d00ae06346a9805b1a462e4c1278d5d081a153c6a6877f0f4e157432185c10caa364a0c6c0571aaa34e43d3878508220634321865519fd1e166aa8d3900ba015c1098d570c86195432c87848a0b104420b8d48812b017402b80950a0a33ec67e84111a01141604a8505082a104c6cb450580ba364420e8d94812b0254052809900ba016402b85051d9634d469b8b810816171c699846f0f4e144c0a54505872e141431b8095014a02642e3846c9b27015c67f87851ab933fe2088eb10f111e163c285770f1133de67b8e33083a38d267bc4191b251dc63ad8ccf083232f23adc40f082a104c71c450589c204c428a8eae872f33dc67f875b072e1dc420784130a0a127c2808e368a0b33fc3ad83970a0a1dc2722c1ed0615141620784131c9614147224e4b9a723302722c413082a103c00286430f4e38e23b8ccff0eb60e5c3b88505000a01742808e67199e391420d8e4b1c653ace1468f249ccf0e5c20e841919fe1d6c3b885010a0a001402e8e3519a6392e32187a7814a02643d3846c8ee30174725450580ba1dc42828e4b9c8610747234771882a104c2828e4a872f33fc3ad8771072e029404c805d00ae11b47598ed30822105c5c58e671a913b4e7598ed3072e34e404c80a508da399e3d38e669da7017402b8ec19aae102c6a74eb38132029423683970a02141402b8b9300ba354c3218d5d0f4e10346a64e3b80261a346e7c58b0c85357e6a98d4d081a35726aac05d00ae35546a484171aad355602b840b0822353a1cbc0a501420e5a69cc01f002617ec2fc83ee8ee3017402b8d5b1aaa10446af449f803e004c24f83ea8eb733fc67b80571b9e140c09c8d38812b029402d8057003e30ec04a82448e9f1d3c3ad83df0ee1373e67f8dcf081e106c02e85031c8d373e67f8cf70a0601746e781391c15373e20a8dcf093a38ea6e7ce3b1b33007c00983ea9a7734ec2068d329b27106c7224d618b9e0c1a67fcd610ef533de67b805700ba33ec6c980a50142365420e8d910a0613c267bccf7082a104c6cb8d990a063aca67bc05719fe35846e78cf70a0e1dea6e7c05719fe01640d181450a06015c7598cfe9ac313d46e78ec109f135466b0840d1aa13b4629184d28f47) (q (ReplayFast.packedGroup 6 0x55401344c98992161a3d1c3d51a05078614c87a283af07840eb4d0d84be009421b4d0b89622a0a684c56b1d61341e25784b1152518662b58618952b12bc2588a949a0b065c06b81609a070f1c2544cff86ee193267ec4c3125533ee37385871066172c5b84cf9835205ca67bc475092933d63068558954716542cd8aa299e7138c56e4cf1896629b2677c4210486333e667892499db138c7424ce981d205ca5cac5f71729312e23a8c4a8a0f141c0a5401d803a028c12f4bbd8bee2ef266ec5951d85333e3738920994b03a462b41d783ae134a62fc4ad150530c663389a0985303a46334c23841212823acc0010eb1306e2e98306982b1744248475380021d4a578c6e70b0e2bc441385d3182703a41834c0b8b2217225fcc5170b0d2f66074830a922b0dec1d24493922a124a38ac0010e292da60ff84a6954b12b42578a9e94af07fc26949158ba2161a47cc57319d11e9e0d4816c8f470a942e447858bb2190a3bfc2cd0d211dee06a810e8edb12b42578a868ecb03a424b41cb831e072a129c25302b602b23b1c9150dce24623b0c4930eb71754183474f854a16ba3a2c4ad095e2402026c567009900c605980308d1f014c347472f8eb633da261c59509851bc62b38c28857f02ec15f46ef86be32922b2c56517b11bb61548c148d07068434146eb86a22da2147c051051d058e316862f02ca008c0b180a9086e066404946e385de0dd206fc19b01bd1b8607e8cdc8d2b021c02286948d931a4c35880888d7b10cc218847d078e10a2358c01700321a9612c80ab086113262e884c88d471144218469f80de0db234ac01900822dfc21a4693813a027c12c802508611a2628e85868d0f03fc214467f839214522e2c8610b8919de070830a8b8b01c403785c50b1219b63b18a370ec917162e287608c8f01c40378a368c530bd419a45eb86c239aa2e2c85d0ec516ae30685a986c2109a2bec60d191d14362f8855e8a0f1af40a64003800619b2267ce151c4215f46f344bf87c61d7a1fec4db09450fde2b9856d0aee2d5a1edc5970b2a2a821dfc5230ab10e1e47c8a7101d21fe21acc5650ae615c45524329953e308c54c42458052091206fc0df099d0c7605e86e085771ed43dc83e30f6d0a562fa868504a314ac01341dd83ba3a0a122c0b10d29084e0ef825e839f194c0d6c359084d045e26e86591b9d03b60ce839a812b0754111407b8b5202ac2d540578b2e1932026c6030c35004e17085d6800301640098001009a015c20984151b51015e02c80571a0e1044684404d9d5e0004009804d082a103c02c8da100b2015c0d6807a809b016402b8001035a004c5b780090f4e33fa018c03107f9003e35883288003003c66787270001002628480948003004c00780ed048a084c08b813f0002033c02d8057009a00240e7844504a234746858d2b1a7e0a1c0c180bb1d4d094602b840d1a26103402b8d31081a016c02b8d250176060c0678057009a0a1c77d831b1a89073e02b831c8013004c00780ed048a084c08b813f0002033c02d8057009a00740048d0f1a42352c6978183077e00dc05d82511e5e15fc34781cf1a5234645fc826104e60e1c679418b830602ec60640098026045c00780ed0426029404c846b052a04fc02b85090a06143425b80090306062c68840098576190c222805b00ae340c68e8d0b1a5600246a742bb80ae17e43a78b88852b028c0508a57012509160528057003e01c414a8c3b04890a5615d8294863b352c2068d588577029404c805708d61bac25b86a50dda0f745c4429580da015c677840d19e9094634b8112849b093435f8250842703b408b80130002015c10985c31aa2016c02e855d0b8a0d8402b80cf00b60134167823106aa129c15d8d251a9e346c2a883bf006e073c37885eb05290aee02b840d0f461b8c68a4213814a026423640ed801e333c0768013082a103c0078117027e36f2076c001016e00ac34380cf07ed01ee69c80ec801f045c1098013001e104c20a861e801f000403d811701c2016c02c800f03460aec2858e610e8a0d843c484b10eda128c2f285f3074a0ddc19e837f0e5d0aee3bd84b304270d843c4400f81c2003a03dc00101c2016402b814500260004052809908d6033c0508057003613d42838d5b0316112c03d869f037e18a427481af897e058208bc00101c2029404c805900ae11ac349850f029103b63d380a5013211ac23686590d46190a046ce1f1c2615f46f2407b8316044a009c0131aaa01ea009c08d00ba3b2403d808d000201740768213063a084c0d7807b0002023415d80b901c2029404c805d00b601340098647083a377c7208287022e19c460983db1c8d191e05c80a50132017402d804d1bba38fc14381170ce2304c1ed8e428027007c00984ed17060faa1edc18b18690aee02e80590ddd084e09f807a835f01ec046805d027e33da076c0ed1aaa01743c240ed80ba03840528099003e004c09f8cf708d60fac1f6850b094617bc11884d28123106c65e407b811a000402e81af1b660aec6d8807b1b82017460d80570426029404c841d1b7e1a94235407b80ba01646cd80cf00b636b4015804d003e004c6b2806d016219dc323867f00f608c46d58091039e19cc2bf8ed707b603b46dd848907d5191e02e8d650162191a33bc05d1aca02c402c8d9b00b636b401581690cee) (ReplayFast.packedGroup 6 0xaee21087b5057610ea3e1c15910f21f0a45cc8050fae22160f6868090f321e4364881890f32014433c1ed1c8a273c247875e8f8705643da88270f711d563d781e108421d543e747858bce323a3aac7c30f961b261f186e7087e099c25f40b383c2094c05986c908421d523b1c3d31cdd1d5607488a10eaa01dc21f83e316451d567228ad28d9310840f0884481670784059465f83862b5a2c2c1e51da102ce05982530b0a197c074842109961a9621081c31c8a1a4e56a876115a1197e07484210cbe209c45d81c30ec222da32fc2eb0842221c4458ecf038616444448cf507aa1a8a2c2c58508421804265862981d2187418584b103da299a2c2c60101d20a44225c61d060e12c42ea849507c621e2148c8871d620c2c18385331a3d08ae44281a910cd02ce05981e18f461a8a0e1c51d0b361602059c0b304a60bac21081c31d9e1644413890f1216194c306855d084e08ac2e440b3899a02ca0b9c2910dcd02ce175825306c610840b981e10cb6393405985dd0bb20a444858ecf0b2215620f0c42102e60d8c0e181e105230f8c7678291087e12fc03b807503a2197c60241e18386108417588e312163b3c2c881e10aba172422880cb02b630b20f0c659120e12bc00241c3884202ca0b9c6e701672424265884280ab094c3528d8900aa02cc572824308421b9c0ac880c8167015412986a51b12090c0e1817303ba090c17584210165070e210825304861a946c480550ec505ce44a8ab5121a2bea059c6e70d12161457c85910ab9015612986a51b12090c175862f084205cc02a815903860784059883683c305640f086e70b0e161434485170b2233d441741e18dce20ca02ac17304a61a946c486b102d2043c02a40b3899a2ef202ac65b03ba090c175842103c203a436481dd05d6133402a40978c2218a202ac39f06c639345f08bcd17ce2e8402a844b00da0dc40b68bdb18ce061c0598293012d158e45c8ad3099701dc21e449383da12fa0f0c8450b0a1b9c2c8855d0ea905ce12986a51b12090c21081e102e6070c2498159106d124e37381591065070e12986a51b121e144e7417384a607843528d89048610842b1817314ba1b9c529417384a6158c0f086a50d6205a40878d8904860bac210893902e6070a0f0c65308a210c401281e104b1070e4618ad9121a2d6a0b9c169048610840b981c309aa2bc20e1c0e9048618bc2108b950dce2d2c4af86590386124a0b9c42104861b9c07481a90d2618fc265895f199e1a2424984ab075a05cc03b88b6999f1b9c3178c67130e161c17a860f0a2e17d24afc8bb1cbe2b52349c1a909ea108412186e701d205a436486930c5e072c5ca8d63117601dc56a49399a22211437385850b0e1d542c8851719e924360f6826d80ee09b22b1c2530d4a36242b180e912be1e1625882430842342c3738a7e8ac710841758243199e077431788450dce24b426a86e70b0a161c49687550b22145c32c87850ac51a9601080230d4921164228939121a0f8c6c5c077087d362635887a30862075c0ed416f908a243403b816e999f32946674d5b8086021a581cd5b16060e6a6acc2e11ab1360e0d48cb89b030b3c13d4d65855a09ea618c6030c39094e0ac82531861357610f855e9ab7027405582c5086209f400c808696070b4c5814d4b859e352a6abc59b11d50e9e0d4837506ee1ccc1d38073055a09f26a9c3e31a9b03a43114d1f8baa1252618c2cf160709ec13e81fd0182021a52bc2cf03ca09ea485c909121629362cd8ece8ec30eb425587608a5b0f54296425384aa094c52b8a4d0bf233bc121815d1a9a2c0c5838af515fe29d42598ea2960710846188689160530c621086890b0e2bcc2e58ca114e5295e3298c30949b295c5988253149a0954618cd53059e30c2526c25314ae355c2fc8cef02b2293468f882a9ab307941824a4d8cb617e46778d591a3e29326acc0e90f4e2c6a6abc9450c0217e46778b7112613556120831d0501354e6a680230d45353629184d30952082467dc3c703b610c2677c65909aa393252bc253048610842c3851714ad30c62e4845106c9209e1f1843a8eab24e434489368c471d6c24a4253848610841298ae10dce2b92129ccef0486056421082530eaa12ac1d688270dce207425580e90c46183c618482796421a24591475584861d54373881d0dce03a44138ac08eab2c8c121881901d2124a129ccef0486056421082530dce1d546858b308eab1b9c3aa80e912be2b64413c3e3092d1d564e7883684a733bc12181590842209c32c84d519f612ac28a80c908a21d541294cfb99f603a440c4cfb92be2c9a413cb230486209c6a68b26904f090c4138d51164d209e67d88269aa303a44af4d4f8c5e0bd46004d4d895e2c6c3738b169a9707fc13d4d4986fe263a6a2c2f507220dd269dc06d127934e632b877e9a6b0d6c11c4d31869608e2697c60f1d31113621584a3078e1132696c5710ae62aa2691c3c71a4534ae25c84a29a5312dc2154d27896e1452692c4b316351d0e00087428eab1d6437380010ea9348e25c842a9a4303843d344378042008c12f80ab086d343605380a91a1902be07080ae9a2334444a24d1f8c022dc21b3c37b06cd34761bb831e9a3717dc32a86429a3317541824d17859e0a0268ac6091a270dfc3264d118dce24ea0d9c1b30159343e10f855c9a07))) (q (q (ReplayFast.packedGroup 6 0x20243df81ed0ebe0f7c40043a78fde06ac2c38421074e289c4388077087e0f7c50d43a780aa11f426b801f0fde06ac2c38421074e22d45678077087e0f7c54b43a788fa135c1d347ef8b0e2c9a3e2c7c5108d1f5e1ec875e8f8b1f44477801f121e24d43d7c0770e65161e02a8b6d09ae11f4215844d878e1a8a00fc4510862009400f8019096e113227dc077064310fc0b882bb87b203842144253921201dc42141ab8b16015426b85fb19de11f40ae81590842094c3d781ab14a6146c2c38ecf0486166c52b8a590ebe1f141ec896b08520b8465741ab89ae11f421082bb09f60e9c3f188330e0e3a1427382e106fe1824740851b0dce13942eb830706420e9414680d10356303227dcb4b136a1b9c340837f048607946b283a2874f06a43d380e1094612ac27d8b271d9e19241d242bb8bf611f4317842105ea1f5c12187c50fb20e9c15d47d983862d3a3e2c2f509ae11f42fd862f0c22353c2fa84310a56027c3e281da8faf1b9c344858716ae145c5ff47af84a61ebc02a47cd8c0218742558d2117051f0e63385631ca91ebe2c5860109ae05740ac847d0c3a12ac2158b83078e038402484310616076c04f81e504aa1a5413f47138c220a522b1c0e10956128a129c2eb0b1601542fd8cef02b210841298d1111de24ec49a87d104863b3c1d3859103d61fba129c05502b2056c389825311d20bac2c584211d9e1b9c2c88d5704862c0c0f5837484a718042fd858b19de0bac0ad84210f8624b4467837f04a63b3c373892f0b22090c3d78b030ac51f0e0ad87c305d6162c2108ecf0dce16442cd824316060dd42f385f10ab21f346c188d28f871f2c6c188d08e271f0c17a805502b217ec2c584d702ba11f431784210e26070c3ec88ea8f870bd42c5805509ae17ec677815d02b211f431784210f861c744968ecf0dce1f5c12186111a9e17d4218852b013e009c3e2c6950f8e09fa3e1c58b00aa135c23e815908421f143e147d98c22353c2fa84310a56027c01386951a2e1f1e26b847d0096011c21447c585ea05643738243074e1f1a3e1c7cb03521e9c0708afb09451ee62c487a28f6f194c2d447b58bee18bc17a860f0be91ebe18f820f0ab91d862c487a308691d562ba8a6c8e1706f40bf46c98a36004c42946b9891e0fc61f883048d6312b41f0849087df012c1f74693838624ba314c59b0c0e192a2d5c3dd095a1c3a04bc21f012d158e16f83748897009412c429183da316a02ac05500e908ae2ec85dd0ab107ae2f385f10ab101d6228843280ab01d402a858b084205640f58ab51022132c44a41eb83d601540ac80750456162440684211d9e0a442cd880e85231624406858b0f6e07b42108ecf0b221a045f087d8845708ac0f5805500ea162431c84210522112c2658ab703da18e43f486811301112e17585890b16108444b86e71d9e2e84121859119ea15745f085f1041e21341ba82e10c123472148cafd038616ac57c422b83d601d402a85890b160a4411582eb0842180430d85670ea90a462c585890456146c4408cd910e508ae17584211122070c3aa41eb80aa162c0ac80751082240c3e280770d4a240a0b9c2e1131501d602a842102b201d440e85890b16158c42280e91c8a228203ac42100ea07ac36480550b120564115817300ea18e421081c3105e0a442d588328523108443c422b83d61f0c03a41eb82b2200c0b9807500aa162443480e90842070c34986010c5101d60f580750842209a03ac0550b1605640b980750b121c9c320863d0c721ed4074815d02da08ac2688c67109508ae0d180e904560a4428a84bb111507ae02a858b02b205cc03a85890f72221c07481eb0ec222ea0f5c0e90c02112a03ac5c50b16108435887af00ea070c3dd407587c6162c1b1842101d210fc03a83e31d9e1b9c2cf859b0e1612fc24a81eb180a11dc23c86b8920b0bd45f683890c1e0d240ee83348f5f162c52688888d6316242c581c3116d05ce02a81590b1210840b986b10d922412358c9090f9601dc21e890889a318443178bed09a21ac40ef8d4f004d05ce0ac80550b1610841b185890f5e210c0b9883e97c30bac6874bcd8c0232825d0c891149a224a57dc4ab09fd2bc616c83b495a706a41d44ab1895e1fda4afc2f51283184419c493983ca134a486c0e902d9242e2588a7c920f18446ae48b985c218241bf8cb91a2a0c8418383a30b3e1674067818a90d307b45ec48078ca61fa2402ce5511a51fbe2cd8940800f0b6c00347e98c1e182a3ebc59b125d182e1a6842687ab07b418242538c1603aa059c8b90f6901560ac805501661f1412981e11019094e21088110386203c1758ecf0b2215741078b75043e1fa41ea87d88167094c02a80b3112a2ad43e1c0770d4b108421e40b383c20154129842105d602cc0e186a50eab132c5588ab303da3b3c182859105c2157410f89808d4b070c44888931d9e16442ae86a516ea21a2352c20f043e21341eac2e11d0102ce42084cb120501560ac80b3103a078402a42bb838620d202ac25300aa0564059875508421f0c3aa842105760f545f686a50d9220cc0e1857d105d1a9640286a50fae146c0f6848d07570b841d543d585d6108440386c90fde20cc0e185f708a220bc218860d07a60f546a785590fba238e2c88d14900f0bac2108809100a114476781c30862164440383d519e9) (ReplayFast.packedGroup 6 0x166c2128e488417082c7458e5d027e0264044817e8ea71d4c72e409f813e31022b1c563167520ae31c84d285fb0bec17e8026903b06ec0bf80bd0289204614c82589007269472b898482e705640b947ef8b2a18243254769878e10c2343c42513e9158e2c28ace89871094261405589be01520d5c227084d05ce0d583e707ca05cc2b1868708d2137c2fc862f0b121ef42b08b1509c627d4314842515ae1da451387ef1d0a262a343c1ab02e62c441ec84df09c62b0422084fd00e6068c0bf80e10eb613122b1c1730ac61a1c3e0c9cf096629ea351c51d0b362fd475c468793ea10944e784b314c5158e30086a283571f0434381ab16262c442ca8b15113216ec15682b5146a195c5cf41ab89be17e431785891a661ef42b08b43168e14742cd8c3d06ee06ac2b147c18f8205ca3ecc5cd09891f0627184df0f821312343c4df0d0e273a3e6c611043e148c2ad47c188e617543e047cb884a070a3dec589172905ce0b984688f43179424c8e868f1f165421285810ba2395a3aeca231a2a26122c2c425087506362128a3704861ef41ba417389be18bc2c48b9502e62cec3c7818d07ca0f9c5448585166a3b443f781e50d0226920d5c58305ea2fc20c6c62f0b122e540d58b3a82e7137c3e5862f0b122e540b98425159e1d740c683e507ce29942c28acb1da21fbc0f28681130916162b78eb0831b18042c4818c82e718bc2c48b950f4205cc4da86810b0a1f620b9c58902e60f643e68ed103ca273c18282e113351e863178589172a200c3d087d91a660f941f387ee900705cc1ec83e507ce1d4c3f787cd83861f323f7c2f50bf218bc29186110bea394c11087dd8abe156c3e7c46108011f3621d8aca82e716240b947cb8c5e137c2c48b9516a2273c6928a9282e72e940b947c79a2a263a3e0cc5508511ef61bb87ba80ab12e402a47bb8b2a16042e5864c8f670ad456947af83ca12923d1c5970f370ad42dd47278a461292352caeb0d4a2bfa389c26906151a962718e1c8d2b1a542b8857715351a565ac8575154d1a1e255805489f707d4729401f803e01d20aec4e30c9d02ce44289b280ab03fc224401f80aa135c059847d003d02ce02a815d016605be25c8bd2816701542fd84d702ba194c1d38159016610843e284fb11da1f3c49881a902dd13ee32984d708fa1a9427d88310f7a07b434087e90fc113ee34384d708fa294427d886f03da0c242e98539097227e2343c7a709f7038425c8b8282bb0154059815d09ae11f42fd85610b160564210868715b220dc27d88c28d0f135c23e8421139e12ac21583d908762b020aec05502b202cc0ae894511da1f3c3e68930874f162c726415d816601540ac815d0d0e1c9c2c58695106e29745a887a701c20e9c5c1469589ae11f40ae81590e26273c2558b83085601241e38431013e076c34a825504fa0ab440e8ad314791c4e26b847d0bf618bc5a4879b0c0205cc3e1861d136612ac02682f517062d3402487128e4f0154059815909ae11f421086a50e4e2b6441b8a5d0f5e230a393c42100aa02cc23e84d702b21a944e784ab1706038440e87a702e2289403b886e8d4b2b3441584fb11651a1e26b85890d0e0f1c1f384310eb2009c04f86950fde1a1c1ec87a315b220dc5fb88c28d0f1ee421880a50b121a1c2c487c7094d1a8e30e84b315051a1e1908026816702cc03a465f89c62c32059c05508fa135c0598d230d4502ce059807484a707b41294563935e0dfc52544d189c62c7a265c4df0d0d0c8629384a88577395446442918baa094a005c0ff001506ae300818d974a1f720b9c42b085212ac0708802816701542fd842108fa135c0ac81ab0ac2162c05981730fa2243c27d884682e702cc02a847d09ae06ac2fd85610b12162c0ac842102e61efc41981ed0a361b9c129824305c22fb43f14173816601540d5818d02e617ec26b85610b16222c210887f07be10ea0b9c055035602cc26b815d0bf615842c5818d0e4e10840f684cb0a36135c23e85fb0842197c12984d102e5094e18482bb0a71063626b85fb0ac216242c588bb15aa01dc3528ad48167015426b81ab0bf615842c481590166094c3e58827031a1f02129c0b30356015423e84d70bf615842c4858b0842094c28d8291107e336441e42918842015423e84d70bf615842c5858904a613ec41388f1031b12ac0c6425384a60c8448440b3835601542fd84d70ac21624393858b08fa05740ac84210522158c3dd84d101661ecc2fd84d70ac2162c393815d08fa05642c485630a3618040f6853907b21f764a8842a8f77070c3dd851b03da1b9c0e182430a722fb41ec88110fbd158e30084d708fa17ec21081c3105e13442b187dc852306ac02a85fb09ae15842c487270b1611f40ae84210f86210426888430a360a442658cd910910a4642582910aea25b2421c85509f6261a420c5fb0ac21f0c0e185890b162104373824317da210c26588568ac7319c2b1861c90872624442888890832b4427d88b68f671ecc2ba83df19cd209e26b847d08562e0c1e3804907d9204621480e118cd06ae3e281aa901b149c0fa84d29007358430e47ef83ee1fba3d1c58909ae11f43d18431139e12ac2158b8307ce03840ed830b0a4e24e23f7c25504fd1f162c481e08b0f149c0fb84d2874f12ac00241ab8fde01540ac81ab08fa135c2c387c5074e)) (q (ReplayFast.packedGroup 6 0xa4444d88b90f82219c26f87ef139d232e2f7847f0fb9094629482508faf1f5c22448b980aa0a4458f486785222c6c14887c110ce139a455c52b11a5219e56f8867113522864e784e6912311fc0ea47c18522116c48f42918522224445087c109c622ac456c4b310e922ae0f683050baa13123f7c4ab03da0c2c3af80e10fdd216672a88589153395442748a19122116c02a87169123273c1484883868a21e632d8af08e8b1d1448847c182b21f04148486d895e223242ac1ed0f7b0c2c18280e10ba6215421442918f7a139c26f805508b6249c27188a5098a07b423985d105211fbe1ec84488f7b01540ac8b1483ab07cc100834103a91e860f98201004d189e1cd82ab054e1572273c4e70c1701540b98b2689cf015431388b509ce24d40f68b510c161d7c1f08a968ddf0d6c4e5468780aa249a313c0550c16056443c460b80aa2ba2142c20106290936142824c89f7395446a44e983da1d7c247830a80ab01540b98b1700aa13ec58d4297852e189c27444fb80aa3a5444d891f157607b43af83df14f9124e442899080ab05cc02a8905092605643f7865f10d9124e02a84fb02b21bbc24989050cae1a1c271860b0f411a1e4d588851155124e48284930d0e220c44289828927226456e849315711bbe26f86ee89f7015474a815909f624143de886d8cae193c305c3770c151f66270864e8ddf1bbc2f287b48f433a344d0460b86be312202ac15902e601545868abd0d0e2c8a02ac7d900aa1e8430584e30d0e3a144d08807165d182e3d084e31d0a260c3078ac30ca6182a3d0ca1f0d0e28f202ace950fb2056444c8ab91626194c588884315ba137c02a87a10f69210e25f81ed12391f660ac886d1086138c3ec8e851c3a13e425589a116520d3c2a1484382b221b4421889890db28d451e87d989c616543ec864a90ab0f6429c484391da2c423f7c60913391f1e2ca87908f7b182446547b581fe34aa3d1c51b0bad1e4628d85828f0b0f8c38746a587b23af20b9c15902e51a4e054846a8c8b080c1aa837c8ac70ddc12186e289cf0bbc22dc35517890fee22d84328597080c25241738ac60fec55d817307f60b2c2738e951205139e1fd8c4b15710fee16581731d2a0fea0eac02703aa028c1cd86e287f70fec47b8931122624a41ee84250e1e1a4c255878f075a24ca1fdc91d07f623ac48c43fb8b561a1c47e42cb82b205cc16583fb0f222b921fdc8f107f618bc27387bd02f218a61ae89ca89cf05cc47883fb0c523aec16586a509ce1e3c322898e8d4b215464785e70c1a1a8c587462982e623c41fd82cb0c522ad46258ac88c5315f4314464599e61fba314c6290f0a2282273c68715d90fee0ac82cb02e61a943d184e70a9219141fd475d8c7216a21fdc75d0f6a0fec2ca87c710da28445108843095a110424885bb0ba209942c147c79a2a1e6c42843fb935a22b43ca8a4905c20fec34047b595da28ac2ca87c689cf1e8c35282cb0f6a05cc27348038b2a34523dac17305ea18a446886a3168223b4454462993ea138c62584250c522aca3d1c8f102e6162432987a30c1a34cc76884270096148c1f583c5044e157a3d1c8f10d4a0b2c0b9880709cf1d744cc8a351a2a166c58743fb9a2a3a147408cb903ce167c2ce84e707f51d764fa8c4b09c6109450e8e8513011a9616588f102e61a943ae864591e2148c3da860d02e619141e446a5900605cc3528c4b168a2cfc52387a31155200e0b988070ebb1d743c8cc4b16211d765758a3119da26522bdc607150110fe133843e859723c40b9862f02b205442bd890516362b7c32b8891134a18241af82cb16721654326837718910b2e32b87bd059605e45d1864c8597162432b85910b36172459a82cb0a460a0c67a457b82b223c40b98b1b15be15ec4038891114e290c4768b388c8b18e4305457b8af61e4452188b9134915ee23a86d51cae1314401875d0c8a15ec00948f182b2158a476c2b50b2a16ea46bce5511ad23ae343890291a708642af48d18d462912450c6a3158d224623a8e57157522262c48ed0910f16442708ec291031624253486f86b60532420cd191cad158e420817310de158c43ccc4b1629158e5678a9716a20f742b1486f95de2bdc5838687156d215623a8e56909b16542db484b802e00941f54845807e08ea264c4250991210e50883dd144121060b98830907f18742e68490907b17e42918bfe906307e44e7476d840a129a3a9c4b315e51d464da84ad12fd1a963528b048e431c8451647238e46240449a84ad12351c8e3918745096623ca391c8f70962244a390c4b314191c7e4c884b112e907e60fc876d19e22ba2105c2fd06e907e656f890b163d07561058d0282e718bc26f81730f7a11a20b9c1d507ce0f940b982ef02160c540fc871d9a061c6e000875082e705640b9891f0e2e13ec27c471791ea12cc49345938a3a164c2c141d582b2075230cc55f0ab208742d741d580aa075227dc4e31239075607f81d48417028c12c41d589be1c5c21485ef090211fc22484ab02e6129438d820b03aa251c4a2892b121e109467e41d588fe17bc2f28cd709f639dc3ee81d5040a394a27dc619040a13ea30cc6190aee23ea27dc72309f51c6e3a9891e8e2f13ac0b984df0b1234cc25485ef0a4e1494214843501ee0424085802703b6028c38d87170e421c7438f85b109c6) (ReplayFast.packedGroup 6 0x3043dc46678c3a139a12bc75105b639fc2c483c904ae22cc279845108d5095e3498166813316241e4863b0c6a226412b88cf134202647688523107a087c4a68205078a22e212bc5890ea2199c16d82c904ae08c42e1892e929b18442af492f8d2622cc1cc84bd03f224ba12bc2db18820b2444c85890ea218d42fc84d30be2178c29386cd04ae00fc0b48245897a0d2c0fc8d73048a378c1338dc2913316243a884d90c7622644d0894d1da122662c4875109b222641f5852509a625360f288af10db273c4a6886c915f1c8c340871e91330b243a8858909b239fc1028ed1113222bc2d848998ea218ec4aa46678c760b64467809d013607041dd866707711d462c485f90e5b1f5c02a47158e2a0004340872c8e3f1c7c3a847c187ce2262046c08d0f8127e62f885e3114127de2fc85c693cf097c4e3c09d0d85260e32c81bf111e1b943dc862d01de260c054893b8866024a050c1670142009a06fc0ff037e12dc28a80df094524d61768c00871b28a42588a0e839b0e340e647d78c5e223a2d5ca0913c627dc212843b13c5139e273893b0fae24d41bd85aa936b162426949b39bc637c41328d72935f16241e487c509e50da61bd836892d31aac361866484b70a6412d47b992d2190a218c7b908611a4e04d86929343233c4cace710b9124ee49d89ea932339c4467498f809612a24c2c2ef0621260e0cc816686db09241b646c9962a1b2459849619a0205fc4a980d51e6a012404983c7004d240e48189d90962279a481c4af1205255626c8589094e172473f80cb08d622be05481668f8327dc1c289ae8b5716ac27187c10c9e173c3038c3916c116ae44588af0b56225a49ac9351e5a27ea4a9c025004218b40b38ee50152251661d809291d724ac49a88eb128925361828f2d05c2256a48cc4d116291f5e4958f2d13ed02363eb84d1011a297238fc71f096624622d5c5ab10fd24ee494885309210cf619a812d067924e615585b09267182452a493183b611aa497cdfd1c2e192470d492d89e610c40ab81da925302cc58a491992de25d4257897e919f233c2e4491393d63cb448d490b8c2222e42fa48a98fae22a2484c37b129524161718c38920712cc4e948fd8672036c2fa48f186f630f2475c4e30119238626985f1061d03d607a802691ab21dc257887291a70bc4179802691330f9444c48b985ee22e202cc05b01460162468c0450d19233e22b846a91730be401348b388aa11aa456c659111e17247548092914f13ac0a986d29133042c44c41d783ae229a454c9d1070a25aa453c6c304bd228619a8339033a0e6244cccbb062a0bc401348959412166c50248678c9a219c325489189be394c01380f70945223e26e8b5e90db243c49a891b125616ac48044e789ce293a429c85313d5219e68a837b12aa138c4a948598ca23ae45a184e3169d214e4f183dd13c1091669b82451ae5210e07e8316848f0dec12347518ea2265a390c721143628cc2568a4e8e431c8425884af142520766fe8df1074236d23f7c9c7070a25823ebc37f06f6256a3e0c9eb13ee278c4fd85ab13c11ba626e8d1a89271804249467789be307425141b3837606ca279c4d90981139e5138a4b146616ac50d405980b202841cc8332831b2cc46858ae482ab273c02a815502b21ba40df80550cb2137428a815108ca13ca0aac7ef1662139c40e82f502b21fbc0aa86e900aa13740c687c10fae05543f7881d05ea05640c687c10ced21062f2842a831b251c495818d121d207602a84e70dd206fc02a84dd01fe11240bf8bfb103a31023f7c05509ba18bc2c78d1a8f8307b445246e980aa12dc273451188ca1ba20aac4e705de042c188835102a907562b48b6282ab139c28882ef02160c441a0862f00aa13742fd86590c860bbc085831502a20c440aa8357044e075423f84290d0a0f1430985bf0ab91e1611a81448a230bbc273810b06220d0428846c9884a2b12288c6c90f0a0154177810b062a054426e851102fe010c0f98089013a0e6c12c86e28f0b0bbc085831500aa0544188815511220ff2364c0550bf61374317858f0c851a1e1a889ca89cf273c273460b8f420c3a0b9c3e302e513ee46281ed128d139e2738ae902b22c543c28ac489cf05642738b1115ca1e1456044e782b23a5427384fb0f0a1c3c1f08a6289f72ab4446891109d307b442044e795ba22644218ab8892718244d1417387c229aa059c47515d1015602a817301662c5a1eac51d0b0502ce059805502e6273c2598a7e8523038425140b38c16015602a829105de0f5449888b305ea02ca1eac2910be60f5426f894d139e1a1a1eac3d51142139c02a829105ea0564249888f10a6229c30284750d91124e274849287ab139c28d805505220bd417782df119e244c30281591dea24a202ac2910be61f0426f894d05220f5427d805505ea0b7c18281ed10b1015627d83d500aa230c3e084df052217cc42a44fb87aa0a44177805509f625123e0c3d505220bd417784e7114212bc48c8995110a225227dc2f509f51d162ba88e08e2f06f437743d58e2e0f5426f86870a360a4417a82df0be6094c45688a88e2f0a44177868700aa1c5c4e743d58e8a1a1c14882f505be0f5443688a88e8b1a1c14882ef00aa1d144e7468780aa229434384e709be146c14882df0be6094a343c29105de1a1a148c2911636))))) (q (q (q (ReplayFast.packedGroup 6 0x17dc2fd81f890df17e42fd868a8eab06f4437472b8bee17ec2fe8755124e2ba4074872b10411e26164821b047d1cae2fb87890bf22c9c255863f0bba176431b85fb03f22a1c0df85690ae614545968b3303361cac10e85a70ab51d56070863f0bee17ec2fe8755091e12c40fc88f501d21fd40df817f00e6110453147558bf217ec3aa8ae081af169c06b49538b221e42367c5fb0d9d1a7600b869c929316344a2c2071da124d60ff89318b1a134a172c2e5060d24be2fd862d09ae190a496c4e31d85016626a84dd02c100ee01d80589253010c3464913928a0f1c04948f18b2a160a0ecc58d03b123ae26f842885270d04363421585260852031c0b100c50a96152825e9173114c1d848b3868a22be10f8238914f195425a8e86888b0aac2d743f9819611b21e1c3c3088a0fe2450c60512e1226604d80a908d9223e0cf8e6c90cf057c347c0150d1d003e146800e8d1f008c1f64323804a008c17f868480a716245ba405180a2014c191400f8d1e003a2ccc58b04f505ee2cc817a9057041418b435786ae080c18785e70be220ac213418986aa062242cc8d3004e03c418841898b12080c4068e6509a60c4c1e5804901e2009a089c31f0646062408948538c5a13645ca47b58bfa24d23c2c2430d591db616c865b1112172422b85b1055234d2348c2d90cb61a4219fc33f1d390b4e169865b07711d862c585608eb315442a68e0c8eaf373418d8dfc8e87079411d473586960cca38ac4df12911c4e26b87c28cff0d6c0a545ab8be2178c19c45878b16196c16985c889cf021c140449d89be1ed2218c58d16d10ebe2c685868643135c5cd42c38c5e254a138c60f0caa0d3c642425b8cba2e5a122c7130751085e4698bc883b307fc76841d780920faa0e0c11f05e60c4206bc0c91e7502f625b83fc814b12dc33f40a39a0e29d42598af481430a0413f82c304bd023605380a90b5d00062c4800104060d5447040818e5e357a00dc119067100062c4880d0bf200040ff82cf1a96129c26982810bd214940228081111e24c400d8d0303ad0176308821f0fb9016605e8088801714941f284a88007129c269852507d500063a8805909be002c2c480011da2079402c8d3307ca148c077880d0006224402d805d129a1c52001c059000234cc1f280ef0b12203424c8003114e24b2001c751000202342d284310b4e16446998059093212ac2fc85890006137c0e083e501de203429185f90cca024c05080dd0bea20f42ff861d10ce2902046c0011a66016424e8499095617e42c4800309be07043a8880d04ba0f9429180ef0b9218c4757868d02fe009c4b480c90676055c06e88b308a219dc06b883d0bfe187404640018002196402c84df0ea2037a000c589101a1d442fc858900b2137c00180a30002268431880ef1ca6029425384a9085217c42f180f703b102963a885f90b12016426f80030146000407783e5042e2242000c0010149085e001805907ca0f643a885f90b12137c051825d134218c4077868d0956126424e817f027a19dc0dd823f048224c402d81e50a7a055c06b87610bfe085c2c8861d148216ac1bd8858842f13ac30e85ab1e5a23aa077c58907ce1db2051c65b16ea07040e2846512720ee2001c58900063b44119823104e2016426f89f6811b24640468dfe800716243a882d90592000c077805909be002c051414f875e024a077c4a70952089411889f88147000c3a8825b05b60164051846a814b1d0c3ac873511e21d5a051c3e707ca0b2416c8589014a02a445c839901460f941f381db06960464199822509a617c42f183368147149c0fa821703c5002e32c80de8007016426f8589001601641f280a303ca1c540fa8205000612ac448400380b20f9420282db014608140448231044a08cc3a8825b01de11f424c8761000503be2fc80a303ea08cc11882710a7a184c3a885f501ba0bfa06bc0271ca63a22051c2c905b601642c484a709a631042f785270446028a04cc13f0131028e26f80ff094619dc0bf8099827a08f202cc589013234cc44c87510bf20f24190876d094e12a429280a30bd222842f185f1069601640ec8119029e0ce419b821b0731028e2f488a10bc617c40f284e70cb2172423285b1014607640ab81bf01de091425580d70f0a051a122c245139e214c79689269143196c44789a09133162404c84a70462089416482d90952178c2f887511142162404c876d094e0b6425485250bd207943a883211a6617e444784e7915e139a333cbfb0285139e38a84e702ae009a273c6670c02139a350c1c50dc9026604c858911a21d4426e86a090db138428a46c3827204dc11f46a18bf2260a122c9cf122624a424840999cfe1d4404c809b02ce229c4d74099813209143a88c410d4207d44f3834b03f21b0a3dcc21b0b611b0e25e89b3139e2292350c58904ae268431885f909a617c42f186cd007e0d2c120424581321d4416d8c4104b6091212bc5891da2148c10f894d040a1a82122c589048a081429e8233044a08c41f58b91078a12f40fc80039c3238246f18d731a6e38446e68445082a153c058828d000509162c481690bf2134c2f485f10bc61b3401f8244813302643a882570d8607940fc88a7135e21b2361c5f90b123b4426985e90be2178c29386cd008a00fc024823b02fe088c0dd86c28383196c467809b0382) (q (ReplayFast.packedGroup 6 0x2eac554461b8c362b1c3008571183a0e1454e8bab0d2926be255871f030307140c089ae983b2f044bb4197837e065c0a349099212257448483851389077e0ef825c982323ec442887a981b0d6c57b4c0986ee1a42240c4b70901186e450861a98031d7c34a45718ae22a12413c82708b12f865ff82190fb92b1e5f089e08e3717bc56340df89be037a1c3ca8f070e315a02dc71b00b5121638d848487a71c6c1e9431b8e360c6a144c71b05110d0e38d834282231c6c08841038e36040a05ac71b0169060638d818095ef1c6c57b40078e36001a240c71b0901094638d825084231c6c108490b8e36242a4acc71b12b1035e38d80d684171c6c10541898e36062210bc71b042d216638d885883671c6c0d948918e362242469c71b11a51f0638d87c08a231c6c28847a18e361e8217ec71b05f90a5638d829484b71c6c12d42d58e360b520dac71b0369065638d81948d6b1c6c35a40ad8e3602b2013c71b004d2ffe38d8e5297eb0bbc1aa8bc297e3201c4b84aef8bfa0bb4577490392062782552caa5151d2f9e0f6853697c3276c2b889de8d370de434d4bc192fa15c44bf41658b1605920b9ca7902e62a7a241c48309812ede4b888f50fea30a45364ba581e2182e38d860a81eb1c6c08380f49743081c2c688e0973f0d4c32e8c74973719747934b978be60ff25bfc4d716fd2e567188ddb0a9e38aa374c58d0dd123ae07e89848eaf1d5c6ce410b821623ac2f9831097232e442b8857714fd2e4659285751509071e1ad81c690f304145e085f306a63a2c05e83531d3a11a434986ef10f22d8e19d80ab07392d7e0d186ee8c5706f40bf8bfb0c552d7626f84489417282c2b989e08d2b1a545ad8d2d16c90cb625e81f91c31016e19683d300b51ed6037806d00e235aa362c4db0891121672984288687040c217428985120d0a1e9c62d0bea0c6e2428483004d0a261e987b4822b0d4c1d9400d86360454144800d0d892d662818468949f06641b78a4e95a329a455983e115a111be04d80a908dd223600f84588eb312c444641919c421d646e840b78322047a015c02b016e31e25aac0cb08dd2d3e2f385f10ab502be25b80af07f928960398a24969b115c2374b4b83fe0b3c44088c792d20a023e9c8c70fa603a44a74a659cfe29925a4c1a918892d16347815e941b0dec79f40d981b2036a150c5f10bce17b42f981df05420a942ad410381e6040c013432189ae0c82034c0b900d12586317896082ab14bc0aa40a58cba02924d7c65d135d063e32d818e8aaf032c2ab473986aa283222cc4d70e71021e0ba8086832f065c76341938bc217a403d855f08c218b422c8445012503260648d01032523f617c88fc84b712dc12d467781fe19da15ec58d1a9504460238e96801b3c0c771800d022102d60cc8c1080f302d415e807896870f141f64b418ace2a82367c58b0d9d2bde57b8586967f17e46374b358c1a3b441138e74812f0d3c04b41e38442078a4fec655084d0d261a489fc830319740c089fc965312dc38a41ab8c1a148c76881ab0fb926be26e89ae9647165c2db4b118c1a3a1a582c4bb06c21512190c321089a1ce2581c5f91d59064e22b819284af095c69940a589b60292566c5fb15992bee57a82b706e919a63348b630b362d92334c5950b2e2d82058c06d009e02c43344343868621640808e9c84df01dc1374af788ae21e44e580c903252bd6153822295e706641cd400f83a6003a203c30f0bce101a4d9c2250b9118ae01d8142838f071c31544f789ee0e92427c84f114a201c4514537936614da578c3e1092d18ae16b83ba82cb194c315415f82be05940cd84c095df0f442004a4d80921ada240c35509b6041425185f308fe120452643f786ca24e41ba418f8b1624ba043c0d5031e0582020c041010d0ca6123896283ab0ca41fb81d50aea15bc5aa41d587ee2d7429783f703a92bb61aa8842959b19645db4ac98b1607f468b4ac788fe017218ac4a50be20c52560c2ed068604041894ab983f60a4a55ac63907692a5e2c5846c952712ac38a46f18aea14ea042c0c101090a3e31786ce83270aac0c9421586360a3c76f82148d0b18ec0bf4557853e170c16e432986521bc41ac8aaa8aa7061c61a44878aa6155c2fa40db833a047a02dc05b065a17d434280db1ca6121a544c185051218ca108c685181100360068210939b162c16789e692af255c4b383851399255e1bf837b12ad28ce51987f101d223ba537cceb19a6154462e4a658092043a52bca570a9a153c66a4a5798c2152c6294a5583320dd2528c50b0675293e06e815e92130dfc48445eb8ca617aa526c7a10625292616c8240948f053436c8144948b087c11f4a3186f230e2460c34305da2302516c07719d128ae10188888c570b3c2e445798492160a031c0290af2018c3158678944b079413c476d8b121db2511c3b3024a0cca510c5e70c3128766ac84d29427148c306855f03563b42286c5e70a190cd610f855f0be20cd2508c21f059e34c2506c1fb108528262c58b94803b09fc140801d188d27ee2c683e7184527e613f89f7817e021a4f3c1fb04f50b9e17380e3060d26ce2e98304935f071428a49a18832331a3fbca6f01d21fda4b4c0c103611cae0e486ee891f1cac4b48eb10e5617e42fb85fb15d22c9c2478ce6930718dc31e85c892d317dc2fd818c92ab) (ReplayFast.packedGroup 6 0x18741838bf708822ac407080730e1515862b082bb0aee2b9a15dc8fb0576080c3508aed05751a8615d88fb04060aec1aa88fb0e4e3b4473f884b0c820df418783170be6012467d80d485771d4c47a82bb11f61a843a987b1000e1a6c4b882e10d020c1c0f280e10e4e1b8e0df88d10dc91a6e30a871f0e42015434d890285771d4c00386e305751ec60038bb68ea71d4c00385610aee12c446b475389621b8e47d8e5103ca1b8a350c9cf095623ec30a87530f621a840c087228d43356435047b1800e1ec2350c72707b212c431180e10d421f4c46a46a191a21a823e9c615014601541b689028f6318541ad89ae8ea7273c25886170ac223ec00386150ea6249439188ff0cba07241ad8ba317551d4e258875303ca1d665ec86810fa91d4e25884af09561c9c76883d90c7219043118d4d0fee1ffc3fe81c910da3372371c7b10e4d158647d81d911f6222410189cf0c2a23ec2b0888903ca34cc1ec8001000e1f4c3ac880b17ee2ab22b0c8fb14561582313c6e30332189a2b0c56111f622240f286150002001c3f084b10ea612c430a8ab117b21c8a3f0c8fb1a661ec61ec883e8ac323ec44481e5000e15843d882030fa725bc34088f28f6323ec30a80011112080c2b080070fea23d461489708ac323ec2c485f90ac21ec4003898d1e8227923d8c8fb03b223ec2c485f90f6215862b080530b4a294437747b191f6014c2c888fb0c2a000469983d90962222410180071caa1ec449287650fc11ec63e9892910761d943d84929849212442e885828fa71f4c24b48fb800e185449485710aea15dc4dc88fb1ca924a600389cf11f621f213ec58b0c5e295413d827d0bbe045c6ad48fb8aea224e2588ae090fb18540fc872b0ea70e34255875312e1116e2fe845b01fa2bb42f6892890630e544ab8dfc8f7317f40fd8bf506aa2734150830e8ea70dfc60e4735826604e41db46df940615bc4ef46d98ade15ac43e44a590e615bc44943fd853e08fa1f5c043008e05fa19cc5231cea0f143ee432784820c9c11d4315862a23fc2b7893e824b080c09243158ad6248a17cc3771755001e00382f90ad615dc540400785f2001c18a856f15090c560038b2a85f3001c17c87cd0dbe1f34308821f1cea1184236431385ea1a8a12bc20503ea009a110cbff0221049625283150a4a149c07c411d813a280208cc6df1699044608180bc80b700541f381110441001e17c805b000e162400580ef101a2ffc300810312a20ff2088c00b0bf212a42f785e90bc60442003c2f900b61854000825707d619642c480070b9218042c884650b6224e4053821b023239fc39a86d9047e0494095805914b6145208cc4a90be2178c33a400788ca0be41028589023208941198231000e047475e8a65062504762f885e312b2047419c43eb85f2016c12b86590b12129c001803f07d6172411d84650f710fae17c858905920b6c253805b0c2a0004001803f0232299423280ad06960c4e08d81b902850466406834105da080c73284d30626149407c81d680b70be42c4880d00b61854000834b07d61d4c00580ef0206009c08c8b6d028e052403581ca8ea71854418469995221fec5398ca511f519be258875287d7162432d82d91322014a1e4c1990d310e3e3498e9e8687356c13e432584b20a6404e88ce849f002c25485ef0a4e0d0a110c4a709a60f9c4ac405b8c2a0be400085891a66222402585230c22016c00587dd0442058c1c7405b8096148c30885f910960fac1e484bd03f20f1473a8229049e20f4337805b064a0522456c2cf022e162c31680751159037e26d85fb0cb203fc0df84b701be2d741d388d102fd275e28e82e30523180c61885d7060e12ac239829085f30be42b789d714fd0be64eb82f91641275e17c85670aea2a02441c4d50c850e261c48882938b196c55a85c89217219c5bf40d581aa057a1c8c04502fd0e3e2fd8bff1215049e09f8127067104361c78391015903e608680f891d314ac4744909833613c2474c5ef0a52040c25144298c8218ec2e44111822210a2422c04b10891d163a288e885f3273c5c88617043e184417c83770c9a16442ad855d0a5214fa480ce910fe90cd62598575162d0be61a5821f0c2219d419a8333169e118408d85a7015a001c0358a4481f303e4013401b85f2006a46dce911429217e1008ac083030d6c0c047e586b62a7212dc35b04b515c64f08c690ae229fa3eccc291201186e543815d8c361f944b889090fb23d044ed89d910f2236c442885f031e275c604860502b91f663f28971121227541c286050fb20292484c9710c361f9456389090fea3d044e98903039230a434388da921339544b847e5958e186c4848c2d186a30ec7a089c50fca3a444ec4c3b986a18144848e5509563d0426d8659138a2f065e083a4986b24244a587d512ba30d47488974986b273c25586010cb2136c48a8bc183462f02616c61b139e25c461681f895632ac43f94c2d92120e342558c1d874a068c32c83a31d420ab42708d150a2a164432085c8958f2b1c38b861a925306fc372811712512b1e4848971183a2b1c3028e55095603fc5c1864f184729ec2718a7c983b25c456381f91ca92b1e30d8909158e25c25e0c7d90a292b1e26e86591caa12ac0df8c6b0a2927864f08976953b197464049e197823ac230dc61b155625fc4f083850c12))) (q (q (ReplayFast.packedGroup 6 0x34521fbc07505a60abc50b42cb8b1a0b2a1b2c07518520b4a0f8c2bb014601d430a81f1070e0d945398567000229c21c3c58b00ea001c30a8659000205743eb82cf0bbe172423283f686cb18540008075000e185430083650ace25dc5528e5486cb2dc454841f181460aec03a81f114e6159c1a18a7083e3028c19081f08687162c5a543218cb2162c03a82cf0b9239c4232836506070d0c13d41f18146162c15d80750d32159c16781f1070d0aee03a85770ade2cac05180750c2a0c8415d83028643162c2b7857508fe0c845a58af888ff162c2b78575169624da190c58b169612c42b785751aa220ba181c58b0ade15d457c82cf03fe0b2e140808300050aee00084b1059507c65b481ff118d028e051807503e207f6540856b150907c605189cf000e21f2052c97918222a62051c0a300ea15d42bb856f014a12c420b8af9094a2c042fc85890e5a2acc5fb880e814b15bc03a8007100a01d40528577000e15bc72a89be814b15bc2ba80a30c5e01d400380a50cb207c426e8b3f03f906061ee8ad0814b15bc0518075000e029472a8992814b395402a80a48147028c15d847f11ea12ac03a830305a60c8417084811826122c0c084af0ad61b645538587143112be550887b0b0e285a245c7fb0ad61ffa181c617000e18540ae8001060621cc4e9896f18fe29d2181c75903ca22044da83d90a2e188c24583030bad11fe15d847e86431b7c2b589dc85a7001c4bc856b12f90aee03a80070aee15bc15d84b1082e245c25289e913262c0457f8ab317ee203c2c38717145d07c603a8e550ade001c0f840a380ea001c30a82d302ba139c46a87230e3e240c05183210b0e1c8438b8481152a12bc2b58a908b0f0b8451843218492185439180070e3e0b8455886991872304c2b5851d06f229dc2c183210e41139e169847f9caa11fa240ca730ad629da23fc075000e30c44bc43218b22014a169c0750ade19bc15dc56f00ea001c15d88050ade15dc03a80071caa264c4df8e51107e07941ec8880857715bc2ba800703fb39544db41f1932602966a887de80eb07c4052800700ea18544a487b90ae107c603a82bb014a0b4c190847f09be12040f281f103fa2ffc00384e70f8623d2273c9770f7a2322240c07505760294169832108fe001c30a8571059e162c13d828104aa020c5ff88a11526187223fc4df0b1a0ebc02d800b0e390c8603a8615000e0aec16984df014a0574291858d075e016c498800b03ca22442558e5506410b4e05281d905a50c864648f2d12950b4e00382bb00ea029407c86050c2a15c42c5815d0c5e2b34169861d0956198c3718e8509c2209a169c60500ea029400386150ae2162c15d815d0c5e2b342c385910b4a0cec67f82d281f318542b8858b02ba18bc56687d512ea03e44ae81a909fa1384271888d12e503e60c7858712e6164449640a580ea0aec0038615064215c4052847f040603e223fc47f05761124052447f80ea185400382bb014a137c19085710a46228447a861d0956266c3e180ff08fe2d741f384e6814b0aec35a84810d6a029403a86150576001c35086050c3a12ac331810517061b8e1bf8c231d4103e63e08726814b0aec07c800706b6029207cc2bb00ea001c30a83210ae203e435ac6b50dc601d434dc1e50d351b8e03a82bb000e185419085710a461c9c76883e707ca190447a84e70f851ad615d8075000e1a864bd88490faa25b403b843d17ee10941ec897316fe1006070817086430c84444820300ea0c8444481e51a660f6430a80010d36001c200469b8d0223d2200c8490faa2fdc4b6432186420aec240840100ea0c844e784ab0c2e196415d84db000e25c4350869b14291a8600382bb00ea0c8432c8401139e12ac30b897109b61a6c35044018e560c8603a80070c2a057415d8055139e0c84200862b1d1e1ad2315ca1506fe18aa35ac0750d421ad427bce8506fe13da35ac877110a23da350c865110a1d12315c7f911b62a3a200c00713350c8615d8075139e12ac34883771d4213841908c2280eb15d42bb807508020764592440188020aec22480750aee15864e784171586228c5fb881e89cf17945f04449896e03fc3718b5c880301d42bb8401139d04961018aec81f304943758eb707ca0bc407c440189662c72052c4df01fe18aa03ac56103b20aec2fd85610d42136c32c83a700ea180405281f103fa2ffc003857512ae0e5425b8111176a0f1420082350c3a10742088d408803255c1ca8dfb082220c2052c2bb0cb2162c16784670b92169426d84b701be029400c84e6814b100405288ab0d3a2102052c281020625a422440758576136c2c585fb031e161c6ba846700ea024c35a80a48d4315840ec83348ac30aec35085611a660f9c2c4870b8016203411046a18ac2273c25986151a660f64000889b102e2fdc55d469b86fe2f0219ac335000e15d472a8bcd1361158615d82cb0ac2037c19a45618aea0b2c20b889d0aea2af45fb8818859739542ba800713390aee47d81d911f61a6c1018aed0d360aec2b088fb0a460b2c53083d90e1621ca34dc2bb0ac2001c4b788f31ab20aec2b0887311e6001c4b782e10c0a23ec3938ed107b21904350869b0ea60c1c07086e28d372984439896f0c0a18745fb869b15611a861ec88f310e61a843a9861d095606023a9ca610e172fdc3f946a194c2) (ReplayFast.packedGroup 6 0x76c1a880a10052030c5cd82331085030e01480d901fa0d440508029067e0c5c188823305e606f41d980db028d028601480c30cae0282061c0c30052036432e80a081b321e425e40c3805203f43aa40a1837a03f4050402990f200a2043c0870a9a153c70740879b96152c6e94067856e261a023c58911c100a60148353008e04041a9865b046610b454e83bb076a3a744c281b716c5011e1a98029149200a406180f106a6196c023830d1d6e1cac348868705b2071c0f981b7026608fc0e686db03f2021c0338331022a0364142800b01022a1a043c69106a60b6411f82a70d0e06dc0f9865b038e011c07887a1015a169404384290329030e1a9865b0622179c0e780a1036e072425e80c281430d4c05083b682030c5c09789ca81873a740ce4029838200a41a981db0202063454e8233062e03840618aa9040e048a080c1c103b60d4c014843f097a07c408c8e7d062e04bc01081b111c218e41db83bb053a08b406181011c322d94554856d16c106c61a98029038210fc0ed84bd0361046601481c103b604645984207960e0f7456c41db86a6150464381371751070601481c103a709d459841c186a200a432b8c8719623aec1ab85e7061e07cc03382ad150610bc59741b18d2a38620cec1c10291048e24b8b06822b0d4470c40c386a6046418b86c706fa04bc06181370016185470c81f9022a2e7a08cc353001618541198a9d065900a613a8028822b11ec2364101969e14341ff85ae81df184433a40c3813a026c061839d0229036617685fd15de0f440ed40a1862203640a14067847e2bd41da40658e5e3b02014c02900ca2a1c5cf8353153a0a74645806501420464410859501de04044fb8ac51aee019c03b88a482332ba447c8b268163092444b40a180ca2cca033c353170e163410382d10362212c1be80a080cb0d4c54e865d04e212ec2038233033900a61a98029166612f40fc81190b2a386a014c3530a82195c3f4857d00f6195c1a9847f0c5e3a4c1be80f1026604dc091873507760e2c15686bb044a01940b0827709020f6c7108d9f1ba637a46db8d3d1aee060c0e9828d016200a403384430762383a240c5bd0ae615b41ab8b2084ef2a141ab8657077601ec24084cd177a09dc2c74481899e2c942b48b2a88ff195c1a9847f0bce0c440998735077611ec5aa447f8cae0d4c213447b8156198221fcae518be2c6a21ec3dd17ed03be4c280ee885f16f42b9856d16a510b60978c4c88470f841fbcc150a6906b630681ac874f18b426c8b02814b1b74052438786aa2dda1b2c89314fd0a6e14d8222866b162473241fd85de07f2150c5df05410cae31a896081b30cac06c432581762a22190c659074d0c562c58acc85a70f5c2f2855e84ff0a0413f82c104bd0b2e054890a85770b741204195863610b40ca84c0856f0f844c042858bfa293414286b68523115c30c402186aa234c010427580163ac2137c35b037a199a010c8590042182a127c27517dd07f61aa8ba5130906761aa81c9173e141c0ce867e83e30804080874c83cf0f646a6418981c22dfa0aec2b504dd052e16687e4820f0534069814a81f317944558bfe81ef197c58b408381062b2203fc07f159103d658784e3163103ce16c8241047e025415482a7138903be5278199014b2ecc18840a3988205fa03ac0a3040207cc03a40a3861e0c5c08388d280eb03d4469831080a32bcc177837d117a0dd2008c5a70ab9002e028856b001600445424051801601d4540400b80ea004430a81d5001601441aa8ba080a301d4008800b0c2a075409285770ac20046005801100a201d400580070c2a05740778a810a3a166c61e85630b05016e4e681fb059e0adc1aa823880a3002c0f88011840626d42f881888017016c03a81fd0016016c47a400b80b6028c2fd8075000e185400584df00220e1c000815d01de1d8405282e100a2147414840a5800e25dc2b389788023016c003800b0146029426f85fb0b121cb403a801112f625e44eb894a814b028c00584df00b601d400380ef014a159c4bb82e1192611cc3e1400b80160d0c005805b014601d4003832101f203cc2b38c0d0c5503ce606805081df01d45a08a9a80a32a4450b84f7139d002e07980a30016136c07b80118f8617bc34081e51369002e02d8a8300b603dc17080a301e6162400580ef0c06122472a8307192612ac07080d108e601443408b83094610bc0f28035086a18ec1ec8cb5136a149c19287b514c621d40f38011087e1a22008c425084611ec00840f7800e016c4b840f381de159c02d80a3000e2a6c4bb82e114ce324c3e584730e262a2a077c05b014601d40038979154221ec3fd82e1014a162453480ef09560c1c0708b83151a093c21283d91b1503be02d8075000e39544bc405b8ade15dc03a8b2b014603bc06f80a301de137c03a83350b12002c02d80f30956203444840f389be016c005856f000e203401380f702ae12141ec8e55137a26242c289a881df03bc1a181f081df028c0f880ef0b12136c02d870a81df15bc03a80ef082e12cc41488b117ee2b2a077c0a303e201d472a8589001615bc00387df137a215c077880d004e03cc4c4807717ee10f41ec842516fe26a20f8c0750aea15bc59040a380ea001c30a80a3057607c42b8831505a612040ff836509160b2c15682cd07ee15ac5538a191546)) (q (ReplayFast.packedGroup 6 0x2d1203ac275115101ae25c867c80a3011c028856f0301016e4ff8249117500ee27682cb0d79007600e803b08b6016c1778bc50039016e01d85fd00b60d5c32a806b032a01d4654858e80eb03f400e406b80b600ec00e80fd0976065a02dc05b00f600a413a83950265016e00e88eb003a2f1401d801d0be60bcc07e8843037e2fec0a1814704522d3c2868101011a059c28184f280770074475801d00ea11a401d8bc3139a0a8402d403b80520074234806b0002186c01d827511520e5405883d9078a02940788119112a333408a41199c6215a408a8a04821738c471584151a8d02c6012825d005209d41ca810b066a01ac30d88a901e207e425e8e23016237b208ac8bf16c231fc4e040b187c202c206dccc519ce2d82058cb07016227aa052c1eb1789019e2a6854b1bad01063168e7a8077007403a801d0082040423080250dda00ec033867d1d36179c30683110b6204dc1fe4067805209d41e788a900ce036a01dc041004a1bb400e8461014a01ec3a785af035a150c14f823f0c72279c07e803b027a1a12052c01d00820f1408583cf020200a41ca82751152019c0524101879a01d2078c9ff1376071c45d408b892e1234248406b9d36179c5e4406789e6118c484404180ce0d5c020801d040e2f142f985f1093a0fa41eb821680cf00a400e8bc50be21ce40208275024a17cc42181e50382019c1ec81de80cf0f5c03a40598a520b4a020c01d178a179c0208e9b08ba398c510807a8083007407e845d008211ac19d806b0299010600e8075078e042c25e402186520e1412389c8803b010400e837d03ca191474580210a8a09d402c8aa9023a29e202cc275008e0df41f481e51c0a06343af8b2680a315bc2ba8af880430104010801d05de18bc2fe81fd07a20f3c1e6898517ea00a409b8051090e08fc0d880230202058402c8b590981014625d8612804300743228e8b00820df40f281fd004600944c28bf505de00a40458bdd01e2008457d8123046604bc09080510926019c1bb83750232090c3fa811510fe09b45354115871a0dfc4b840678cb21934327859109c210a428a405187d20df40f2805100ce104420b8e0280cf0fa403380471c0d019e033836480a3045426a8161014e014208ac65906fa079428a827509c2011c249864f06ee0452091c01d03fa00941778bf50116008457d802903910086014802081e30104045801d130a07f40128bf505de18bc01485fd026e14242e380f10d86189c57d411d953e12fc535408b803a191474583e900820df40f28bf5005204745ee808a823b07f4011864517ea17f408e806500d62264236816108a2115402c8482823b18bc2c78008811715c443f880114d6286c0ae8aaa808300740fe8025130a2fd417780290082022c74d85eb0c1a04dc57d81c880430474010855c8117048c00e806b17ea00a4045846a824700740fe802505de01040918afb00522fd40e4c23f03630b24028412386fa07f47458bf5005212f408e812307fe014404e846a82471574114838f0d26141a08ec5a700a1022e0558050808300745fa8029023a0142010c21d00a100760108bc30be224d401081fb01162f0c1788ca9040e06c420386390246097c04e80a70156010400e41b1804207ec6548bc30116081c0f881fb035a18e4150812281b31654584408b804207ec0d88021195203840fd882b00520e541f4861b011609d402380d9033b0754334807b1c7903665e182f10bce17b42f981fb040e17f4180854901b207246e340d99aaa07340ce80d8839b02740558a968393098416089f704be35e46f5803303a207bc35486251e0219cc75986af1baa08b469f419d863a0902091c9f904f5029625e81f909d62464716408b92ae084c1428af0808f07240e68afc804302940e78bdd008e00a4052812303820fa430d802904ea22a4103808b014a048c1ca81c91c4a35e40108025077a09746f5819d03ca1d7c4618ad900ee20da0efc75f1661067613a806d11520e54180830f1b8e0b7c298803304ce07440ce870d10b607bc30486a90bae11e42a341cf814a048c0148395040e022c0e7835704060c5c18785e70be20bc413a825d1152077c03d86691afe37bc6e482671d7222fa0efc72703ae0f1414883be839f02945ee8029039e07064ab82750381073e052802904ee077c2a282750cd222a475c81ce850b22a4258821283bf09dc103808b014a048c014854304ea22a41ca861b07d207246bc81df03ca09e6600853a83bf32b42fe8317061e371c07085f305be179c0ef819d1bd6125413385d1018614d213bc0a5024600a425d861b04ea07245988ce70ae6282c0618a5f093e270a091c4b70245084e3f7837b06fe253a033c53b00ce14ec63481c8824704140914207840230ca0f8c13705e2076a052c6930149076e120829b0479073e13a866914b234544e041c193fe26ec5ad82e9038107361ee83e115a907261ef83e1156d071e63f8b5a838327fc61c88ba833b067444b40478406011a0d8c2cf0b1635520cecb07187227aa0cac62d110504ce45486691c01048e5cb831080cf0f7c03341198eae20744ae41158eae20744b386f112d50406053809b05b903c640881dd047d036e48c84930c9d03661098278818722ec2b988c48143145406585c708aa11b2040c2ab033202b2032c0810e5e141403240298142) (ReplayFast.packedGroup 6 0x162432c8c270142000433e8b8d075a08c40c840a187f6309c281811b0b1219640a785f90342029c04985c90a02028208dc589101a140c00e83fb029e22246998c270342067c049811b159a29940a3411b840a007411a819b0235064605385c880b7016c46c414f8b1207842c485f90cb2144c0c880c9029e17220f8c525094106462fc858901a61964232850b011d021e043819083df009400c820c83d70d742be80ea812b025415489b2832b0dc47794031887200c20c9c2bf064a1b0203cc269051616d403c41738ca63242093cbeb17d2190a07ec345032903ce0ab802681ab10943dd40979e5a07941d186ad055a090c2cc408f9276190a042c34501f9017660d858280b71f8c074899680af09d44e1404d95ae387456d401b82e6211a003c05b00ae283c0268a7f00ba1db40f281f100ba015c50782d9009a29fc00d808f0eda0814042805310ea0e241a288071cb22a1c0038c9c811f006c02e804d068629fa00dc057141e01740268a7f000203cc00d405d80ba023c00dc87500362a04541836d13aa298c3e5815914f5023e04b805d00362a04542859700ae283c0268a7f01aa1ba4317808f00f627541a48bcf070a25c206ac057141e025c32b804d14fe01741d3801b15022a146118e1c812f2a1404b8a8680bb0174536801b15022a1406a8d09150d035602b816f141d01763fa8a8501d2015c507801b1502319c4b88d091d762a1a02bc01b1502015c02e409780363424540405d80ba2a0c00d83d51501017602e89d5003615ec121864d06ee0dfc5f1897080bb006c2bd837b0c9a006c54080578b362a0a026c09713aa318c00d8a810af6025c4ea805d00ae2a14026887480af0dec02b404d80362a0402e804d150e201c0b288e312e1017600d857b1502283c02e801b0af62a0432b80d5150a165c2b281ed06ba21d467f873c81e70d7457b40d580360d7440380ea812f035443a81ed012e07c2075c0f30a8204f431440d581d6283c5418275150e34e41bb801b1502166c06a40eb9506006c540859b0af603ac689897081d7006c1898a80812f006c5408275150e201c2b28a8480bb03ac543401b83de006c2be8a0e803707bc02e8a7f03d6164400d89d506f6025c4b88d2f0956056c5368a630c9a1734638401b803625c404bc8e303d5016e00e88f4803707bc306819303d6025c1bb821f0fd20d34697805b0c76257c2228a7d02561184748801b047a157c09387f4812f025c0f7c05d03262a1453f8df3150d064e0f781eb0b2215f45078d1517e1017600e88f503e6184429185f903d6065c10f805d0326253419c83d10e4e0bd40f28f2d13a907ce4b881f30a46134c13a8a870c1a1d720f9c01d0d3507c6340897083d707ac0f7c275150d07ae541857d141e078c542859503d607940f7880312e107be3068d2f069a087c11e855b025616aa0f5c57d141e183400e88f50d0225c43f48d2f069a087c31d86551b8a156c5a7833d003629f409383771201078e30687b682bb0d840ae41df841207dc013403b809600ea0e7c275123107361ad8bd68393079429c41c7872a024a0dfc0ff037e1b920e0c4b9093a179420441b186de0bfa0d6c36f181d041612a8104820710ac1f28102833b17bc4fd8bfe8337136c25b822117fe0f9421540fd832e0b6402984570b6224e410d80fd0f11065e3088d33043e0ce20cac5230f9a087c4a68461032a0b1c2d74195843e148c30885f90f9a064c47e894d08c222bc12b83c50952111455a418d8ada2c8a0c0c60f084e18e46688ed10c62148c2fb821f1cea23f41e2825682e7225c07487be82c31d8c21a41278c2217c4128812707d5057625c854282b712e469740a7814e02a42d8414d99960eda086c2cd06b604320a4ce290aa23762011c02302c104ce23983f4825f0fa4703412185b222ca082c52b020904761b0806a8137026c13e40fb81f60e4208dca65028904360de83ba820b0bdc0f141018bf2134c2f4864281fb0d1c51140ef833602b205bc14d016e0522069c6590329010e021824e813b162c04e82c505460c0a02cc8a500ee2b12014c0cb08d500762fe801d005218bc17780fd0682184410f89411d3a0a4c06981f30422182c14483d100b1036e2b9842280530074014835501fa0bb4308821f128203bc42f801b02360e6412882ab0ab500ee022827e803b00ec1aa86e10039016e30789fc80770d5400e803b130a0384177811d0052016c06d880702021a8c59640db80b611a206ac57b0c99016e01d8355130a036c00e815b00b6119c23280ad021a086c090405b823a0d5401d837d00b60074138820307d204940ce405b86aa3a2c01dc355003a00ec307835701b60bb42fe812f02ba07cc100805b0c761fa202dc31b01aa0f4a01dc11d06aa007455c803b118205740f2812503be016a01dc0db06aa00741768105070e00ea06dc355003a036c08ac80704e211a206dc355003a2ae408e815d040604cc08a80db150e15a441a8ad717ee22fa0aec35505260072099c115150e0f7c562412f9d3a0072092c04702e5016e56a8833117609b402d8b5a807711f426b803b16fd048e1bc886282430ccc0908788823b03f408cc0071d61035629680d4822b2d6c56a8b570f962cf2080ca5d106e1e9c5a840fd86aa0072078c37514aa0e6a058c45307f1029610c823a811b1794465403b8076)))) (q (q (ReplayFast.packedGroup 6 0x12ac27f870f03462c3c07d80f2817f0014571801d1246064406d8b210b1a079c25340b5829a28ec00e8923069e02ec4cf40058322036c590815b07ce02d4002881b09be163405f83af02021884448400581b62c840a68a3b03220ebc4988471163206a400284fd095603d426b80ee82b7036c5908431032102d606d8b21032212e405a893081b7063c06d81191659036e0c7815b15c6201c59582711632001c25680da82b7056c0c740bb9a2a3a14227837f05c20e8c1d286811d0202ec0c38178831f053451d899f06fe007449183a3074a02ec0c7419183f6064c595889f03222c845f381958ae6001a0c9c1911642052400e8923113e07b44038681133d06460c88b05029106460a4814d14762c6444f81931036007449181911656007c60b899f06f634bc4f884ab02b203d427c4191803a248c1b088071d3606444cf41939632053451d801d12461ecc5958807023a267c6148ae2829b05245e98657095600744918ebb06be05bc25d800715c62c6427f84f9034603d40a6881b03261d920a6c15302b205320c9c3dd157d052613a8b2c80cf019c0a441918b12178c50e40bf87ca07c2021c043017e31042534105833a07dc0824087844a170c043401f803e06c20c7c01f0321062e00f81928313007c14b417d803e281a0bcc01f1d7d059e00f818a82c7007c2bf4161803e18ca0a8c01f0bb5040e00f866a81df067408184a2816b178c204409396762b4c525407180e2099c1348c6480e330ac1328c2e80df1154077406d9072165441b4041921e1f4403b8846803f09d405a80410126007c038873b0e11007e036806f128601c400e801f02a2080c48f41518f160d84038804102c21e7c0a8811d0bd63a6c4428adf0956178c3b286a50f3105463cf88070e6101c6582878a8083007c03886f700821be404986f30f16201c0a84071803e007437a80410df2024c37981630d020ad4382807100de07940f68701136a2fe43814163803e024c0c486f282a32df4382409382a21df43c58655012601c40378783146e1a240b1878100062c443ca84b50daa1dd20b1c07100de217434487930f021b5430688a70ee50546049801f00e205444fa86fc82a31cec049804100e227d43a440938f16007c0b180b501260544323879d09aa171468d4093816a1e2c00f816302ce1c0c3d48a0909aa024a0b3c1610f16059c00f816300e201b403781791412162c26a84d70dfe2b7c49e86e70d12247c3cc89450f0105e60b1807100de1e7c26a86e716061e920b3c6530caa1e7a0b0c01f02a31cec37d40b580821d1a049c73b0f39007e00f88610ed5007e0208b05003e015439b818f00de0daa00fc17901260584036807100de35ac00f81511af61aac05a415180e20584036809302ce361c0a8820882cf024c036807102c2007c1e4816682f3007c049816100da01c4055866502cf063c6bd4161803e024c0b3816100da01bc1e4818f1ad10586049806d00de2ebc00f82070bee05e41ca81990c1e05820bcc06d012601bc6b781511ada19246b44167803e081c0b34151840e13aa00fc20709d6007c038806d012636140378d6b04aa06546bd817902a1007e74a820707f6007c0be417980e201b432484571b0d0546049806d00e201bc6b583711af60544317820709de082c6c28a0905aa05e46b88d6707421d24271874a841701b4038806f1ad61d3c2778d87041319246c242078c5a1364504817c831f1d1c1bd87368127024c329817d90c201c4037866c812705f42fb80930b8a190a0b3cd0d086e059a049c2c30c5a18bc368819504be024c0558432831301b4037826a808301043c5877917a612e403886d50edd01060c4801d0cae17dc0c785c500821bea0c7c6570b8a24bc38c8d3b0edd062600e8729041206240ac87068313062400e8728831301b40c78711127a1ddc0b882070311063e69d877700e201bc0c787ad146e1eaa104c69f0e81081e1ec80711b161daa102c5890e59080e39d86f4838f18bc0e342019012289c0d48ace8047008c10541fd8cb61b3a0fdc01d124507ce2b4800683c30f6407086c483af3cb44f741b787463cb415681e50f0a09ea0d8c37f055e0e9415c819081bb03740d841ad8a4624c20d5c275128d06660cc81ac834314bc13c419f8c460f643d7830a83230b8468a8e850d023a0422781871d7d05961d78165054a0af206bc1b701ad06061a68180829f16544924147819a100c2928ebc824726d42f187b68237183432984270b1234cc59a83c50355041e42d812310e1016602c882081a72e64050ccd3081e331a04ac24519f101965128732807b211c44b801b0c45000e2fc858901a6000a004c7e90129000e00184bb0002058c2c485f90011000e00180a10cb200640a7851509b6137401e81071102075c0324107840a000a053c98f09a5000e2c4800309521964050814f0a2a136c26e803d003a2994032cd050289000e0508659029e145426e84db0b12000c01e85e30a4a149c291853d1d0e101403280a7003a0d2c13a897f14f21f6440040a7820e009a01ec0a1029e16242fc8659007a134c44085e90be2178c01f86cd011f136c693403d846a2f740a78001011e00f46828146807b00f432c801d046a2f74050814f011e145426d80010ef5023e32c8589046608d42328229029e17e4284812b00123c5404740a18a06) (q (ReplayFast.packedGroup 6 0x2ba2038c0370bf217ec1f48007192a106c65140378c7e18dc2fb85fb00e22e4c2478b6b03f200dc28a407384ea2c7a038c0710bf617dc2fc83e91712049400384ab07e6002c20f40718bf217ec00383e901222e6201bc131170100be2fc85f70bfa00bc5294025882e106c5c9400f804a003c0288007047601a404885f90bee114c00380510c7a11b4060828103ba09d401b80c280d317e42fd83e8806f01440388bb1174e098c5d6402d84ea1b22012c037004a01a45cc807b001e01446468c43184a0904675812d0516113c0818c06804b00b45cc800f00a20c9c22b800700a217e42fd823b00e615543768025019901a62fb85fb19ca018628184bc805b2e640348037001e0144120813f00a2323465b802d095618fc31b85f70bf618f42fe83b9184a06141d0813900c2049c0b4861f146501ee2fb85fb0a1e12f2034c00f188500de01b8ce1000e17e42fd80691716102c1f48b8880d3001c2fc85fb0832104c1f48cbc80970364583403797323384018c453000e1a9c069402f83da23ba007c00f009621bc03482270bee17642ee855f04ea2cb403d802b94ae29ba007c007013201a4003802b001e2e6406980a708a617742ec8227005e156c1d8402f805e04b46038051191a317414380b9009e0d2c09f835b065e31e46128cb70ce2060c341816119ca111c1758cda801f00ac034800700a217e42fb841b03aa105c04382270a922e4c5bc812d16de0d2c361813f06b62dac5b980cf042a060c5c282ab001e11bc1cd400f806e17e42fe84f50f9e0bac1de81ef171e003c0188b7b04e62d9a015c0691712331c043835b0055021e2fc85dd0bb217dc0ea82270ab500ae00380d31982089c0968bfd00a2320c6288287000e034c660804f01720d2c361813f065e2f7c60c8cab00561a0c3388cc305d6154c65f4069810e2e0464a804b0162328c4378c9700d215242a58ca708ae0aa42d64069992a012c4378c97082a014463e85f90bf60fbc1e38c9b07861b5c33c80688163014411f40879702328c20d800680d709d4584405f80be001a028c051053e01ac14185c3113101ae06d806b00a217e42ee85d90bee157c2e181d480d7021c0684051810e02c407688b901da014400385f90bee01ac0ea8a57059e2cb42ba88b680d7031c035808700162e62035c0ed010e17dc59688b900d503b62ee85d90ab6036e04380b18bf217dc2fd822d1732002c1f481251711021e04380b100a217dc16780a184ea2292043c0070bf217ec039c3e900bf017c04880a080a3001c2fc85dd0bb217ec2fe826100a207bc11983ef044a1f74202809880a309840288073010e14fc00c80db0d1a2d9a06dc0870a7e0064359800701b6106c3468bbe81b71a345dc40d3883a2682053ccc108363382043c073000e021c468809981a6024604c80911715026620684151711021e5df8bbb082a2d9a039c22d046e01cc2ec85dd0abe17e42fb8099194501ce11685dd0bb2114c45c82b30ab50146043826100e6036c00385f90bba17642fb85fb01da029c65e841b171608b42af805081db0a64225853e81b717e42fb85fb07d202246634073800e01cc20a840f014e331a039c07301a32e64063c237194501ce0038411081a0fcc039863f0bf217742ec85f70bf617f40538b89186e330411684bd026e143c2af8c5117be05fc60c854f02d63c7a053c2990bf6212c12c40878bf217ec1f48086813307540058b2d0b86295a043c0870bf217dc2fd81250016310c1338c76811309d40924087986e099c636406b96f22e2c2a88b9c80cf0dec0db40138c0e14640098d1518ce0dfc49983a5055e03442d185a102cd018e5828054803f0e5c00f4043835213f201dc457018d00a62d181668013002400186d30152046c32980030b1211ac01489948043019c5ca40098ca600240918231084e178c75e85e50076008440382db05b2007400180db0f8a13cc5fd81cb14ca050a01dc653046608dc36589b48043194c08d88b9004200241b085a90bc626d41198e0b100e162408d880d06c2076c0048003023603d445c80868043162440680090592201c08d82230ca601ac031809900120b642c4865300d6018c16d80030042214c0e54021801208cc2c4880d0592201c08d822305b203bc30a80030a5e16cc0218089072a008401d4089801203bc2c4865300d6018c16c80030bf208141c7406b971a08c473540638972002416c880700c60e5416480ed003a194c1b085a90bc626d475e8233028603bc3a88a6480c70d84031403b87e600ea031c58900060074406800905b2201c1f98653084e178c0538ebd136a08cc035806319f61794164811b04460b6c07786150a5e16cc044810101f6050c08784f3007700ec2ab810b00ce03d4079403b984600ea080c0090ca6109c2f180ef0006007416c88071d7a26d4119806b00c600843a88a65028603ee349811e81e7350c20a8e2e80c7194c21385e31cfe3af2004c6530006162400480c5119d002600485890ca6172422b86b31a66051a004c5890ca6284c1b08653047e0024120403b9afa350c0318e2e804f14941d7858d03be009c01d84a681df02fc0b240db8f8a116205fc935068614941d780830e3902d60a4800581b62c840c881ff0322036c590858d000a2b8c1d780bf103602d4253893107b217a42f185250dd2109c2048b190c76) (ReplayFast.packedGroup 6 0x4e613a89d0826f09d452f413584ea2ada099c275131504c613a888a825b09d4487412b84ea2b12094c275144d049e13a8ada824b09d4567412384ea1d9a08dc2751011046613a882c822f09d441c410f84ea1efa086c27511dd042e13a88de820b09d446c410384ea246a080c275132d03ee13a889681ef09d446240f584ea22d2079c27510e103be13a89e281db09d443140eb84ea256a073c27513d5038e13a873e81c309d442d40db84ea1fc206cc2750fcd034e13a884681a309d43e840cf84ea2082066c2750fc5028e13a8812809709d400e82d9019a0b3406780a3164e07b4025800707c20682067c275118a165446140a384ea0b6402580a30cd2148c00e819f0199028e13a82d90cd216443e6801d019a0b3416b80e101d201b40de80a3046609ba051ced10e4e190405140cd829e06aa063c1570009030e23e8004805f18bc17a802e8183038405ccb7f000902c604981fc814f1304002409987ba001a049c6310219021e32e81c50399018e17a862f020a20f2023ca3d008e28e450f8031010e339a023c089143e00744728a3d008e1fac04981d9030221ac4b182e118f6018c4e440938112002451f8a3d0b2a02d43e580050a3a181c32584e10386056421089c9026613ca023c089001228fc00e88e5008e024405a4047811206044b18c29008d02460c68006811309d45204087800e15d42b98569148228fc0f180b48017002c1904081801622b2038c00b022d01a6005832280cb002c396406180161f5a02fc00b052900be00585f4801f16240018b7508ae0cec377400d91ba098c1b34005801e00bc32b800d00be001c0de835f07760ab42be80eb000a2c4c2b685bc80bf00bc75d800e808f0574514400f946a007448e80470026003a023c02f1332201c589800f032a26640078047005e09c4003805f19ce14d42e88aeb0d622c2a02fc3df07c22aba023c02f069e0704006400f808e007c0074047808e2662028c56d000d013e1bd8096808f00bc1388047001f003c01740478b6611a201bc1ed07e100c61ef8006801b0034017c27516290036582800c80570f84003400d803a00bc00687c9123e06a40238030801b00bc015800d0012013c4038037134d013e015800d100e00bc02780130fb5013e006802f0056013c0748051134a004e00980ba80a33a4408e8d48809f00bc63387a71349011e006880700550036006804704ea292a023c04704ea2cea023c275104a2464021403199722332015c00d146a00ac0188815035224544f64031803a247c006802b13de2834521402b806200ac59c800d1486007400f891e806f03dc7424031806200ac0068d83146900ae018802b001a00744668965134a26b40d489ab0f663a441d4885106ee0ab401b82430b2626a40ec87c7134d00de1ba82df00ca0c12018c02b0fb600743e4800d0fda007c411402b902a00ac017c00d146900ae08c82f5005e2cec307802b162600bc1bb8b370f1a16541d287bb0746069c0d282b10ca2111c0c4402f805e0464589800d05ea06a4748837707060e041ba824300621e5c5a385950b0605b404985cb0a3e148407380e3057205ec0be40318c1e0bd4015402f801a0074473891f023224ac30782f51d220ddc015cd05069a0cda012c43d000d003613a8b15003a2474015800d004a2c32015c00706be32c40c680b4804b05bc56e800707c2353440a400f961a00360048b128017003400785f90bee17ec0058025005e00fc345822b045e09d40158b2c805f002c006800f0bf217742ec85f7005e00c40ea402f8016003c003802f001a17742ec8cc70816334c45c8031845e156a017c00d00a218dc31e85c9005e003c095800d001e17e42ee85d90bee00c2017c00d001e17e42ee85d90bee00bc012803199c207542ad822f193d00960068024805f00bc006800f00a218dc31e85c9018a140c734402f80160034028800f028204ec0178ce31912300c66f8c21019e0a2c2278166805f003c0a08036801b002c007863f0c6e18f40038141026a00345f28127082e011a006c00b001e00c431e8051005e0d6c1a5822f04f609840948141009e123c6108c89180631640068393196500c611a800e805f003c00581350282001c01885f90bee17ec01788bb112e0f84023848f00d23302023c06917bd00be027800f001604d41ad834b006201440238bcb17aa2f1c017826307422f441c98bda808f013c007800b06b60d2c0a0803100be00bc24780511912011c131839318e5017e2478c3e809f013c00540318016003c09d8030809f04ec007404780a232cc64483a1184100c64438030806f04d45f24031806225544e740318016003c31f863702821452005c5f90bee17ec0038ca307d232540058046804b01444c1400f801e00dc012400f801e00c4012c00f0956001c0348b89004a2e62007c00f00be2e4a007c00f006e013c22f8503121100de00385f90bf60fa401b877080bf17ec01bc00f0bee0182007c5f90bf600dc003800f00be0fa43b8404f8bf217ec1f4804f000d017e0078007006e1acc027c0d3014d003e2fd85f907d201c40438037001e013c2fd85f90bee0222027c5f70bf612f402f804f088e0bac65f404f827e3064232846700a2320c02785b3012233240c580811955024602886370c7a302a043c03719ca001c2fc85fb08360fa4661407b84ea))) (q (q (ReplayFast.packedGroup 6 0x173c02e824305f22f8a053c0cd003e036a052c13501d2046a051c5d305be173c0c4409399ce074a011c2430045023e3af81d2811b318c0b54083823a049203fc0d901d2039a038c071027e0674041808d00fe0dec023408d803a01c409680ef02523cb4171864106ce23740338263026101fe32785cd00fd020e26e8157033901fe72d81d280e3056402a819103a604ac3c7814680ab005402a815900e2059c037801502d6055403881ed00fe04d435c830a80ff0054224407182d6074c03784e9007501be00a80a080cb030c594404587c60fc201fc01500c900860c3824c802b074c00a837702b218bc01f8071028e03540954015807e0054010847316510086010816b008a0dd416f82f509261e8c0e94045807e05643178071004205ac12181d30a36011200ac06f06ea090c010816b0c5e00fc038815900fe074c72b80150f2101fe0e984750f8e01aa037c159007e021c317807105de0bd409d806f08ea28a4035801f020101be01082ef02760bd40ac816b03a6146c02fce57075604ca024c147008e200c0a140458b06313c00a403f82b2011401f8124808b01140e98147098604aa022c03f024a138c0588c1f026900fe0e9842513ea01ca01dc01d0275008e0e9814902ba0f52010c1590862074c1ec8585025500660a180a118fe04fa00bc02b02d500562ca8126802300840088023008a005c00a8019007e0124359889909b6044425b88e90bca291c01d8558808b011401083e50046017c06580c5044207d4052405f8022011401083e5004611b422984570aba0864110404582d606540b580230022008400e81ab0d1e2d0c128890700ae0114009814b026d0116008869d17fe007401181ab02d6059426d87bc804711a4008c04500be004400a803f0092008c054846508a2115408f806f0932126c0d780a680df051405b835b071d008e01080110d66024c10e8049007e017c01184670cb202b405e84b7037201bc447814480df06e4047402380220f9c0b580450d2611ac369807f003a0f640cd80c300d21084069843b01390046022801d00420f6435980f90046136c233800302d61a3c34e8cfb03a6057c0058161014e01bc10e80108047008435980f9008a1a4c01188670d26017c36987c500d2003c249807502ae193a011c6930da6008435980f9004605ac1f282fd001e008402f8889138e07d40ec825901e1008e00e83d90a5e1a3c34e83ed19f601a40e9802302c101a60cc80a680473034011405f80421c6c034821f0c221acc19c855d0a1a1a3c22b85a71e7a017a034c21f0d66024a022c021008a1c6c10f8140808b01a404180450212137c01086b3012608740468055014605fa049c55d0b862112046c069007e008438b86b30926074c04180450212005400e820f043a024c2f285ef0932156422b81bf03661a4c5234069803a0084046820f043a087c10c8bff00d217842f385ff03a6062c12c871701e2024e0c8816b09be024a051c4650369024e28d80a30216094c05940698042023410f801d0d6606c403483cb0ab101a622b85c10b7e11341478069038e244c064809311a20caa0d8c19107d90236010808d02831acc0c8816b00420f642ae81d30b86146c38a81b10282072411c41b182d6074c1ec87430ebd066e0e981618a3614e42c2809c81a70fc409680d181a62fdc06840b1803a02c208ecbf701e9008608e819b00420684234817d0342271c1ec81b70362058407941b78342271c0b08128836300044e38bf701b60586752805280430474095811d0342066c234800102fa00840a483d900a2033c5fb816080430dfc18c839f023a05240cd8403034211a44e386930b120e6c40682231d4a008208ec11d033611a20d1c0c30332128a0cdcb05029206840288003024e000c02883e707b2066c1d788d101ee06fc5fb8116834305240f9816a833f00c429a4153825a000c018816a800f12b4003400582a600120acc1590009067626c80048333135c002419389aa001203cc00900f500ce0198078832300240004081810e02020c7c359109906363518148805f148c308802e831701c4058418991e22fcc5d5418598ce04b20b3c01d0259042e17182e101d5041e023814300e62d2409f40b381da0b8c0708107063d028e082810b01a6127c086409d825a026e0f6813080c3026c030801d181a02260c1808881370dc42c58d81181a0ddc03081e503a602fc04d81590145026e0b5809b097e0272051c00500c2073c05984c4813b2b7c5148e910145026e0b383a50251018604d858b00c20274288409b859e000c0b5800b0136090c0e989530851060e058839f0306138444681ce8047074c0be816b0162146c00c8023111a13840c1c089008701cc02180ce8047074c00281cf00e604ac04480cf189e3a14748824302860ddc6a280228303162c09d8067027d02c62c580b102760224033813f005b056400281cf005a131a0bec001068505ee5f3816a82f307b418581e107e102560d4809482df07640a4416b84ea2c9a020c2750081016e13a805a80db09d4036416784ea0802083c275020d016613a8058807b09d401e401b84ea006a026c2750099059613a84fa82c309d4427415d84ea19a20adc275146502ce13a80b282af09d4268414f84ea1c920a6c2750f0d051e13a8b32828709d44d1413f84ea27ca09dc275124d) (ReplayFast.packedGroup 6 0x8e050803d028d008609f8a0d027500460958031004205ac0ca8027001e0044093801d013a002c0c04011802201540b580210a6600a4011801d088204fc050813b04ce1ab2011c01d00aa00a40b58021032a009c09d8147012e04fa008c16b004207940d081950022003c011800b028e033c5088106805300b40148055004604aa018c16b0062023a016c00f001600a2011c16b0062005a010c16b005a04aa008c0230002003c010803500ea136c0d0871b002234a2011c02700420dec0b581d30a3600d40cf80ee8043008400080df006a007409d813f0042009c04b8022806b0074000800f00b601540108035025a054c068403582d600d4000800f00b600e405b8031006d00e60b580350002136c0bd81a10e36215201ac001001e016c050402d8062024a014c02706f604fa010c14702d606540104027801e011a012c0af0001008e050800f008e033c0b580011d2201cc00e84b702f204ea010c84d03a5003e000825b001d00660418118802f0164220400f88d21c5c00e8c0d001e05ac00b812b0062023c0f680d0802f3034050401581ee049c03b8116801b030c03440018076005c0e98001001a0054051807b01d20c240f2802280030284000807b019e00940954017827e0004171807b1826033a000c017001a16cc000808708d1005e00080170fca0ab402585bb0019005e00b800d0b6600b401081d3000203f400c4021801a006e0488148802f005c006816b032a14da00bc16b03da0282006c00d06b60002006c01b001a005c01d81e500a1006e0a38001001a303400d816b002e00ec0f28389015a02cc022807a803700040a38c0d002e00ec029801b071202c4056401b8002051c0298591001a00746068017007607940e9802102921474042810b0612006c2bc807e8043051c0cb814700023034029800d03a60b6400e80170076079408580d707660ddc184801b120a01fa00bc0010e2e051a006c001028e1cac00081470eda05ac00e800d0206303407d81ed03f212f46e1400d802e07e40064017828e1cac000400d828e00043b6816b0056303438b801d05b2125c00d808b09220fdc01a81ed03d217342ea847708f206840a781630472048434b820f02260412000c001028e011c00b807b001a00ec0e980210b2a03a4185802706f60e040718c131a9a0b9c172805d0ba600e42c083c102a21afc602893c804f19342e78c128043283406c400d8002005c010800d021e01b43cd400d803a01ec0e9800d1a2a04ec07480a90285005e00e81d3004e05ac00b8595032a16da013c017007e00a40378027025a283407740278b2a009c1bd864d0b9e0da2013c06f01da07fc013403f805201bc00b80f3025204e400e810d1e5a07940e98595007e009e2c68931094e009c1ec8585018d00fe0868f2d02d201240b540298052011a01ec8ed03a500a60e988ed002f00040a3400d8b2a074a000c01d0276011c00b80011e5a0b8c00680a0802f005c038803f027d005e00b807b1a9a033a000c047007a005c005804f00ae27bc01480011a9a0362014c0eb00ea3a1468a8c67126602ec15783a509ca03940144001801627bc03081e51422000400381a107ee05aa02bc05f008d013e005804f008d00f6023801d007a040c02b80fb0016013e02780e680af00f400e8103000605ac00b8036807b007409d8047141a011c001816b002e00f402a806300ae03b2031c00300aa05ac0e9851b0a72004c0f280eb1422020202bc00300ad00f600b801d1a9a0fc406c81ed001600f202bc03702d5005e023801d00ae01c401f801701ce040c02780fb01ce01e404640178076015c038803f002e162c03183e302fa05aa031c06701dd005e02b806300e200fc035801703ad01ae1ec81e5110205ac1f1809a80c7028427a802d07b201840f281ed110205aa030cf2d027d015e030807b00d60f64050801d00c604ec02b80ce80d7005c03d4063803a247c08c80f510d22f640b581e511010186005813f00bf0074027813a802f000c00b403f8c5e00fc02a8639167d015e074809480a33cb403f830a80931e442db85bb049614cc33d8440802b00540674023803a002c01182cd05ea002c17d80490c7203743bf404986e609ea011c023001630340a3402383a6008c0d6816b0a3616540058791048606245f684928047074c0058c0d0292063c0b580510b1a074c2ca85b9055a008c13d400b803a015c0b5801500420124005813b00b6017c08c8adf1aa6049202fc015019e011c09d81a9121a01ea02dc0210092002c00e80888017064c00540498042018402482f506ea090c02b816b03a60054130862f099204a43c8859d0b3e007409d805b062a060a02dc1230236029409a8cf702da05c41858039034a069c03e4049803a015c0b581d3002a04ec02d80490a361d6c02f405b804218bc18a80888093016c009815a8043051c02b816b03a6012417a801d0b2a146c130836302763b3c3c8824303120dd42e78377060a011c0a6865107460e940e884470572008202bc03b00c6015c0e9831302dd015e0e98301017e015c0354063817e074c02482f500c60632024c04903a501ae0358a291006040202bc0150276029c0748c67060e015c05181d2814f029c08b40b7860204cc04e868081670c040528184816316447558690815b0334080813301c22d7c51640a9860e)) (q (ReplayFast.packedGroup 4 0x14003802b001e004c05a81f3025d001e4ce801d12420014008800f00262c5c1bf800b07d22af4003809908821a04157864d0066381a002c00f131a2b8400e80051221004e008801708d1003e007801280230044009c013002a11a2000c115000100260048000802f05cc00040158cfa0002009c5450001004625d80008007000c023400f89720002006c3610001001e00380990ec9001600180131451000e00180048017181c05a4005800a11a2001c0030001001664c80008007201c0f54001803a003c0238001001e002c0104001803a003c0238011001a000c000802301860014098812d024e009400f80ef0f36305c099802f0c920132002c01b0022003400180010046030c0028017002a01dc00c8040803700440068003000a043c01e81168033009400f80ed01c200bc00d4017801a000401180c3033211041ec8d28801b008c002800102560284006801902320f6403b840101710036000801700b2033c1ec80c119f100160118005000200a401380ff0002066405c817f013e0032013c0230002003c00880c3032200a4002802702ea05dc0d180b9027a19dc0dd800d01560aea006c0010ed213c400640298002008c03240278002008c0618011004e0f9426540278046031c12b801080470044011800302ae00440c880030085) (ReplayFast.packedGroup 0 0x3400080030012004423440038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26573 : (runProg 6 (evenMask 217) (s26573,get4 s26573 0) p26573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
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
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h76 h77 h84 h94 h100 h102 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u13 := (R u77 Z599 77)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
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
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s26573 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5000 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z904 84),(R Z5577 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6212,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7740 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z287,(R Z5258 u102 102),Z287,Z287⟩,⟨(R Z1128 u94 94),(R (R (R Z5675 u43 43) u100 100) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2119 121),Z6500,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3376⟩,⟨⟨(R u76 Z480 76),(R Z5361 u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1288,Z5780,Z1288,Z1288⟩,⟨(R u104 Z2482 104),(R Z6746 u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z4099⟩,⟨⟨Z705,(R Z5454 u102 102),Z705,Z705⟩,⟨(R u63 Z1562 63),(R Z5990 u28 28),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7009,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R (R Z4603 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5027 u43 43) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,(R Z5600 u102 102),Z958,Z958⟩,⟨Z1871,Z6334,Z1871,Z1871⟩,⟨Z3116,(R (R Z7768 u28 28) u116 116),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5281 u43 43) u107 107) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R (R Z5698 u100 100) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2183,(R Z6560 u28 28),Z2183,Z2183⟩,Z3469⟩,⟨⟨(R u76 Z574 76),(R (R Z5384 u43 43) u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5802 u43 43) u107 107),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u57 Z2525 57),Z6812,(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R Z4298 u117 117)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5477 u43 43) u107 107) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1614,Z6030,Z1614,Z1614⟩,⟨(R u63 Z2842 63),(R Z7270 u116 116),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4666⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5198,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5623 u43 43) u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6392,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3207 126),(R Z7821 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5307 u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u84 Z1209 84),(R (R (R (R Z5721 u43 43) u102 102) u107 107) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2306,Z6614,Z2306,Z2306⟩,Z3545⟩,⟨⟨(R u76 Z592 76),Z5410,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u84 Z1422 84),Z5829,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2608 u116 116),Z6849,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4415⟩,⟨⟨Z798,Z5501,Z798,Z798⟩,⟨(R u1 Z1666 1),(R Z6096 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u104 Z2912 104),(R Z7472 u116 116),(R u104 Z2912 104),(R u104 Z2912 104)⟩,(R Z4940 u100 100)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5231 u117 117),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1076,(R (R Z5653 u100 100) u102 102),Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z6446,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3318⟩,⟨⟨Z440,(R Z5340 u100 100),Z440,Z440⟩,⟨(R u57 Z1239 57),(R (R Z5755 u43 43) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2401,(R Z6694 u116 116),Z2401,Z2401⟩,Z3800⟩,⟨⟨(R u77 (R Z647 u69 69) 77),Z5433,(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5864 u117 117),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R Z2664 u116 116),(R Z6883 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4531 u102 102)⟩,⟨⟨(R u65 Z856 65),(R Z5530 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1726,Z6142,Z1726,Z1726⟩,⟨(R u121 Z2954 121),(R Z7628 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4962 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5010 u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,(R Z5582 u117 117),Z909,Z909⟩,⟨(R Z1817 u107 107),(R Z6228 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7750 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z5263 u102 102),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u7 Z1137 7),(R Z5680 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,Z6518,Z2136,Z2136⟩,Z3385⟩,⟨⟨Z484,(R Z5367 u102 102),Z484,Z484⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5786,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u104 Z2491 104),(R Z6762 u116 116),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z4227⟩,⟨⟨(R u7 Z722 7),(R Z5459 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1580,Z5998,Z1580,Z1580⟩,⟨(R u126 Z2809 126),(R Z7133 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4614 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5037,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z999 84),(R (R Z5608 u43 43) u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1885,Z6348,Z1885,Z1885⟩,⟨(R Z3121 u116 116),(R Z7780 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),Z5287,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R (R Z5703 u100 100) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2188,(R Z6568 u28 28),Z2188,Z2188⟩,Z3488⟩,⟨⟨(R u76 Z580 76),Z5390,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1373,(R (R (R Z5807 u43 43) u107 107) u117 117),Z1373,Z1373⟩,⟨(R u121 Z2547 121),Z6823,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4307⟩,⟨⟨Z774,Z5483,Z774,Z774⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6048,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7288 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4711 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5210 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1032,Z5629,Z1032,Z1032⟩,⟨(R u7 Z1993 7),Z6404,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z3231 63),Z7841,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5315 u100 100),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u84 Z1215 84),(R (R Z5728 u102 102) u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),Z6626,(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173)⟩,Z3550⟩,⟨⟨(R u76 Z596 76),Z5418,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1427,(R Z5839 u117 117),Z1427,Z1427⟩,⟨Z2613,Z6856,Z2613,Z2613⟩,Z4439⟩,⟨⟨(R u76 Z803 76),(R (R Z5512 u43 43) u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1694 65),Z6112,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2926 u116 116),Z7538,(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4944⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z5237,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1088,(R (R Z5658 u100 100) u102 102),Z1088,Z1088⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z6456 u28 28),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,Z3324⟩,⟨⟨Z459,Z5346,Z459,Z459⟩,⟨(R u57 Z1248 57),(R (R Z5759 u43 43) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2423 u43 43),Z6708,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3868⟩,⟨⟨Z652,(R Z5439 u117 117),Z652,Z652⟩,⟨(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),Z5956,(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157)⟩,⟨Z2669,Z6973,Z2669,Z2669⟩,(R Z4546 u102 102)⟩,⟨⟨Z871,Z5546,Z871,Z871⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6162 u116 116),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u121 Z2958 121),(R Z7651 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5017 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z938 u20 20),(R Z5590 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1826,Z6304,Z1826,Z1826⟩,⟨(R u121 Z3059 121),(R Z7755 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z309 7),Z5271,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R Z5688 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6532,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3413⟩,⟨⟨(R Z514 u12 12),(R (R Z5373 u43 43) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1337 u94 94),(R (R (R Z5792 u43 43) u107 107) u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2499,Z6790,Z2499,Z2499⟩,Z4247⟩,⟨⟨(R u71 Z736 71),Z5466,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1591,Z6008,Z1591,Z1591⟩,⟨Z2825,Z7154,Z2825,Z2825⟩,Z4623⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5043 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1007 84),(R Z5613 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u117 117),Z6360,(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R (R Z1920 u69 69) u102 102) u117 117)⟩,⟨(R u126 Z3195 126),(R Z7796 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z335 7),Z5293,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1191,(R Z5711 u102 102),Z1191,Z1191⟩,⟨Z2256,Z6580,Z2256,Z2256⟩,Z3500⟩,⟨⟨(R u76 Z584 76),(R Z5399 u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1385,(R (R (R Z5812 u43 43) u107 107) u117 117),Z1385,Z1385⟩,⟨Z2564,(R Z6837 u116 116),Z2564,Z2564⟩,Z4343⟩,⟨⟨Z782,Z5488,Z782,Z782⟩,⟨Z1649,Z6058,Z1649,Z1649⟩,⟨(R (R Z2877 u117 117) u127 127),Z7437,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4922⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5214,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R Z5639 u117 117),Z1049,Z1049⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6418,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u1 Z396 1),Z5321,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1222,(R Z5738 u102 102),Z1222,Z1222⟩,⟨(R u77 Z2339 77),Z6644,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3645⟩,⟨⟨(R u77 Z628 77),(R (R Z5422 u43 43) u107 107),(R u77 Z628 77),(R u77 Z628 77)⟩,⟨(R u84 Z1431 84),(R Z5848 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2632,Z6862,Z2632,Z2632⟩,(R (R (R Z4478 u43 43) u100 100) u107 107)⟩,⟨⟨(R u1 Z817 1),Z5519,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),Z6122,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2945 57),(R (R Z7595 u28 28) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4950⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5245,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R Z5666 u100 100),Z1105,Z1105⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z6472,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,Z3351⟩,⟨⟨(R u76 Z469 76),(R (R Z5352 u100 100) u102 102),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1270 121),Z5768,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6724,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3955⟩,⟨⟨(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R Z5445 u43 43) u100 100) u107 107),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R u77 Z1487 77),Z5964,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2677,Z6986,Z2677,Z2677⟩,Z4566⟩,⟨⟨(R u84 Z891 84),(R (R Z5554 u43 43) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1764 u100 100) u102 102),Z6180,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u121 Z2962 121),(R Z7693 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5023 u43 43) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z947 84),(R Z5595 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1833,Z6318,Z1833,Z1833⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z7764 u28 28) u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5277 u43 43) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R Z5693 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2164,(R Z6544 u28 28),Z2164,Z2164⟩,Z3425⟩,⟨⟨(R u76 Z522 76),(R Z5378 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1341,(R (R Z5797 u43 43) u107 107),Z1341,Z1341⟩,⟨(R u57 Z2509 57),Z6800,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4279 u43 43) u107 107)⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R (R Z5473 u43 43) u107 107),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨(R Z1603 u127 127),(R Z6022 u116 116),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u63 Z2833 63),(R Z7170 u116 116),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4651⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5054,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5619 u43 43) u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1931,Z6372,Z1931,Z1931⟩,⟨(R u126 Z3201 126),(R Z7813 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5299 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1202,(R (R (R Z5717 u43 43) u102 102) u107 107),Z1202,Z1202⟩,⟨(R u76 Z2284 76),(R Z6596 u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3517⟩,⟨⟨(R u76 Z588 76),(R Z5404 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1391,Z5820,Z1391,Z1391⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6845 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4405 u117 117)⟩,⟨⟨(R u76 Z791 76),Z5496,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1656 u94 94),Z6070,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7454,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,Z4931⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5218 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5645,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u71 Z2016 71),Z6434,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u65 Z427 65),Z5325,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1226 84),(R (R Z5748 u102 102) u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u126 Z2384 126),Z6664,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3706⟩,⟨⟨(R u77 Z635 77),(R Z5427 u117 117),(R u77 Z635 77),(R u77 Z635 77)⟩,⟨(R u76 Z1436 76),(R Z5857 u117 117),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2660 u116 116),(R Z6872 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4498 u100 100) u117 117)⟩,⟨⟨(R u65 Z845 65),(R Z5525 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R Z6132 u28 28),Z1712,Z1712⟩,⟨(R u121 Z2949 121),(R Z7603 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4956⟩⟩,⟨⟨⟨Z268,(R Z5252 u100 100),Z268,Z268⟩,⟨(R Z1123 u94 94),(R Z5670 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2093 57),(R Z6488 u116 116),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3359⟩,⟨⟨Z476,(R Z5357 u100 100),Z476,Z476⟩,⟨(R u121 Z1277 121),Z5774,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6740,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z4071⟩,⟨⟨(R u77 Z682 77),(R Z5449 u100 100),(R u77 Z682 77),(R u77 Z682 77)⟩,⟨Z1554,Z5978,Z1554,Z1554⟩,⟨(R Z2692 u20 20),Z7001,(R Z2692 u20 20),(R Z2692 u20 20)⟩,(R (R Z4591 u43 43) u107 107)⟩,⟨⟨Z899,(R Z5568 u117 117),Z899,Z899⟩,⟨Z1788,(R Z6196 u28 28),Z1788,Z1788⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7728 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4996 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5003 u43 43) u102 102) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z905 84),Z5578,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1814 u100 100),Z6218,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z3020 57),(R Z7741 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z290,(R (R (R Z5259 u43 43) u102 102) u107 107),Z290,Z290⟩,⟨Z1129,(R (R (R (R Z5676 u43 43) u100 100) u107 107) u117 117),Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z6502,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3378⟩,⟨⟨(R u76 Z481 76),(R Z5363 u102 102),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1296,Z5781,Z1296,Z1296⟩,⟨(R u104 Z2485 104),Z6756,(R u104 Z2485 104),(R u104 Z2485 104)⟩,(R Z4107 u117 117)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5455 u43 43) u102 102) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u63 Z1563 63),(R Z5992 u28 28),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7020 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R (R (R Z4607 u43 43) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5033,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R Z5601 u102 102),Z969,Z969⟩,⟨Z1877,Z6340,Z1877,Z1877⟩,⟨(R Z3118 u116 116),Z7772,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5282 u43 43) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R Z5699 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2185,(R (R Z6562 u28 28) u116 116),Z2185,Z2185⟩,Z3470⟩,⟨⟨(R u76 Z576 76),(R (R Z5385 u43 43) u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R (R Z5803 u43 43) u107 107) u117 117),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u121 Z2535 121),Z6814,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4302⟩,⟨⟨Z758,(R (R Z5479 u43 43) u107 107),Z758,Z758⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6036,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u63 Z2843 63),Z7274,(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z4674⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5202,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,Z5625,Z1023,Z1023⟩,⟨Z1977,(R Z6394 u116 116),Z1977,Z1977⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7827,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5308 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1210,(R (R (R Z5722 u43 43) u102 102) u107 107),Z1210,Z1210⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6618,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3546⟩,⟨⟨(R u76 Z593 76),(R Z5412 u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1423 76),Z5830,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2610 u116 116),Z6853,(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z4422 u100 100)⟩,⟨⟨Z799,Z5506,Z799,Z799⟩,⟨(R u1 Z1672 1),Z6100,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u104 Z2914 104),(R Z7527 u28 28),(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R Z4941 u102 102)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5233,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1077,(R (R (R (R Z5654 u43 43) u100 100) u102 102) u107 107),Z1077,Z1077⟩,⟨(R u71 Z2023 71),Z6448,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3319⟩,⟨⟨Z446,(R Z5341 u102 102),Z446,Z446⟩,⟨(R u57 Z1242 57),(R (R Z5756 u43 43) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u63 Z2404 63),Z6698,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3823⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R (R Z5434 u43 43) u107 107),(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨Z1447,Z5866,Z1447,Z1447⟩,⟨Z2665,Z6886,Z2665,Z2665⟩,(R (R Z4539 u102 102) u117 117)⟩,⟨⟨Z859,(R Z5540 u102 102),Z859,Z859⟩,⟨Z1729,Z6148,Z1729,Z1729⟩,⟨(R u121 Z2955 121),(R Z7648 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5012 u43 43) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z910,Z5584,Z910,Z910⟩,⟨Z1820,Z6232,Z1820,Z1820⟩,⟨(R u57 Z3033 57),(R Z7751 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z5266 u102 102),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u7 Z1139 7),(R Z5681 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2140,Z6524,Z2140,Z2140⟩,Z3386⟩,⟨⟨Z485,(R Z5368 u102 102),Z485,Z485⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5789 u43 43) u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u104 Z2495 104),Z6785,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z4233⟩,⟨⟨(R u7 Z723 7),(R Z5462 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1582,Z6002,Z1582,Z1582⟩,⟨(R u126 Z2813 126),Z7145,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4615 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5038 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1001 84),Z5609,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1888,Z6354,Z1888,Z1888⟩,⟨(R Z3123 u116 116),Z7781,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z5288 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R Z5705 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2242,Z6570,Z2242,Z2242⟩,Z3489⟩,⟨⟨(R u76 Z581 76),Z5395,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1379,(R (R Z5808 u43 43) u107 107),Z1379,Z1379⟩,⟨(R u121 Z2548 121),Z6831,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4319⟩,⟨⟨Z778,(R Z5484 u117 117),Z778,Z778⟩,⟨Z1637,Z6052,Z1637,Z1637⟩,⟨(R (R Z2873 u117 117) u127 127),Z7404,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5211 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1038,Z5630,Z1038,Z1038⟩,⟨(R u7 Z1995 7),Z6408,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7849 u116 116),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5318 u43 43) u107 107),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1217,(R Z5733 u102 102),Z1217,Z1217⟩,⟨Z2326,Z6628,Z2326,Z2326⟩,Z3611⟩,⟨⟨(R u76 Z597 76),(R Z5419 u100 100),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5841,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2619,Z6857,Z2619,Z2619⟩,Z4443⟩,⟨⟨Z808,Z5513,Z808,Z808⟩,⟨(R u65 Z1695 65),Z6114,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2939 57),(R Z7590 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4946⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z5238 u43 43) u107 107),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5661 u100 100) u102 102),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6460,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,Z3325⟩,⟨⟨(R Z461 u12 12),Z5347,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1254 57),(R Z5764 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6710 u116 116),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,(R Z3931 u102 102)⟩,⟨⟨Z663,Z5441,Z663,Z663⟩,⟨(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),Z5958,(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157)⟩,⟨Z2671,Z6976,Z2671,Z2671⟩,(R Z4547 u102 102)⟩,⟨⟨Z873,Z5549,Z873,Z873⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6164 u116 116),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u121 Z2959 121),Z7652,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4982 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5019,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),(R Z5591 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1827,Z6308,Z1827,Z1827⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7756 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z313 7),Z5272,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u7 Z1146 7),(R (R Z5689 u100 100) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6536 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3415⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z5375,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1338,(R (R Z5793 u43 43) u107 107),Z1338,Z1338⟩,⟨(R u104 Z2500 104),(R Z6791 u116 116),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z4262⟩,⟨⟨(R u71 Z739 71),Z5468,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1600,Z6014,Z1600,Z1600⟩,⟨Z2826,Z7155,Z2826,Z2826⟩,Z4627⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5045,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1008 84),Z5615,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u117 117),(R Z6364 u28 28),(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R (R Z1921 u69 69) u102 102) u117 117)⟩,⟨(R u126 Z3197 126),Z7799,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z5294 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1196,(R Z5712 u102 102),Z1196,Z1196⟩,⟨Z2259,Z6586,Z2259,Z2259⟩,Z3501⟩,⟨⟨(R u76 Z585 76),Z5400,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1388,(R (R Z5814 u43 43) u107 107),Z1388,Z1388⟩,⟨Z2576,(R Z6840 u28 28),Z2576,Z2576⟩,Z4371⟩,⟨⟨(R u76 Z785 76),(R Z5490 u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1653 u94 94),Z6060,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2878,(R Z7446 u28 28),Z2878,Z2878⟩,(R Z4925 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5215,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,Z5641,Z1051,Z1051⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6422,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u65 Z415 65),Z5322,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1223,(R (R Z5739 u102 102) u117 117),Z1223,Z1223⟩,⟨Z2342,(R Z6646 u116 116),Z2342,Z2342⟩,Z3647⟩,⟨⟨(R u77 Z629 77),Z5423,(R u77 Z629 77),(R u77 Z629 77)⟩,⟨(R u76 Z1432 76),(R Z5853 u117 117),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2655,Z6865,Z2655,Z2655⟩,(R Z4486 u100 100)⟩,⟨⟨(R u1 Z823 1),(R Z5522 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),Z6124,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2946 57),(R Z7596 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4952⟩⟩,⟨⟨⟨Z247,(R Z5248 u100 100),Z247,Z247⟩,⟨Z1108,(R Z5667 u100 100),Z1108,Z1108⟩,⟨Z2083,Z6478,Z2083,Z2083⟩,Z3352⟩,⟨⟨(R u76 Z470 76),(R Z5353 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1271 121),Z5769,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6725,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z4055⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5446 u100 100),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u77 Z1490 77),Z5970,(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨Z2678,(R Z6997 u28 28),Z2678,Z2678⟩,Z4567⟩,⟨⟨(R u84 Z892 84),(R (R Z5557 u43 43) u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1765,Z6184,Z1765,Z1765⟩,⟨(R u121 Z2963 121),(R (R Z7695 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4992 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5024 u43 43) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z948 84),(R Z5596 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1834,Z6322,Z1834,Z1834⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7765 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5278 u43 43) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R (R Z5694 u100 100) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2173,(R Z6546 u28 28),Z2173,Z2173⟩,Z3427⟩,⟨⟨(R u76 Z525 76),Z5380,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1358,(R (R (R Z5798 u43 43) u107 107) u117 117),Z1358,Z1358⟩,⟨(R u57 Z2512 57),(R Z6804 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4282⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R (R Z5474 u43 43) u107 107),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R Z1604 u127 127),(R Z6024 u116 116),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 Z2836 63),Z7195,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5193,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5620 u43 43) u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6376,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3202 126),(R Z7815 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z342 7),Z5301,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1203 u20 20),(R (R (R Z5718 u43 43) u102 102) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u76 Z2287 76),Z6600,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3519⟩,⟨⟨(R u76 Z589 76),Z5406,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1392,Z5821,Z1392,Z1392⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z6846 u28 28) u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4406 u117 117)⟩,⟨⟨(R u76 Z795 76),Z5497,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1658 u94 94),Z6074,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z7461,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,Z4932⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5220,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5647 u117 117),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u71 Z2018 71),Z6440,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u65 Z428 65),(R Z5328 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1227 84),(R Z5750 u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u126 Z2386 126),(R Z6666 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3754⟩,⟨⟨(R u77 Z641 77),Z5429,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5858 u117 117),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R Z2661 u116 116),Z6878,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4514 u102 102)⟩,⟨⟨(R u65 Z847 65),(R Z5526 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1713,Z6134,Z1713,Z1713⟩,⟨(R u121 Z2950 121),Z7604,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4958⟩⟩,⟨⟨⟨Z269,(R Z5253 u100 100),Z269,Z269⟩,⟨(R Z1124 u94 94),(R (R (R Z5672 u43 43) u100 100) u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2105 u43 43),Z6492,(R Z2105 u43 43),(R Z2105 u43 43)⟩,Z3372⟩,⟨⟨(R u76 Z477 76),(R Z5358 u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1279 121),(R Z5775 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6741,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R (R Z4087 u43 43) u107 107)⟩,⟨⟨(R u77 Z683 77),(R (R Z5450 u100 100) u117 117),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨(R u63 Z1557 63),Z5982,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2731,Z7003,Z2731,Z2731⟩,(R (R Z4594 u43 43) u107 107)⟩,⟨⟨(R u84 Z901 84),Z5570,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1789 u43 43),Z6200,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7734 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4997 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5006 u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z906 84),Z5579,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6224,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z3022 57),(R Z7744 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z294 u69 69),(R Z5261 u102 102),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1132 7),(R (R (R Z5677 u43 43) u100 100) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),Z6508,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3382⟩,⟨⟨(R u76 Z482 76),(R (R (R Z5364 u43 43) u102 102) u107 107),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5783 u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u104 Z2488 104),Z6757,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z4111⟩,⟨⟨(R u7 Z713 7),(R Z5457 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u63 Z1566 63),Z5994,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7024,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R (R Z4610 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5034,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z997 84),(R (R Z5604 u102 102) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1879,(R Z6342 u116 116),Z1879,Z1879⟩,⟨(R Z3119 u116 116),(R Z7774 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5283 u43 43) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R Z5700 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2186,(R (R Z6564 u28 28) u116 116),Z2186,Z2186⟩,Z3471⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5386 u43 43) u107 107) u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1369,(R (R Z5804 u43 43) u107 107),Z1369,Z1369⟩,⟨(R u121 Z2541 121),(R Z6816 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4305⟩,⟨⟨Z761,Z5481,Z761,Z761⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6044,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2857,Z7275,Z2857,Z2857⟩,Z4683⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5204 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1025,Z5627,Z1025,Z1025⟩,⟨(R u7 Z1990 7),(R Z6396 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z3228 63),(R Z7828 u116 116),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5310,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1212,(R (R (R Z5723 u43 43) u102 102) u107 107),Z1212,Z1212⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),Z6620,(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173)⟩,Z3547⟩,⟨⟨(R u76 Z594 76),(R Z5413 u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u84 Z1425 84),(R Z5832 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2611,(R Z6854 u116 116),Z2611,Z2611⟩,(R (R Z4434 u43 43) u107 107)⟩,⟨⟨Z800,(R Z5509 u100 100),Z800,Z800⟩,⟨(R u65 Z1689 65),Z6104,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u104 Z2920 104),(R Z7530 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩,Z4942⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5235 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1079,(R (R Z5656 u100 100) u102 102),Z1079,Z1079⟩,⟨(R u104 Z2064 104),Z6450,(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3320⟩,⟨⟨Z450,(R (R Z5343 u43 43) u107 107),Z450,Z450⟩,⟨(R u57 Z1244 57),(R (R (R Z5757 u43 43) u107 107) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u63 Z2409 63),(R Z6702 u116 116),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3854⟩,⟨⟨(R u77 (R Z650 u69 69) 77),Z5435,(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨Z1458,(R Z5869 u117 117),Z1458,Z1458⟩,⟨Z2667,Z6939,Z2667,Z2667⟩,(R Z4543 u102 102)⟩,⟨⟨Z864,(R (R Z5542 u43 43) u107 107),Z864,Z864⟩,⟨Z1746,Z6154,Z1746,Z1746⟩,⟨(R u121 Z2956 121),(R Z7649 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4967 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5015,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z915,(R Z5588 u100 100),Z915,Z915⟩,⟨Z1821,Z6296,Z1821,Z1821⟩,⟨(R u121 Z3046 121),(R (R Z7752 u28 28) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5268 u43 43) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R Z5682 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,(R Z6526 u116 116),Z2145,Z2145⟩,Z3388⟩,⟨⟨Z486,(R (R Z5369 u102 102) u117 117),Z486,Z486⟩,⟨Z1322,(R (R Z5790 u43 43) u107 107),Z1322,Z1322⟩,⟨(R u104 Z2497 104),Z6786,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z4245⟩,⟨⟨(R u7 Z725 7),(R (R Z5464 u43 43) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1584,Z6004,Z1584,Z1584⟩,⟨(R u126 Z2816 126),Z7148,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4621⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5040,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1002 84),Z5610,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1908,Z6356,Z1908,Z1908⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7791,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5289,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1182,(R (R (R Z5708 u43 43) u102 102) u107 107),Z1182,Z1182⟩,⟨Z2253,Z6572,Z2253,Z2253⟩,Z3491⟩,⟨⟨(R u76 Z582 76),Z5397,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1381,(R (R Z5809 u43 43) u107 107),Z1381,Z1381⟩,⟨(R Z2556 u117 117),Z6832,(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4322 u100 100)⟩,⟨⟨(R Z779 u12 12),Z5485,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1638,Z6054,Z1638,Z1638⟩,⟨(R Z2874 u117 117),Z7416,(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4723⟩⟩,⟨⟨⟨Z88,Z5212,Z88,Z88⟩,⟨Z1044,(R Z5634 u117 117),Z1044,Z1044⟩,⟨(R u7 Z1996 7),(R Z6412 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z387,Z5319,Z387,Z387⟩,⟨(R u84 Z1219 84),(R (R Z5734 u102 102) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u77 Z2330 77),Z6632,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3613⟩,⟨⟨(R u76 Z598 76),(R Z5420 u102 102),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u84 Z1429 84),(R Z5843 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2620,Z6859,Z2620,Z2620⟩,(R Z4453 u117 117)⟩,⟨⟨Z811,Z5515,Z811,Z811⟩,⟨(R u65 Z1698 65),Z6118,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2940 57),(R Z7593 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4947⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5239,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z5663 u43 43) u100 100) u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6462,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,Z3326⟩,⟨⟨(R Z462 u12 12),(R Z5348 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1265 121),Z5765,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6712 u116 116),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3935⟩,⟨⟨(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R Z5443 u100 100) u102 102),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),Z5960,(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157)⟩,⟨Z2672,Z6979,Z2672,Z2672⟩,(R (R Z4554 u43 43) u107 107)⟩,⟨⟨Z882,(R (R Z5551 u43 43) u107 107),Z882,Z882⟩,⟨(R (R Z1761 u100 100) u102 102),Z6168,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u121 Z2960 121),Z7656,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5021 u43 43) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z942 u20 20),(R Z5592 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1828,(R Z6312 u28 28),Z1828,Z1828⟩,⟨Z3071,(R (R Z7757 u28 28) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z314 7),(R Z5273 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R Z5690 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6538 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3422⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z5376,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1339 u94 94),(R (R Z5794 u43 43) u107 107),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2503,Z6798,Z2503,Z2503⟩,(R Z4266 u100 100)⟩,⟨⟨(R u71 Z740 71),(R Z5469 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1601 u127 127),Z6016,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u63 Z2827 63),(R Z7156 u116 116),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4639⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5049,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1010 84),(R (R Z5617 u43 43) u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z6368,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u126 Z3198 126),(R Z7801 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z337 7),Z5296,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1197,(R (R Z5713 u102 102) u117 117),Z1197,Z1197⟩,⟨Z2280,Z6592,Z2280,Z2280⟩,Z3503⟩,⟨⟨(R u76 Z586 76),Z5401,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1389,Z5818,Z1389,Z1389⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6841 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4374 u100 100)⟩,⟨⟨Z788,Z5492,Z788,Z788⟩,⟨(R Z1654 u94 94),(R Z6064 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2885,(R Z7449 u28 28),Z2885,Z2885⟩,(R Z4926 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5216,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,(R Z5643 u117 117),Z1054,Z1054⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6424,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z5323 u117 117),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1224,(R Z5741 u102 102),Z1224,Z1224⟩,⟨(R u126 Z2377 126),Z6650,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3649⟩,⟨⟨(R u77 Z631 77),Z5424,(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5854,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2658,Z6866,Z2658,Z2658⟩,(R Z4490 u100 100)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5523 u43 43) u100 100) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1704 65),Z6126,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2947 57),Z7597,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4954 u100 100)⟩⟩,⟨⟨⟨Z265,(R (R (R Z5249 u43 43) u100 100) u107 107),Z265,Z265⟩,⟨Z1114,(R (R Z5668 u100 100) u117 117),Z1114,Z1114⟩,⟨(R u57 Z2089 57),Z6484,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3353⟩,⟨⟨Z472,(R (R (R Z5354 u43 43) u100 100) u107 107),Z472,Z472⟩,⟨(R u121 Z1274 121),(R Z5770 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2454,(R Z6729 u116 116),Z2454,Z2454⟩,Z4059⟩,⟨⟨(R u77 Z679 77),(R Z5447 u100 100),(R u77 Z679 77),(R u77 Z679 77)⟩,⟨(R Z1495 u94 94),Z5972,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2680,(R (R Z6999 u28 28) u116 116),Z2680,Z2680⟩,Z4579⟩,⟨⟨(R u84 Z894 84),(R Z5562 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1771,Z6188,Z1771,Z1771⟩,⟨(R u121 Z2964 121),Z7714,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R Z4993 u43 43) u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5025 u43 43) u107 107) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z950 84),(R Z5598 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1838,Z6324,Z1838,Z1838⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z7766 u28 28) u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5279 u43 43) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R Z5695 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,(R Z6548 u28 28),Z2177,Z2177⟩,Z3428⟩,⟨⟨Z531,(R (R Z5382 u43 43) u107 107),Z531,Z531⟩,⟨Z1361,(R (R Z5799 u43 43) u107 107),Z1361,Z1361⟩,⟨(R u57 Z2518 57),Z6810,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4286⟩,⟨⟨(R u71 Z748 71),(R (R Z5475 u43 43) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1605 u127 127),Z6026,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u63 Z2839 63),(R Z7253 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5196 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5621 u43 43) u107 107) u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6380,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3204 126),(R Z7817 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z5303 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u20 20),(R (R (R Z5719 u43 43) u102 102) u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6602,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3521⟩,⟨⟨(R u76 Z590 76),(R Z5408 u117 117),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1393,Z5826,Z1393,Z1393⟩,⟨Z2596,(R Z6847 u28 28),Z2596,Z2596⟩,(R Z4407 u117 117)⟩,⟨⟨(R u76 Z796 76),(R Z5499 u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1659,Z6080,Z1659,Z1659⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z7466 u116 116),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5222,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5648 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u71 Z2019 71),(R Z6442 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z5336 u117 117),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1232,(R (R Z5753 u43 43) u107 107),Z1232,Z1232⟩,⟨(R u126 Z2390 126),Z6672,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3756⟩,⟨⟨(R u77 Z644 77),(R Z5431 u100 100),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u84 Z1438 84),Z5860,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2662 u116 116),(R Z6879 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4526 u102 102)⟩,⟨⟨(R u65 Z849 65),(R Z5527 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1723,Z6136,Z1723,Z1723⟩,⟨(R u121 Z2951 121),Z7614,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4960⟩⟩,⟨⟨⟨Z270,(R Z5255 u100 100),Z270,Z270⟩,⟨(R Z1126 u94 94),(R (R (R Z5673 u43 43) u100 100) u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2115 121),(R Z6494 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3373⟩,⟨⟨(R u76 Z478 76),(R (R Z5359 u100 100) u117 117),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1280 121),Z5777,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6744,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z4091⟩,⟨⟨(R u77 Z687 77),(R Z5451 u100 100),(R u77 Z687 77),(R u77 Z687 77)⟩,⟨Z1558,Z5984,Z1558,Z1558⟩,⟨Z2735,Z7006,Z2735,Z2735⟩,(R (R Z4595 u43 43) u107 107)⟩,⟨⟨(R u84 Z902 84),(R Z5573 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1791 u43 43),Z6202,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7737 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4998 u100 100) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5007 u102 102),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z908,(R Z5581 u117 117),Z908,Z908⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6226 u116 116),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7746 u28 28) u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R Z5262 u102 102),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u7 Z1135 7),(R (R (R Z5678 u43 43) u100 100) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2131 u107 107),Z6512,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3384⟩,⟨⟨Z483,(R Z5366 u102 102),Z483,Z483⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5784 u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u104 Z2489 104),Z6760,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z4115⟩,⟨⟨(R u7 Z714 7),(R Z5458 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1574,Z5996,Z1574,Z1574⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7026,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R (R Z4613 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5036,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z998 84),(R Z5606 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1883,(R Z6344 u116 116),Z1883,Z1883⟩,⟨Z3120,Z7778,Z3120,Z3120⟩⟩,⟨⟨(R u71 Z330 71),Z5285,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),(R (R Z5702 u100 100) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2187,(R Z6566 u28 28),Z2187,Z2187⟩,Z3472⟩,⟨⟨(R u76 Z579 76),(R (R Z5388 u43 43) u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1372,(R (R Z5805 u43 43) u107 107),Z1372,Z1372⟩,⟨(R u121 Z2542 121),Z6822,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4306⟩,⟨⟨Z772,Z5482,Z772,Z772⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6046,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2858,(R Z7276 u116 116),Z2858,Z2858⟩,Z4686⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5206,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1027,(R Z5628 u117 117),Z1027,Z1027⟩,⟨(R u7 Z1992 7),Z6400,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z3230 63),(R Z7830 u116 116),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u71 Z368 71),Z5313,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1213 84),(R Z5727 u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R Z6622 u116 116),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173)⟩,Z3548⟩,⟨⟨(R u76 Z595 76),Z5415,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u76 Z1426 76),(R Z5833 u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2612 u116 116),Z6855,(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R (R Z4435 u43 43) u107 107)⟩,⟨⟨(R u76 Z801 76),Z5511,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1692 65),Z6110,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u104 Z2924 104),Z7531,(R u104 Z2924 104),(R u104 Z2924 104)⟩,(R (R Z4943 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z5236 u102 102),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1082,(R (R Z5657 u100 100) u102 102),Z1082,Z1082⟩,⟨(R u104 Z2076 104),Z6452,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3322⟩,⟨⟨Z457,Z5344,Z457,Z457⟩,⟨(R u57 Z1245 57),(R (R Z5758 u43 43) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u63 Z2411 63),(R Z6704 u116 116),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3866⟩,⟨⟨(R u77 (R Z651 u69 69) 77),Z5437,(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5954,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2668,Z6940,Z2668,Z2668⟩,(R Z4545 u102 102)⟩,⟨⟨Z869,Z5544,Z869,Z869⟩,⟨Z1758,Z6158,Z1758,Z1758⟩,⟨(R u121 Z2957 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5016,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R (R (R Z5589 u43 43) u100 100) u107 107),Z917,Z917⟩,⟨Z1822,Z6300,Z1822,Z1822⟩,⟨(R u121 Z3048 121),(R Z7753 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z308 7),Z5270,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),(R Z5687 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,(R Z6528 u116 116),Z2151,Z2151⟩,Z3412⟩,⟨⟨Z491,(R Z5371 u102 102),Z491,Z491⟩,⟨(R Z1336 u94 94),(R (R Z5791 u43 43) u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u104 Z2498 104),Z6787,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z4246⟩,⟨⟨(R u77 (R u71 Z733 71) 77),Z5465,(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨Z1590,Z6006,Z1590,Z1590⟩,⟨(R (R Z2821 u102 102) u117 117),(R Z7150 u116 116),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,Z4622⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5042,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1004 84),Z5612,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1919 u69 69) u102 102),Z6358,(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7794 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z334,Z5290,Z334,Z334⟩,⟨Z1184,(R Z5709 u102 102),Z1184,Z1184⟩,⟨Z2254,Z6576,Z2254,Z2254⟩,Z3498⟩,⟨⟨(R u76 Z583 76),Z5398,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1384,(R (R (R Z5811 u43 43) u107 107) u117 117),Z1384,Z1384⟩,⟨Z2560,Z6833,Z2560,Z2560⟩,(R (R Z4334 u43 43) u107 107)⟩,⟨⟨(R Z780 u12 12),Z5486,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1640,Z6056,Z1640,Z1640⟩,⟨(R (R Z2875 u117 117) u127 127),Z7427,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4921⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5213 u43 43) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,Z5636,Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z6416,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u1 Z389 1),Z5320,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1221 84),(R Z5736 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u77 Z2334 77),Z6638,(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3642⟩,⟨⟨(R u77 Z626 77),Z5421,(R u77 Z626 77),(R u77 Z626 77)⟩,⟨(R u76 Z1430 76),Z5845,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2623,(R Z6861 u116 116),Z2623,Z2623⟩,(R (R Z4470 u100 100) u102 102)⟩,⟨⟨(R u1 Z814 1),(R Z5517 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z6120,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2941 57),(R Z7594 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4948 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5243 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5665 u100 100),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6468,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,Z3327⟩,⟨⟨(R u76 Z467 76),Z5350,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1268 121),Z5766,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2451 u127 127),Z6723,(R Z2451 u127 127),(R Z2451 u127 127)⟩,(R (R Z3939 u43 43) u107 107)⟩,⟨⟨(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R Z5444 u100 100),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R u77 Z1485 77),Z5962,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2674,Z6981,Z2674,Z2674⟩,(R (R Z4555 u43 43) u107 107)⟩,⟨⟨(R Z885 u20 20),(R (R Z5552 u43 43) u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1762 u100 100),Z6176,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2961 121),Z7659,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5022 u43 43) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z945 84),(R Z5593 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1832,Z6316,Z1832,Z1832⟩,⟨Z3079,(R Z7763 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R u7 Z317 7),Z5275,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R Z5691 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6542 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3424⟩,⟨⟨(R Z519 u43 43),Z5377,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1340 u94 94),(R (R Z5796 u43 43) u107 107),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2507,Z6799,Z2507,Z2507⟩,(R Z4270 u102 102)⟩,⟨⟨(R u77 (R u71 Z742 71) 77),Z5471,(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R Z1602 u127 127),Z6020,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u63 Z2830 63),(R Z7168 u116 116),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4641⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5052 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1013 84),(R (R Z5618 u43 43) u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6370,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u126 Z3200 126),Z7812,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z339 7),Z5298,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1198,(R Z5715 u102 102),Z1198,Z1198⟩,⟨(R u76 Z2281 76),(R Z6594 u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3505⟩,⟨⟨(R u76 Z587 76),Z5403,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1390,(R Z5819 u117 117),Z1390,Z1390⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6844 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R (R Z4387 u43 43) u107 107)⟩,⟨⟨(R u76 Z790 76),Z5494,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1655 u94 94),Z6068,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z7452 u28 28),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,Z4927⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5217,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1070 u69 69),Z5644,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6428,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z5324,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u84 Z1225 84),(R Z5745 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u126 Z2380 126),Z6652,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3651⟩,⟨⟨(R u77 Z632 77),Z5425,(R u77 Z632 77),(R u77 Z632 77)⟩,⟨(R u84 Z1435 84),Z5855,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2659,(R Z6867 u116 116),Z2659,Z2659⟩,(R Z4494 u100 100)⟩,⟨⟨(R u65 Z843 65),(R Z5524 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,Z6128,Z1706,Z1706⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7598,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R Z4955 u102 102)⟩⟩,⟨⟨⟨Z267,(R Z5251 u100 100),Z267,Z267⟩,⟨Z1115,(R Z5669 u100 100),Z1115,Z1115⟩,⟨(R u57 Z2091 57),(R Z6486 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3357⟩,⟨⟨Z473,(R Z5356 u100 100),Z473,Z473⟩,⟨(R u121 Z1276 121),Z5772,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2461,Z6733,Z2461,Z2461⟩,Z4063⟩,⟨⟨(R u77 Z680 77),(R Z5448 u100 100),(R u77 Z680 77),(R u77 Z680 77)⟩,⟨Z1553,Z5976,Z1553,Z1553⟩,⟨Z2683,(R Z7000 u28 28),Z2683,Z2683⟩,Z4583⟩,⟨⟨Z897,Z5564,Z897,Z897⟩,⟨(R Z1787 u43 43),Z6192,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7716 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4995 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5026 u43 43) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z952 84),(R (R (R Z5599 u43 43) u102 102) u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1843 u40 40) u164 164),Z6328,(R (R Z1843 u40 40) u164 164),(R (R Z1843 u40 40) u164 164)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7767 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5280 u43 43) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z5696 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2180,(R Z6554 u28 28),Z2180,Z2180⟩,Z3430⟩,⟨⟨(R Z545 u107 107),(R (R Z5383 u43 43) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z5800 u43 43) u107 107),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u57 Z2524 57),Z6811,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4294⟩,⟨⟨(R u71 Z749 71),(R (R Z5476 u43 43) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1606,Z6028,Z1606,Z1606⟩,⟨(R u63 Z2840 63),(R Z7256 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4663⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5197 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5622 u43 43) u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6386,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3205 126),Z7819,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z363 71),Z5305,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1207 u20 20),(R (R (R Z5720 u43 43) u102 102) u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2295,Z6606,Z2295,Z2295⟩,Z3524⟩,⟨⟨(R u76 Z591 76),Z5409,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1421,(R Z5828 u117 117),Z1421,Z1421⟩,⟨(R Z2607 u116 116),Z6848,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4413⟩,⟨⟨(R u76 Z797 76),Z5500,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u1 Z1663 1),(R Z6094 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u104 Z2907 104),Z7470,(R u104 Z2907 104),(R u104 Z2907 104)⟩,Z4935⟩⟩,⟨⟨⟨Z141,(R Z5223 u100 100),Z141,Z141⟩,⟨(R (R Z1075 u69 69) u117 117),Z5650,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u71 Z2021 71),(R Z6444 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3317⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z5338,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1235,(R (R Z5754 u43 43) u107 107),Z1235,Z1235⟩,⟨(R u126 Z2393 126),Z6690,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3757⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R Z5432 u102 102),(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨(R u76 Z1439 76),(R Z5863 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2663 u116 116),(R Z6881 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4530 u102 102)⟩,⟨⟨(R u65 Z854 65),(R Z5529 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,Z6138,Z1724,Z1724⟩,⟨(R u121 Z2953 121),(R Z7616 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4961⟩⟩,⟨⟨⟨Z285,(R Z5256 u100 100),Z285,Z285⟩,⟨(R Z1127 u94 94),(R (R (R Z5674 u43 43) u100 100) u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2117 121),(R Z6496 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3375⟩,⟨⟨(R u76 Z479 76),(R Z5360 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1282,(R Z5779 u117 117),Z1282,Z1282⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6745,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z4095⟩,⟨⟨(R Z704 u94 94),(R Z5452 u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u63 Z1560 63),Z5988,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2738,Z7008,Z2738,Z2738⟩,(R (R Z4602 u43 43) u107 107)⟩,⟨⟨(R u84 Z903 84),Z5575,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1803,Z6208,Z1803,Z1803⟩,⟨Z3018,(R Z7738 u28 28),Z3018,Z3018⟩,(R Z4999 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26573 ok26573)
