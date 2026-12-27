import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s28925 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1143997876692123672) (lf 155653) (lf 155653)) (node (lf 10625612834976674545680) (lf 8486529211176512684116) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 12027736542807803314182) (lf 6493929528659879837704) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7584202800)) (node (node (lf 1155085) (lf 9371972895929856196636) (lf 1155085) (lf 1155085)) (node (lf 101166211170440) (lf 138001058430984) (lf 101166211170440) (lf 101166211170440)) (node (lf 16040714439) (lf 828750301761896460) (lf 16040714439) (lf 16040714439)) (lf 17249067201)) (node (node (lf 10403111059) (lf 1026937269984591924) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 134700241584150) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9224371956933029675162) (lf 8781442903887011250214) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211569)) (node (node (lf 828750302635278472) (lf 9150611986836148224064) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2089153) (lf 1130534359763107882) (lf 2089153) (lf 2089153)) (lf 61029942616135) (lf 1080976069815566412))) (node (node (node (lf 1597575) (lf 1035911484293300248) (lf 1597575) (lf 1597575)) (node (lf 2885984291) (lf 9150612001129799385178) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 8781343808202534502408) (lf 1663051) (lf 1663051)) (lf 2056419)) (node (node (lf 918828892453707908) (lf 9150422824656682041388) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 102266259734699) (lf 1130491476795719692) (lf 102266259734699) (lf 102266259734699)) (node (lf 1794259) (lf 720657311219318804) (lf 1794259) (lf 1794259)) (lf 3178761)) (node (node (lf 117108257235091) (lf 1117019159478976564) (lf 117108257235091) (lf 117108257235091)) (node (lf 132504104607889) (lf 1130493677161185312) (lf 132504104607889) (lf 132504104607889)) (node (lf 69825364451359) (lf 891820484265033796) (lf 69825364451359) (lf 69825364451359)) (lf 3178841)) (node (node (lf 981871590655615122) (lf 1080976068271767624) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953460897) (lf 134703731900490) (lf 12953460897) (lf 12953460897)) (lf 1071983720075411622) (lf 131948912394247))) (node (node (node (lf 9463472261) (lf 1035913683047710748) (lf 9463472261) (lf 9463472261)) (node (lf 11611185315) (lf 1080989262411546724) (lf 11611185315) (lf 11611185315)) (node (lf 42336231399437) (lf 101164197281800) (lf 42336231399437) (lf 42336231399437)) (lf 8121139304)) (node (node (lf 1302663) (lf 9371927868729675431980) (lf 1302663) (lf 1302663)) (node (lf 130303739125901) (lf 137998105378828) (lf 130303739125901) (lf 130303739125901)) (node (lf 1098995421161226388) (lf 720658409657204758) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326223)) (node (node (lf 1252017190694215686) (lf 1144016568389795898) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 1515687) (lf 1103475378200330276) (lf 1515687) (lf 1515687)) (lf 2105567) (lf 83571943604235)) (node (node (lf 88521223348365) (lf 1035953265466703944) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235342531) (lf 1130525565549002822) (lf 15235342531) (lf 15235342531)) (lf 58830449360938) (lf 774702702281457688))) (node (node (node (lf 1237127) (lf 8412634117704157593628) (lf 1237127) (lf 1237127)) (node (lf 15503581351) (lf 1103458883646619656) (lf 15503581351) (lf 15503581351)) (node (lf 8707854107422429315212) (lf 6051198665889813790732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2105565)) (node (node (lf 11879456909) (lf 1116998268757737524) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 1130488178931875862) (lf 11879702699) (lf 11879702699)) (node (lf 1549304248486494232) (lf 828755800259641370) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 3244321)) (node (node (lf 48930482233365) (lf 1116994970223198266) (lf 48930482233365) (lf 48930482233365)) (node (lf 1531963) (lf 1130512369261789222) (lf 1531963) (lf 1531963)) (lf 1035953273856082082) (lf 126450682724363)) (node (node (lf 1319071) (lf 8486457149184428113996) (lf 1319071) (lf 1319071)) (node (lf 125907840311491) (lf 828739306377019400) (lf 125907840311491) (lf 125907840311491)) (lf 110621361574202983892762670) (lf 7822257240352062128152)))) (node (node (node (node (lf 286731) (lf 8412670144302153367576) (lf 286731) (lf 286731)) (node (lf 88521223381137) (lf 9371972926716181774420) (lf 88521223381137) (lf 88521223381137)) (node (lf 15503843527) (lf 675614716802023432) (lf 15503843527) (lf 15503843527)) (lf 17248952497)) (node (node (lf 81000834017446539126980612) (lf 9371981903129110954012) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 32438747504683) (lf 1130514566271811592) (lf 32438747504683) (lf 32438747504683)) (node (lf 1974479) (lf 891789699013197836) (lf 1974479) (lf 1974479)) (lf 2105585)) (node (node (lf 29139004465171) (lf 1117009263874179124) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460911) (lf 1130491477735243802) (lf 12953460911) (lf 12953460911)) (node (lf 1810651) (lf 101166210547750) (lf 1810651) (lf 1810651)) (lf 3350935)) (node (node (lf 32437539397651) (lf 9371981922920320254016) (lf 32437539397651) (lf 32437539397651)) (node (lf 1532063) (lf 1130512369932877872) (lf 1532063) (lf 1532063)) (lf 61029808365607) (lf 1035947767908483083))) (node (node (node (lf 873787397950718084) (lf 1080947480969691160) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013838499) (lf 9150621008329054142554) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 720650714149552136) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1859763)) (node (node (lf 647185) (lf 954857684640268332) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 1130496974353940492) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 7453277320681902964756) (lf 14698569875) (lf 14698569875)) (lf 3293449)) (node (node (lf 117108257235077) (lf 139646433312820) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557187603) (lf 1130500274231050272) (lf 3557187603) (lf 3557187603)) (node (lf 17114587355) (lf 999907975236354118) (lf 17114587355) (lf 17114587355)) (lf 3162463)) (node (node (lf 1286173) (lf 1026937269984591944) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 16443179112) (lf 1597507) (lf 1597507)) (lf 66528037642343) (lf 136347495776267))) (node (node (node (lf 10000375941) (lf 1144000075715215388) (lf 10000375941) (lf 10000375941)) (node (lf 15369347237) (lf 9372026978707803340900) (lf 15369347237) (lf 15369347237)) (node (lf 5167939596) (lf 882780300735184904) (lf 5167939596) (lf 5167939596)) (lf 140754200461496)) (node (node (lf 1695903) (lf 9150620983040286703660) (lf 1695903) (lf 1695903)) (node (lf 792728653582860428) (lf 1103472078591655956) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14161600663) (lf 765694405930991638) (lf 14161600663) (lf 14161600663)) (lf 3162391)) (node (node (lf 10671562903) (lf 8855392020763685584954) (lf 10671562903) (lf 10671562903)) (node (lf 12013854871) (lf 138001058660388) (lf 12013854871) (lf 12013854871)) (lf 2105505) (lf 83571943997464)) (node (node (lf 990879889489084556) (lf 1144039658134208584) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1613893) (lf 1130534361642156102) (lf 1613893) (lf 1613893)) (lf 15906676941) (lf 9150359763266782461976))) (node (node (node (lf 9739988966106397196292) (lf 8043735265026314502172) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416508069) (lf 1130485978969063432) (lf 12416508069) (lf 12416508069)) (node (lf 7449731147) (lf 828743704692031500) (lf 7449731147) (lf 7449731147)) (lf 1153058959936815324)) (node (node (lf 1187977) (lf 125351037042740) (lf 1187977) (lf 1187977)) (node (lf 11745452199) (lf 1130494776001740822) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 891797394520850458) (lf 1794139) (lf 1794139)) (lf 3227941)) (node (node (lf 84122774184073) (lf 954868679756546112) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959767066) (lf 137999850209318) (lf 3959767066) (lf 3959767066)) (lf 57181383442468) (lf 1080966174210916410)) (node (node (lf 14966579355) (lf 8855419052257054507084) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311429) (lf 5682263782215928414216) (lf 125907840311429) (lf 125907840311429)) (lf 140203907735759) (lf 9150422813661565763608)))) (node (node (node (node (lf 548899) (lf 9150539907251877609496) (lf 548899) (lf 548899)) (node (lf 10805813393) (lf 9371981933915436531796) (lf 10805813393) (lf 10805813393)) (node (lf 40136939708425) (lf 6051225685288554807304) (lf 40136939708425) (lf 40136939708425)) (lf 974899)) (node (node (lf 95118293049477) (lf 9150666010240467468316) (lf 95118293049477) (lf 95118293049477)) (node (lf 90067113590792198824411146) (lf 134699302060040) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1974417) (lf 675621313871790100) (lf 1974417) (lf 1974417)) (lf 3195139)) (node (node (lf 29139004465157) (lf 1144034160575987764) (lf 29139004465157) (lf 29139004465157)) (node (lf 11879686289) (lf 1130500273828397082) (lf 11879686289) (lf 11879686289)) (node (lf 1810645) (lf 1071957878195994672) (lf 1810645) (lf 1810645)) (lf 3211591)) (node (node (lf 85232590831888008332066826) (lf 9150666030031676768320) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2089119) (lf 1130525564072607792) (lf 2089119) (lf 2089119)) (lf 4353927054535982596166) (lf 1080983764853276683))) (node (node (node (lf 2483101701) (lf 9372062965723380514840) (lf 2483101701) (lf 2483101701)) (node (lf 15235080355) (lf 1144034160576118874) (lf 15235080355) (lf 15235080355)) (node (lf 120410416455883) (lf 828753600028393480) (lf 120410416455883) (lf 120410416455883)) (lf 2007269)) (node (node (lf 385055) (lf 1144008871808401452) (lf 385055) (lf 385055)) (node (lf 26391299309604) (lf 138001058463756) (lf 26391299309604) (lf 26391299309604)) (node (lf 48384216547396) (lf 891794097059708948) (lf 48384216547396) (lf 48384216547396)) (lf 3244301)) (node (node (lf 954848893111279762) (lf 864793387868880954) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1466531) (lf 1130514567882424352) (lf 1466531) (lf 1466531)) (node (lf 1826975) (lf 122052770775128) (lf 1826975) (lf 1826975)) (lf 3342697)) (node (node (lf 18143888187405) (lf 1117009263874179144) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570650179) (lf 1103490773510832196) (lf 5570650179) (lf 5570650179)) (lf 62129454227529) (lf 6862891440528599253016))) (node (node (node (lf 13221666949) (lf 918820090991411228) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 1144040757645885542) (lf 1368103) (lf 1368103)) (node (lf 13758980237) (lf 891787499989942280) (lf 13758980237) (lf 13758980237)) (lf 2089211)) (node (node (lf 1140957193) (lf 1144008871808679980) (lf 1140957193) (lf 1140957193)) (node (lf 1062946280693858444) (lf 134702523645972) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14094483606) (lf 8191246163922941165590) (lf 14094483606) (lf 14094483606)) (lf 3293463)) (node (node (lf 1253401) (lf 9150566947541339553850) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 134701181108260) (lf 12953526425) (lf 12953526425)) (lf 7181475939) (lf 954846689523597323)) (node (node (lf 2214846491) (lf 1144040757645852744) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021443) (lf 16442523736) (lf 55531042021443) (lf 55531042021443)) (lf 1957999) (lf 954846689523826712))) (node (node (node (lf 9740205143287027277830) (lf 9150539909450900865052) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416508041) (lf 1103472077786349576) (lf 12416508041) (lf 12416508041)) (node (lf 1695947) (lf 666609716570521612) (lf 1695947) (lf 1695947)) (lf 8523792494)) (node (node (lf 1204243) (lf 136347495497780) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 1103489670912180246) (lf 16040452263) (lf 16040452263)) (node (lf 51683154083866) (lf 909815092638990368) (lf 51683154083866) (lf 51683154083866)) (lf 3260711)) (node (node (lf 88520954912905) (lf 1116998268757803072) (lf 88520954912905) (lf 88520954912905)) (node (lf 12550758555) (lf 1130500274902138922) (lf 12550758555) (lf 12550758555)) (lf 130307497435301) (lf 112155286896647)) (node (node (lf 1318945) (lf 8855473095452583051340) (lf 1318945) (lf 1318945)) (node (lf 1026932878448541828) (lf 7453151213295266594824) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1144046262788341934) (lf 9150449835259330035736)))) (node (node (node (node (lf 1335429) (lf 1026904285038542872) (lf 1335429) (lf 1335429)) (node (lf 12953329809) (lf 9150666041026793046100) (lf 12953329809) (lf 12953329809)) (node (lf 57730333745221) (lf 7305604282303086018568) (lf 57730333745221) (lf 57730333745221)) (lf 2056437)) (node (node (lf 774704907479523460) (lf 1116987273641361452) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 102815948431523) (lf 1130484879725854732) (lf 102815948431523) (lf 102815948431523)) (node (lf 1745107) (lf 828750302298767380) (lf 1745107) (lf 1745107)) (lf 3260675)) (node (node (lf 83417800140907063963435012) (lf 1117018059967332404) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030833297) (lf 1130514567479771162) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832803997) (lf 108864000032838) (lf 14832803997) (lf 14832803997)) (lf 3342663)) (node (node (lf 120409073885339) (lf 981896874993221704) (lf 120409073885339) (lf 120409073885339)) (node (lf 532512) (lf 134703329247300) (lf 532512) (lf 532512)) (lf 130857387704518) (lf 126450951569419))) (node (node (node (lf 4630618117) (lf 85766739230748) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 1035953265735155812) (lf 1351717) (lf 1351717)) (node (lf 119860593524939) (lf 7305703361494888349704) (lf 119860593524939) (lf 119860593524939)) (lf 8523800679)) (node (node (lf 1187975) (lf 9371900847131911159852) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 1130514566540247052) (lf 97318390292645) (lf 97318390292645)) (node (lf 117112149942421) (lf 6272586621870053474326) (lf 117112149942421) (lf 117112149942421)) (lf 3211535)) (node (node (lf 1237015) (lf 1026922976333332538) (lf 1237015) (lf 1237015)) (node (lf 3557179428) (lf 137999447556128) (lf 3557179428) (lf 3557179428)) (lf 17114587355) (lf 3342703)) (node (node (lf 88521223397525) (lf 119853881704520) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161584323) (lf 134703328591940) (lf 14161584323) (lf 14161584323)) (lf 61030076604459) (lf 8486204919017992585240))) (node (node (node (lf 188423) (lf 1080949679992668188) (lf 188423) (lf 188423)) (node (lf 1324114368627269638) (lf 1117024657037197418) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 13758931085) (lf 1071931485487562760) (lf 13758931085) (lf 13758931085)) (lf 2056429)) (node (node (lf 3288473609) (lf 954865381221548084) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 134700107235348) (lf 7449485359) (lf 7449485359)) (node (lf 48933972287513) (lf 720660609754202138) (lf 48933972287513) (lf 48933972287513)) (lf 3244315)) (node (node (lf 18143619768329) (lf 8855473085556978401338) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526425) (lf 1130500274633703462) (lf 12953526425) (lf 12953526425)) (lf 15369789635) (lf 1035913683047514123)) (node (node (lf 6375596059) (lf 1117024657037197384) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 134706147213416) (lf 55531042086981) (lf 55531042086981)) (lf 69826572574799) (lf 83569997676568))) (node (node (node (lf 106507) (lf 8486529180390187106332) (lf 106507) (lf 106507)) (node (lf 12416589961) (lf 1130496974085505032) (lf 12416589961) (lf 12416589961)) (node (lf 13893198023) (lf 6272586616372495335436) (lf 13893198023) (lf 13893198023)) (lf 1153061709118554334)) (node (node (lf 10134659219) (lf 112157300195380) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 1130514567211335702) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610245066955) (lf 909817290588504100) (lf 122610245066955) (lf 122610245066955)) (lf 3195179)) (node (node (lf 6789122479188201341064) (lf 981890278997311552) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953542815) (lf 1130514568553513002) (lf 12953542815) (lf 12953542815)) (lf 9003074083391570215076) (lf 126450682888203)) (node (node (lf 10625473221738958618640) (lf 9372062994310682837068) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1630279) (lf 5682272789415183171592) (lf 1630279) (lf 1630279)) (lf 1974385) (lf 1035911484024619032))))) (node (node (node (node (node (lf 286725) (lf 7822338305145354944536) (lf 286725) (lf 286725)) (node (lf 88521357631641) (lf 1026937270387376212) (lf 88521357631641) (lf 88521357631641)) (node (lf 12027736546106405347334) (lf 828744803935240200) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 7584153648)) (node (node (lf 42334217805837) (lf 1035913683316555804) (lf 42334217805837) (lf 42334217805837)) (node (lf 101166882275464) (lf 1103489669972656136) (lf 101166882275464) (lf 101166882275464)) (node (lf 16040845519) (lf 828753600296828940) (lf 16040845519) (lf 16040845519)) (lf 17249018097)) (node (node (lf 14161240211) (lf 1035944469373550644) (lf 14161240211) (lf 14161240211)) (node (lf 11216124835161333678096) (lf 137998776467478) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9224371956933029609626) (lf 882806693175001126) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244337)) (node (node (lf 828750302635262088) (lf 1035933474525855808) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 17114341551) (lf 134702523875376) (lf 17114341551) (lf 17114341551)) (lf 61029942616103) (lf 1035944469373550603))) (node (node (node (lf 1335443) (lf 8855473066865280729112) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 9371972930014716657754) (lf 2886000675) (lf 2886000675)) (node (lf 58829174317131) (lf 828750301493461000) (lf 58829174317131) (lf 58829174317131)) (lf 2056403)) (node (node (lf 139275) (lf 864785691287486508) (lf 139275) (lf 139275)) (node (lf 102266125508770) (lf 1103472078054785036) (lf 102266125508770) (lf 102266125508770)) (node (lf 1728707) (lf 7453223277486374420500) (lf 1728707) (lf 1728707)) (lf 3211529)) (node (node (lf 117108525670547) (lf 1144040757645852724) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855301943827497320592) (lf 1103473178908606496) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1576312102422429726) (lf 891820485338775620) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3227993)) (node (node (lf 981886983952629915) (lf 1117004865827602504) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115288670369) (lf 138002266783818) (lf 106115288670369) (lf 106115288670369)) (lf 62129454243941) (lf 131950455947370))) (node (node (node (lf 10000343173) (lf 85769020932124) (lf 10000343173) (lf 10000343173)) (node (lf 15369281699) (lf 1117018059967381604) (lf 15369281699) (lf 15369281699)) (node (lf 5167988804) (lf 101164197412872) (lf 5167988804) (lf 5167988804)) (lf 8121139288)) (node (node (lf 1433735) (lf 9150611975841031946284) (lf 1433735) (lf 1433735)) (node (lf 97318390243469) (lf 1130534357749841932) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002017000365523092) (lf 720658410730946582) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178773)) (node (node (lf 1252017190627065862) (lf 8855355991966666555450) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1515671) (lf 1130496975964553252) (lf 1515671) (lf 1515671)) (lf 1826977) (lf 126452897726475)) (node (node (lf 121506840682637) (lf 125351439925320) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161633475) (lf 134703462809670) (lf 14161633475) (lf 14161633475)) (lf 16175177957) (lf 774702703623634968))) (node (node (node (lf 1368199) (lf 918820093004709916) (lf 1368199) (lf 1368199)) (node (lf 1892519) (lf 1130480481410842632) (lf 1892519) (lf 1892519)) (node (lf 1695823) (lf 6124985642184786214924) (lf 1695823) (lf 1695823)) (lf 2007277)) (node (node (lf 1187981) (lf 112155286896692) (lf 1187981) (lf 1187981)) (node (lf 11879702695) (lf 1130491477466808342) (lf 11879702695) (lf 11879702695)) (node (lf 12691900403601361141784) (lf 101165405241370) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3277089)) (node (node (lf 48929945329673) (lf 1144016568390074426) (lf 48929945329673) (lf 48929945329673)) (node (lf 32439015923739) (lf 1130514568285077542) (lf 32439015923739) (lf 32439015923739)) (lf 1876069) (lf 9060565044)) (node (node (lf 14966595743) (lf 8855392030659290234956) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182403) (lf 7305541231908302716936) (lf 125908377182403) (lf 125908377182403)) (lf 140203907735783) (lf 8412553050711841521688)))) (node (node (node (node (lf 548875) (lf 8486457120597125791768) (lf 548875) (lf 548875)) (node (lf 106113677893785) (lf 1035944469642133588) (lf 106113677893785) (lf 106113677893785)) (node (lf 1035941177349128326) (lf 675614717875765256) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1153054011731837104)) (node (node (lf 95118293082253) (lf 1080949679992946716) (lf 95118293082253) (lf 95118293082253)) (node (lf 58827831877675) (lf 134699301928968) (lf 58827831877675) (lf 58827831877675)) (node (lf 1974477) (lf 909804097522712588) (lf 1974477) (lf 1974477)) (lf 17248952513)) (node (node (lf 29139004497941) (lf 1144030862041055284) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686383) (lf 1130493676758532122) (lf 16174686383) (lf 16174686383)) (node (lf 14832853205) (lf 999900283486847014) (lf 14832853205) (lf 14832853205)) (lf 3178821)) (node (node (lf 50031738724379) (lf 1080969471202246720) (lf 50031738724379) (lf 50031738724379)) (node (lf 2089147) (lf 1130514568956166192) (lf 2089147) (lf 2089147)) (lf 65428391780423) (lf 119853881704455))) (node (node (node (lf 1089541) (lf 1116976278525526040) (lf 1089541) (lf 1089541)) (node (lf 15235063971) (lf 9371981937213971415130) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 7305649318299359805448) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1728691)) (node (node (lf 253963) (lf 981879282807144492) (lf 253963) (lf 253963)) (node (lf 26941055131661) (lf 1103478675124649996) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 101165002588180) (lf 1744981) (lf 1744981)) (lf 3326217)) (node (node (lf 117108525670533) (lf 1117024657037197364) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959840803) (lf 138001058627616) (lf 3959840803) (lf 3959840803)) (node (lf 14967070879) (lf 108858631192646) (lf 14967070879) (lf 14967070879)) (lf 3211615)) (node (node (lf 18143888236565) (lf 1035944469373550664) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 16845832296) (lf 4765294659) (lf 4765294659)) (lf 62129454243913) (lf 139646433312779))) (node (node (node (lf 11074117765) (lf 7822257242551085383708) (lf 11074117765) (lf 11074117765)) (node (lf 15369281669) (lf 9372063007504822370404) (lf 15369281669) (lf 15369281669)) (node (lf 13758980293) (lf 7453376393276635529224) (lf 13758980293) (lf 13758980293)) (lf 140754200461496)) (node (node (lf 1695919) (lf 9371981911925203976236) (lf 1695919) (lf 1695919)) (node (lf 1062946280693907620) (lf 1130496974890811412) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966907031) (lf 792716003695263766) (lf 14966907031) (lf 14966907031)) (lf 3211543)) (node (node (lf 1253527) (lf 9150539925943575281722) (lf 1253527) (lf 1253527)) (node (lf 1368215) (lf 1130514568150859812) (lf 1368215) (lf 1368215)) (lf 140752388325536) (lf 918817895927611416)) (node (node (lf 990878240020267148) (lf 126450951569480) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 46734143692867) (lf 1130525565817438282) (lf 46734143692867) (lf 46734143692867)) (lf 15906676909) (lf 837753097467363352))) (node (node (node (lf 79791760533807327459983364) (lf 8412670146501176623132) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11208532105) (lf 1130488177992351752) (lf 11208532105) (lf 11208532105)) (node (lf 6375989319) (lf 7231790286609372577804) (lf 6375989319) (lf 6375989319)) (lf 2089087)) (node (node (lf 11879587985) (lf 126450682888244) (lf 11879587985) (lf 11879587985)) (node (lf 1433771) (lf 1130496975025029142) (lf 1433771) (lf 1433771)) (node (lf 52232909840411) (lf 828753601639006240) (lf 52232909840411) (lf 52232909840411)) (lf 3162407)) (node (node (lf 101715094462613) (lf 1026926274868215872) (lf 101715094462613) (lf 101715094462613)) (node (lf 32438948806682) (lf 1103512761730449446) (lf 32438948806682) (lf 32438948806682)) (lf 55531914428452) (lf 1116994970222804999)) (node (node (lf 1302679) (lf 9150566957436944203852) (lf 1302679) (lf 1302679)) (node (lf 125908377182341) (lf 5903624711100845686792) (lf 125908377182341) (lf 125908377182341)) (lf 140203907735727) (lf 9371783742546483036184)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371900836136794882072) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 1080980466318524500) (lf 12953329821) (lf 12953329821)) (node (lf 57730333745223) (lf 6272586614173472079880) (lf 57730333745223) (lf 57730333745223)) (lf 811059)) (node (node (lf 112710479093893) (lf 9372062967922403770396) (lf 112710479093893) (lf 112710479093893)) (node (lf 90068884478223274941366282) (lf 137997836943368) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131955221430416) (lf 675621314945531924) (lf 131955221430416) (lf 131955221430416)) (lf 3219847)) (node (node (lf 46731190509573) (lf 1035953265466703924) (lf 46731190509573) (lf 46731190509573)) (node (lf 16174686381) (lf 138001058578458) (lf 16174686381) (lf 16174686381)) (node (lf 1810637) (lf 1071953475720249392) (lf 1810637) (lf 1810637)) (lf 3227975)) (node (node (lf 102815008792731) (lf 9372026958916594040896) (lf 102815008792731) (lf 102815008792731)) (node (lf 1144019870952046750) (lf 134701986414640) (lf 1144019870952046750) (lf 1144019870952046750)) (lf 131407143526599) (lf 1117012562409111563))) (node (node (node (lf 4630585349) (lf 8043555121041219354652) (lf 4630585349) (lf 4630585349)) (node (lf 12013887651) (lf 9150666044325327929434) (lf 12013887651) (lf 12013887651)) (node (lf 120410282221763) (lf 747672310840082440) (lf 120410282221763) (lf 120410282221763)) (lf 2007253)) (node (node (lf 647199) (lf 9150503889449974857772) (lf 647199) (lf 647199)) (node (lf 26391299309580) (lf 1103489670241091596) (lf 26391299309580) (lf 26391299309580)) (node (lf 48384216547348) (lf 909808494495481876) (lf 48384216547348) (lf 48384216547348)) (lf 3260685)) (node (node (lf 954846693886673028) (lf 9150449853951027707962) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1466515) (lf 137999447425056) (lf 1466515) (lf 1466515)) (lf 17114587343) (lf 3244399)) (node (node (lf 17594132414484) (lf 1144030862041055304) (lf 17594132414484) (lf 17594132414484)) (node (lf 6644392003) (lf 1103492972534120516) (lf 6644392003) (lf 6644392003)) (lf 66527500738633) (lf 702645109585575960))) (node (node (node (lf 13221798021) (lf 954848888547246108) (lf 13221798021) (lf 13221798021)) (node (lf 1324083581831888902) (lf 9150666050922397696102) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 130305886871749) (lf 909801897425715208) (lf 130305886871749) (lf 130305886871749)) (lf 2056411)) (node (node (lf 2214731789) (lf 9150666019036560490540) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 138001058529300) (lf 1433647) (lf 1433647)) (node (lf 14899789974) (lf 82470352125974) (lf 14899789974) (lf 14899789974)) (lf 3326231)) (node (node (lf 18143619768341) (lf 8855464078357723643962) (lf 18143619768341) (lf 18143619768341)) (node (lf 1515673) (lf 137999715991588) (lf 1515673) (lf 1515673)) (lf 6778806339) (lf 981868290710913048)) (node (node (lf 2214846487) (lf 131948912394312) (lf 2214846487) (lf 2214846487)) (node (lf 46734412161093) (lf 138004682096728) (lf 46734412161093) (lf 46734412161093)) (lf 62129856929895) (lf 981868287690702872))) (node (node (node (lf 10268778629) (lf 9371900838335818137628) (lf 10268778629) (lf 10268778629)) (node (lf 12416589989) (lf 1130493675550572552) (lf 12416589989) (lf 12416589989)) (node (lf 1695943) (lf 8191020978444014092300) (lf 1695943) (lf 1695943)) (lf 8523792478)) (node (node (lf 1543675923) (lf 139646433034292) (lf 1543675923) (lf 1543675923)) (node (lf 1958063) (lf 1130511268676403222) (lf 1958063) (lf 1958063)) (node (lf 51683154018330) (lf 999887085186564128) (lf 51683154018330) (lf 51683154018330)) (lf 3309863)) (node (node (lf 101715631349909) (lf 1144019866924679232) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126002723126591642) (lf 138001058709546) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1099008066820260036) (lf 112155286896651)) (node (node (lf 35736342749213) (lf 9150621000632472748108) (lf 35736342749213) (lf 35736342749213)) (node (lf 1026937276495052932) (lf 666607517547266056) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1080995317645164718) (lf 918817891968155672)))) (node (node (node (node (lf 1597573) (lf 8855464059666025971736) (lf 1597573) (lf 1597573)) (node (lf 7084274890716363292816) (lf 9372026969911710318676) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 48933166948361) (lf 7453178234893030866952) (lf 48933166948361) (lf 48933166948361)) (lf 2007267)) (node (node (lf 918820095555379332) (lf 1144008871808237612) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 102816082649251) (lf 1130485979237498892) (lf 102816082649251) (lf 102816082649251)) (node (lf 14698586323) (lf 7453205263087864905748) (lf 14698586323) (lf 14698586323)) (lf 3285391)) (node (node (lf 83418980732527781374738436) (lf 1144039658134208564) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953460881) (lf 1130525562596212762) (lf 12953460881) (lf 12953460881)) (node (lf 14832738461) (lf 1071965575314260038) (lf 14832738461) (lf 14832738461)) (lf 3162443)) (node (node (lf 120409073901723) (lf 1026932871938015304) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362469408) (lf 138001864130628) (lf 4362469408) (lf 4362469408)) (lf 130857387704486) (lf 1080990361923141643))) (node (node (node (lf 2483200005) (lf 918820090991247388) (lf 2483200005) (lf 2483200005)) (node (lf 55528894275619) (lf 8855473108646722584676) (lf 55528894275619) (lf 55528894275619)) (node (lf 119860459299010) (lf 792708307113869320) (lf 119860459299010) (lf 119860459299010)) (lf 2039929)) (node (node (lf 1302673) (lf 8486484153190006341676) (lf 1302673) (lf 1302673)) (node (lf 97318390292621) (lf 134699570364428) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510330671253) (lf 828747003898052630) (lf 121510330671253) (lf 121510330671253)) (lf 3244303)) (node (node (lf 10256524826167014998022) (lf 102261695512634) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3557179412) (lf 1103512761327796256) (lf 3557179412) (lf 3557179412)) (lf 14967070879) (lf 3252619)) (node (node (lf 88521223397517) (lf 1080983764853276744) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235326147) (lf 1130534361507938372) (lf 15235326147) (lf 15235326147)) (lf 60480320979018) (lf 8855139800492854706200))) (node (node (node (lf 319495) (lf 1116978477548503068) (lf 319495) (lf 319495)) (node (lf 1368227) (lf 1144046255204073578) (lf 1368227) (lf 1368227)) (node (lf 14832738445) (lf 5534689831825006821388) (lf 14832738445) (lf 14832738445)) (lf 2056413)) (node (node (lf 3288604689) (lf 1116994970222805044) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 134700107366420) (lf 3154468903) (lf 3154468903)) (node (lf 66526426865689) (lf 6272640667264605274138) (lf 66526426865689) (lf 66526426865689)) (lf 3277083)) (node (node (lf 48930482233367) (lf 9150620990736868098106) (lf 48930482233367) (lf 48930482233367)) (node (lf 16711688377) (lf 134702523793446) (lf 16711688377) (lf 16711688377)) (lf 15369789603) (lf 1116978477548142603)) (node (node (lf 6375596055) (lf 1144046255204073544) (lf 6375596055) (lf 6375596055)) (node (lf 46734412128261) (lf 5460866824533992112136) (lf 46734412128261) (lf 46734412128261)) (lf 69826438324327) (lf 1080947480969248792))) (node (node (node (lf 221195) (lf 1026906484061798428) (lf 221195) (lf 221195)) (node (lf 828759099600830600) (lf 1103478674856214536) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14966972619) (lf 828747003226963980) (lf 14966972619) (lf 14966972619)) (lf 17249067257)) (node (node (lf 10403094675) (lf 1117004865827602484) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672337) (lf 134700241453078) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610245066907) (lf 1071946878650351652) (lf 122610245066907) (lf 122610245066907)) (lf 3244331)) (node (node (lf 720660063086346376) (lf 9150566950839874437184) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 17114341563) (lf 138000118513706) (lf 17114341563) (lf 17114341563)) (lf 1099008066820014244) (lf 131950455947336)) (node (node (lf 10625612834976808796184) (lf 8855419056655101018196) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 56630151028807) (lf 5903633718300100444168) (lf 56630151028807) (lf 56630151028807)) (lf 62129856913457) (lf 83569997840408))))) (node (node (node (node (node (lf 548869) (lf 9150503878454858579992) (lf 548869) (lf 548869)) (node (lf 10805829789) (lf 8855464092651374805076) (lf 10805829789) (lf 10805829789)) (node (lf 12027736546106338197510) (lf 7305586267904576503816) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16175194289)) (node (node (lf 80999653353768227677749252) (lf 8855473069064303984668) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101166882259080) (lf 1103490769484300296) (lf 101166882259080) (lf 101166882259080)) (node (lf 1695949) (lf 1071957875780075532) (lf 1695949) (lf 1695949)) (lf 2105593)) (node (node (lf 7748434236364146507923) (lf 116555346772020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 1103512760656707606) (lf 11879702701) (lf 11879702701)) (node (lf 9224362949183415074970) (lf 891813892429758502) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260721)) (node (node (lf 1269787) (lf 8855473088855513284672) (lf 1269787) (lf 1269787)) (node (lf 17114341535) (lf 138001058758704) (lf 17114341535) (lf 17114341535)) (lf 57731273252903) (lf 1117009263874179083))) (node (node (node (lf 1597587) (lf 9150620972045170425880) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 1035947768177016922) (lf 11208532131) (lf 11208532131)) (node (lf 58829040083011) (lf 7305631303900850290696) (lf 58829040083011) (lf 58829040083011)) (lf 2056371)) (node (node (lf 253969) (lf 9150449846254446313516) (lf 253969) (lf 253969)) (node (lf 102266259726498) (lf 1130494775330652172) (lf 102266259726498) (lf 102266259726498)) (node (lf 1728659) (lf 828753600833699860) (lf 1728659) (lf 1728659)) (lf 3227913)) (node (node (lf 86321931657349) (lf 131948912394292) (lf 86321931657349) (lf 86321931657349)) (node (lf 3959857203) (lf 1130494776672829472) (lf 3959857203) (lf 3959857203)) (node (lf 1827035) (lf 999906875724726340) (lf 1827035) (lf 1827035)) (lf 3277145)) (node (node (lf 981886983818403986) (lf 1144026463994478664) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 141300197695665) (lf 16443179096) (lf 141300197695665) (lf 141300197695665)) (lf 66527500755045) (lf 136347495776263))) (node (node (node (lf 11074084997) (lf 1080949679992504348) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565667) (lf 1144039658134257764) (lf 125905692565667) (lf 125905692565667)) (node (lf 5167988748) (lf 7305793433487435923464) (lf 5167988748) (lf 5167988748)) (lf 8121024600)) (node (node (lf 1695879) (lf 1035922479409578028) (lf 1695879) (lf 1695879)) (node (lf 130304007577741) (lf 1130485979774369812) (lf 130304007577741) (lf 130304007577741)) (node (lf 1098999269653250196) (lf 738672808166719510) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3195157)) (node (node (lf 10268893331) (lf 9150503897146556252218) (lf 10268893331) (lf 10268893331)) (node (lf 1466535) (lf 1103478676735262756) (lf 1466535) (lf 1466535)) (lf 17248805025) (lf 702645113813434392)) (node (node (lf 720662262378037388) (lf 1080989262411497544) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235375299) (lf 138001997692998) (lf 15235375299) (lf 15235375299)) (lf 16175177933) (lf 7822194189957278826520))) (node (node (node (lf 1630343) (lf 8855355975473992138780) (lf 1630343) (lf 1630343)) (node (lf 15503515811) (lf 1103463281693196296) (lf 15503515811) (lf 15503515811)) (node (lf 5302214727) (lf 6272559594774731063308) (lf 5302214727) (lf 5302214727)) (lf 2007261)) (node (node (lf 10805715081) (lf 116553870278708) (lf 10805715081) (lf 10805715081)) (node (lf 1450159) (lf 1130493676490096662) (lf 1450159) (lf 1450159)) (node (lf 1549304248486395928) (lf 999900282681540634) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3293473)) (node (node (lf 48930482233353) (lf 9150666026733141884986) (lf 48930482233353) (lf 48930482233353)) (node (lf 3959832618) (lf 1130525563401519142) (lf 3959832618) (lf 3959832618)) (lf 57731139018789) (lf 136347495333899)) (node (node (lf 10671579287) (lf 9150539935839179931724) (lf 10671579287) (lf 10671579287)) (node (lf 125908377247941) (lf 630578720528236552) (lf 125908377247941) (lf 125908377247941)) (lf 132507192058063) (lf 8486340027006813945880)))) (node (node (node (node (lf 286739) (lf 954846691000483864) (lf 286739) (lf 286739)) (node (lf 10805813401) (lf 8855473099850629562452) (lf 10805813401) (lf 10805813401)) (node (lf 48933166964805) (lf 8781325793804024987656) (lf 48933166964805) (lf 48933166964805)) (lf 974947)) (node (node (lf 112710479126669) (lf 1116978477548781596) (lf 112710479126669) (lf 112710479126669)) (node (lf 58827831894059) (lf 137997836812296) (lf 58827831894059) (lf 58827831894059)) (node (lf 1679505) (lf 5903633724897170210836) (lf 1679505) (lf 1679505)) (lf 2105537)) (node (node (lf 46731190542357) (lf 119853881704500) (lf 46731190542357) (lf 46731190542357)) (node (lf 132504104607919) (lf 1130494776270176282) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832853197) (lf 101166210678822) (lf 14832853197) (lf 14832853197)) (lf 3342661)) (node (node (lf 50031738740763) (lf 1116998268758081600) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114292383) (lf 134701986283568) (lf 17114292383) (lf 17114292383)) (lf 65428391780391) (lf 1080983764853276679))) (node (node (node (lf 872488965) (lf 9150666008041444212760) (lf 872488965) (lf 872488965)) (node (lf 11476983971) (lf 1080983764853407834) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385855918090) (lf 738665111585325064) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1126034062429536434)) (node (node (lf 253959) (lf 1080958476085690412) (lf 253959) (lf 253959)) (node (lf 24741897609229) (lf 1130500272888872972) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972369429) (lf 1071957876316946452) (lf 48933972369429) (lf 48933972369429)) (lf 3178765)) (node (node (lf 702645114753925252) (lf 1144046255204073524) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3959840787) (lf 1103489671583268896) (lf 3959840787) (lf 3959840787)) (node (lf 1827023) (lf 999907975907491910) (lf 1827023) (lf 1827023)) (lf 3318163)) (node (node (lf 18143888236557) (lf 116555346772040) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 134706147819630) (lf 5033730115) (lf 5033730115)) (lf 66527500755017) (lf 1117024657037197323))) (node (node (node (lf 13221601413) (lf 9150422815860589019164) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 1080990361923174502) (lf 125905692565637) (lf 125905692565637)) (node (lf 14832738507) (lf 891787498916200456) (lf 14832738507) (lf 14832738507)) (lf 16712106168)) (node (node (lf 927837191354318982) (lf 1080958476085968940) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1062946280693907596) (lf 1103478675661520916) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14899888326) (lf 101165136805910) (lf 14899888326) (lf 14899888326)) (lf 3227927)) (node (node (lf 1237139) (lf 981886980462428218) (lf 1237139) (lf 1237139)) (node (lf 101167016493206) (lf 134701180977188) (lf 101167016493206) (lf 101167016493206)) (lf 1859683) (lf 954846689523597319)) (node (node (lf 990879889489035404) (lf 1080990361923141704) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55530236715075) (lf 138002266128458) (lf 55530236715075) (lf 55530236715075)) (lf 15906480301) (lf 864774695634239512))) (node (node (node (lf 9740205138888510980100) (lf 8486457122796149047324) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589991) (lf 1103469878763061256) (lf 12416589991) (lf 12416589991)) (node (lf 7449731143) (lf 7305577262904345001996) (lf 7449731143) (lf 7449731143)) (lf 69826975227999)) (node (node (lf 1319057) (lf 7114129460) (lf 1319057) (lf 1319057)) (node (lf 16040452267) (lf 1130500273559961622) (lf 16040452267) (lf 16040452267)) (node (lf 50033349713947) (lf 891800693055733792) (lf 50033349713947) (lf 50033349713947)) (lf 3211559)) (node (node (lf 88520954929289) (lf 105560230395968) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550824107) (lf 1130534359494672422) (lf 12550824107) (lf 12550824107)) (lf 57181383196708) (lf 1116994970222805003)) (node (node (lf 14966579351) (lf 9150611993433217990732) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276964839618) (lf 828743704423596040) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 140203773452495) (lf 864774696171208728)))) (node (node (node (node (lf 1106053) (lf 9150566928849641881624) (lf 1106053) (lf 1106053)) (node (lf 10805780625) (lf 1117009263874359380) (lf 10805780625) (lf 10805780625)) (node (lf 48933166964745) (lf 6493947543058389352456) (lf 48933166964745) (lf 48933166964745)) (lf 679987)) (node (node (lf 112711552835717) (lf 94562832252972) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884532267570048622602) (lf 1103512759717183496) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728595) (lf 5903651739295679725588) (lf 1728595) (lf 1728595)) (lf 3227907)) (node (node (lf 46732801187861) (lf 125351439925300) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766673) (lf 1130511268944838682) (lf 106114751766673) (lf 106114751766673)) (node (lf 1810589) (lf 107764488405060) (lf 1810589) (lf 1810589)) (lf 3260743)) (node (node (lf 102814874558611) (lf 9372062987713613070400) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581121) (lf 138000521297968) (lf 1581121) (lf 1581121)) (lf 127008828350631) (lf 1144034161180262490))) (node (node (node (lf 1409392645) (lf 8486276978811053899804) (lf 1409392645) (lf 1409392645)) (node (lf 15235113123) (lf 9372026973210245202010) (lf 15235113123) (lf 15235113123)) (node (lf 981897982156300482) (lf 6494019600652427411464) (lf 981897982156300482) (lf 981897982156300482)) (lf 8523817079)) (node (node (lf 647215) (lf 8855392013067104190508) (lf 647215) (lf 647215)) (node (lf 24741830492172) (lf 1103490769752735756) (lf 24741830492172) (lf 24741830492172)) (node (lf 46734747664404) (lf 81370840498196) (lf 46734747664404) (lf 46734747664404)) (lf 3326221)) (node (node (lf 954848892909928580) (lf 918836583665827898) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824099) (lf 1130525562998865952) (lf 12550824099) (lf 12550824099)) (lf 17114587295) (lf 3285391)) (node (node (lf 15944663597068) (lf 1026940568519524424) (lf 15944663597068) (lf 15944663597068)) (node (lf 13356277955) (lf 134703328460868) (lf 13356277955) (lf 13356277955)) (lf 66528037642313) (lf 7822122132363240767512))) (node (node (node (lf 1105927) (lf 1026906483658915868) (lf 1105927) (lf 1105927)) (node (lf 10847144907794593103878) (lf 9372026979807314968678) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 909801898499457032) (lf 112713566560397) (lf 112713566560397)) (lf 2056379)) (node (node (lf 3288473613) (lf 9372026947921477763116) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 1103489670777962516) (lf 3288719403) (lf 3288719403)) (node (lf 122059885166742) (lf 6272613645666841002010) (lf 122059885166742) (lf 122059885166742)) (lf 3162395)) (node (node (lf 13745439023113) (lf 9150611983537613340730) (lf 13745439023113) (lf 13745439023113)) (node (lf 2039993) (lf 1130534359360454692) (lf 2039993) (lf 2039993)) (lf 7181492323) (lf 1080947482513244184)) (node (node (lf 6375612447) (lf 136347495776328) (lf 6375612447) (lf 6375612447)) (node (lf 55530505183301) (lf 138003608305758) (lf 55530505183301) (lf 55530505183301)) (lf 69826572574827) (lf 1026904284635496472))) (node (node (node (lf 10268844169) (lf 8855419025868775440412) (lf 10268844169) (lf 10268844169)) (node (lf 11879620745) (lf 1103473177297993736) (lf 11879620745) (lf 11879620745)) (node (lf 1827023) (lf 666609717644263436) (lf 1827023) (lf 1827023)) (lf 8523726942)) (node (node (lf 1812111379) (lf 954875276826345524) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 1103490770423824406) (lf 1450033) (lf 1450033)) (node (lf 50033282596890) (lf 828753601907441700) (lf 50033282596890) (lf 50033282596890)) (lf 3326247)) (node (node (lf 101715094446217) (lf 9150503900445091135552) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581243) (lf 1130511270018580522) (lf 1581243) (lf 1581243)) (lf 1099008066820260004) (lf 116557292929096)) (node (node (lf 35736342732825) (lf 1117004865827848268) (lf 35736342732825) (lf 35736342732825)) (node (lf 8412670172895966150788) (lf 8191020976244990836744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1144046262788145326) (lf 954846689523990552)))) (node (node (node (node (lf 1204359) (lf 9150611964845915668504) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 9372062998708729348180) (lf 1335331) (lf 1335331)) (node (lf 57729259970569) (lf 693629115311538184) (lf 57729259970569) (lf 57729259970569)) (lf 2007251)) (node (node (lf 918828891648401540) (lf 837764093523214380) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 837765199746654370) (lf 1103466580496564236) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14295916739) (lf 720657310145576980) (lf 14295916739) (lf 14295916739)) (lf 3318163)) (node (node (lf 83418980840614172431630340) (lf 126450951569460) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16174817457) (lf 137999044902938) (lf 16174817457) (lf 16174817457)) (node (lf 1826911) (lf 12348883032) (lf 1826911) (lf 1826911)) (lf 3195211)) (node (node (lf 120409073868947) (lf 1035940071326974024) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953526449) (lf 134703463465030) (lf 12953526449) (lf 12953526449)) (lf 127008761233574) (lf 1117019159478976523))) (node (node (node (lf 4630683653) (lf 981870486713958428) (lf 4630683653) (lf 4630683653)) (node (lf 55528894341157) (lf 9150621013826612281444) (lf 55528894341157) (lf 55528894341157)) (node (lf 119860593516738) (lf 882806691161735176) (lf 119860593516738) (lf 119860593516738)) (lf 66528440295513)) (node (node (lf 1433745) (lf 981879283881033772) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 1130525561656688652) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098999269653364932) (lf 693636811892932630) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3260687)) (node (node (lf 10256524826167014998022) (lf 1080966172667084858) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3557064724) (lf 1130534359092019232) (lf 3557064724) (lf 3557064724)) (lf 17114587343) (lf 3187075)) (node (node (lf 86322065875085) (lf 1117012562409111624) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 1130514570432561222) (lf 13624729795) (lf 13624729795)) (lf 60480320978986) (lf 9150287705672744402968))) (node (node (node (lf 581639) (lf 1144000075715379228) (lf 581639) (lf 581639)) (node (lf 15503515811) (lf 1144050653250650218) (lf 15503515811) (lf 15503515811)) (node (lf 15906480269) (lf 5682263784414951669772) (lf 15906480269) (lf 15906480269)) (lf 2105589)) (node (node (lf 9731940489) (lf 105557948629044) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 137998642249748) (lf 7449468971) (lf 7449468971)) (node (lf 66526426767385) (lf 828753601236353050) (lf 66526426767385) (lf 66526426767385)) (lf 3178785)) (node (node (lf 48929945346057) (lf 9371981919621785370682) (lf 48929945346057) (lf 48929945346057)) (node (lf 136902151184537) (lf 138001058676774) (lf 136902151184537) (lf 136902151184537)) (lf 15504007363) (lf 1116987273641295879)) (node (node (lf 10805829787) (lf 1144050653250650184) (lf 10805829787) (lf 10805829787)) (node (lf 97926090784102505085681668) (lf 5682227753418909384712) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 69826438324303) (lf 1116976278525083672))) (node (node (node (lf 352267) (lf 8855464061865049227292) (lf 352267) (lf 352267)) (node (lf 101166882275492) (lf 1130500272620437512) (lf 101166882275492) (lf 101166882275492)) (node (lf 16040714443) (lf 7453178237092054122508) (lf 16040714443) (lf 16040714443)) (lf 17249067249)) (node (node (lf 12013707411) (lf 1144026463994478644) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446929) (lf 137998776336406) (lf 62126769446929) (lf 62126769446929)) (node (lf 122610245001371) (lf 828755801064947750) (lf 122610245001371) (lf 122610245001371)) (lf 3309867)) (node (node (lf 828750302635278484) (lf 8486529200181396406336) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1581231) (lf 1130525563669954602) (lf 1581231) (lf 1581231)) (lf 1892455) (lf 136347495497735)) (node (node (lf 10625612834976808796176) (lf 9150566961834990714964) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12027628456416746422278) (lf 6051207670890045292552) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 7584202856) (lf 1080947480969412632))))) (node (node (node (node (node (lf 286727) (lf 8043735262827291246616) (lf 286727) (lf 286727)) (node (lf 12953329823) (lf 9150611997831264501844) (lf 12953329823) (lf 12953329823)) (node (lf 15503777987) (lf 7453160220494521352200) (lf 15503777987) (lf 15503777987)) (lf 16175177905)) (node (node (lf 81000833945388945089052676) (lf 9150620974244193681436) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 1130512367248523272) (lf 1400875) (lf 1400875)) (node (lf 16174932173) (lf 7305793435686459179020) (lf 16174932173) (lf 16174932173)) (lf 17249018049)) (node (node (lf 1220629) (lf 1080980466318344244) (lf 1220629) (lf 1220629)) (node (lf 132503030849709) (lf 1130534358420930582) (lf 132503030849709) (lf 132503030849709)) (node (lf 9224371956382669815962) (lf 909828290939273254) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3309873)) (node (node (lf 32437673631771) (lf 9150620994035402981440) (lf 32437673631771) (lf 32437673631771)) (node (lf 1532079) (lf 1130511270421233712) (lf 1532079) (lf 1532079)) (lf 61029808365639) (lf 1035947770123173978))) (node (node (node (lf 1597603) (lf 9371981900930087698456) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 8855473103149164445786) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 720650713075810312) (lf 58829979623499) (lf 58829979623499)) (lf 1859795)) (node (node (lf 385041) (lf 918828887084433452) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 1103475376589717516) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 7453250299084138692628) (lf 14698569923) (lf 14698569923)) (lf 3260681)) (node (node (lf 117108525703317) (lf 136347495776308) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187619) (lf 1130496975696117792) (lf 3557187619) (lf 3557187619)) (node (lf 14967070927) (lf 107759119564868) (lf 14967070927) (lf 14967070927)) (lf 3342681)) (node (node (lf 981886983952621714) (lf 981901273039798344) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1153027619828400288) (lf 138003608961118) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 57731273498697) (lf 136348502524010))) (node (node (node (lf 13221568645) (lf 1116978477548339228) (lf 13221568645) (lf 13221568645)) (node (lf 11611185285) (lf 9150666049822886068324) (lf 11611185285) (lf 11611185285)) (node (lf 42336164282380) (lf 882780299661443080) (lf 42336164282380) (lf 42336164282380)) (lf 17181909236)) (node (node (lf 1433759) (lf 8855473077860397006892) (lf 1433759) (lf 1433759)) (node (lf 130303739076749) (lf 1130491477332590612) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967005383) (lf 828753600967917590) (lf 14967005383) (lf 14967005383)) (lf 3227925)) (node (node (lf 10268893331) (lf 8486457139288823463994) (lf 10268893331) (lf 10268893331)) (node (lf 1466519) (lf 1130500274499485732) (lf 1466519) (lf 1466519)) (lf 1810593) (lf 83567715745799)) (node (node (lf 990879889489084564) (lf 1117018059967332424) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8338874188302428700867) (lf 1103512763877933126) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175177901) (lf 774702705905336344))) (node (node (node (lf 1122313) (lf 9150503880653881835548) (lf 1122313) (lf 1122313)) (node (lf 11879637157) (lf 1103464381204840456) (lf 11879637157) (lf 11879637157)) (node (lf 6375989323) (lf 6493920523659648335884) (lf 6375989323) (lf 6375989323)) (lf 1941725)) (node (node (lf 11879456905) (lf 119852807815220) (lf 11879456905) (lf 11879456905)) (node (lf 16040468655) (lf 1103473178237517846) (lf 16040468655) (lf 16040468655)) (node (lf 12691900403601361141784) (lf 7305793443383040573466) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3195173)) (node (node (lf 88520954929301) (lf 9372062984415078187066) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959832602) (lf 134701315325990) (lf 3959832602) (lf 3959832602)) (lf 57181383442500) (lf 1035930175722176523)) (node (node (lf 1302683) (lf 9371900864724097204300) (lf 1302683) (lf 1302683)) (node (lf 117111747289221) (lf 5534689829625983565832) (lf 117111747289221) (lf 117111747289221)) (lf 132507192058031) (lf 837753100688637976)))) (node (node (node (node (lf 548883) (lf 8855392002071987912728) (lf 548883) (lf 548883)) (node (lf 106113677893777) (lf 9150621005030519259220) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729259987013) (lf 5903651732698609958920) (lf 57729259987013) (lf 57729259987013)) (lf 974931)) (node (node (lf 112711552868493) (lf 1144000075715657756) (lf 112711552868493) (lf 112711552868493)) (node (lf 58827831861283) (lf 1130525561388253192) (lf 58827831861283) (lf 58827831861283)) (node (lf 16174915729) (lf 828744804740546580) (lf 16174915729) (lf 16174915729)) (lf 3187075)) (node (node (lf 46732801155093) (lf 1117012562409111604) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460909) (lf 1130496975293464602) (lf 12953460909) (lf 12953460909)) (node (lf 14832853149) (lf 1071957877524906022) (lf 14832853149) (lf 14832853149)) (lf 3162439)) (node (node (lf 85231410240267290920763402) (lf 1144019866924957760) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 2089135) (lf 138000521166896) (lf 2089135) (lf 2089135)) (lf 61029808136231) (lf 1080983766396960858))) (node (node (node (lf 1409359877) (lf 9372026936926361485336) (lf 1409359877) (lf 1409359877)) (node (lf 12013854883) (lf 1117012562409242714) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 6272640657369000624136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2040053)) (node (node (lf 385031) (lf 1116987273641525292) (lf 385031) (lf 385031)) (node (lf 26941055082509) (lf 134702523580428) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 891794095985967124) (lf 48933972254741) (lf 48933972254741)) (lf 3195149)) (node (node (lf 7822122132367603810436) (lf 1144050653250650164) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1532083) (lf 1130512368859136032) (lf 1532083) (lf 1532083)) (node (lf 2089183) (lf 111057654448202) (lf 2089183) (lf 2089183)) (lf 3342687)) (node (node (lf 15944730714125) (lf 1080980466318344264) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 138004682702958) (lf 5033746499) (lf 5033746499)) (lf 66528037642341) (lf 1144050653250650123))) (node (node (node (lf 11074183301) (lf 9150449837458353291292) (lf 11074183301) (lf 11074183301)) (node (lf 1026915284114751620) (lf 1117019159479009382) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15906480331) (lf 8191246156226359771144) (lf 15906480331) (lf 15906480331)) (lf 140754200461496)) (node (node (lf 1187857) (lf 1116987273641803820) (lf 1187857) (lf 1187857)) (node (lf 1062944631225090188) (lf 1130500273425743892) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14899888278) (lf 999900282413105174) (lf 14899888278) (lf 14899888278)) (lf 3277079)) (node (node (lf 1302679) (lf 8855419042361449857082) (lf 1302679) (lf 1302679)) (node (lf 1581241) (lf 1130525563267301412) (lf 1581241) (lf 1581241)) (lf 6913040483) (lf 954846692946640920)) (node (node (lf 1302559) (lf 1117019159478976584) (lf 1302559) (lf 1302559)) (node (lf 46734412128323) (lf 1130534361910591562) (lf 46734412128323) (lf 46734412128323)) (lf 1080994217999302828) (lf 83567715975192))) (node (node (node (lf 9740205143286557491204) (lf 8855392004271011168284) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879637129) (lf 1130491476527284232) (lf 11879637129) (lf 11879637129)) (node (lf 7449862223) (lf 7453151215494289850380) (lf 7449862223) (lf 7449862223)) (lf 69826908110942)) (node (node (lf 1450129) (lf 131948912115764) (lf 1450129) (lf 1450129)) (node (lf 1433767) (lf 138001058545686) (lf 1433767) (lf 1433767)) (node (lf 51683154083914) (lf 891800694129475616) (lf 51683154083914) (lf 51683154083914)) (lf 3227943)) (node (node (lf 101715094462601) (lf 1080969471201968192) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550824091) (lf 1103478677137915946) (lf 12550824091) (lf 12550824091)) (lf 125909316706469) (lf 1116998268757737483)) (node (node (lf 1826975) (lf 1035940071595622476) (lf 1826975) (lf 1826975)) (node (lf 954875284410613892) (lf 7305577260705321746440) (lf 954875284410613892) (lf 954875284410613892)) (lf 140203773452463) (lf 7822284261949826400280)))) (node (node (node (node (lf 1204357) (lf 9371927857734559154200) (lf 1204357) (lf 1204357)) (node (lf 12953329817) (lf 1144030862041235540) (lf 12953329817) (lf 12953329817)) (node (lf 57729259986953) (lf 828747002958528520) (lf 57729259986953) (lf 57729259986953)) (lf 64877763379250)) (node (node (lf 112711552966797) (lf 94565113954348) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816082665643) (lf 1130534357481406472) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107603027) (lf 828747003763834900) (lf 6107603027) (lf 6107603027)) (lf 3252619)) (node (node (lf 46732801122309) (lf 1080989262411497524) (lf 46732801122309) (lf 46732801122309)) (node (lf 132504104607917) (lf 1130512368456482842) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832804045) (lf 108863999901766) (lf 14832804045) (lf 14832804045)) (lf 3293511)) (node (node (lf 120407060603027) (lf 954875276826345544) (lf 120407060603027) (lf 120407060603027)) (node (lf 532528) (lf 1130534360165761072) (lf 532528) (lf 532528)) (lf 131407143297191) (lf 1117018059967332363))) (node (node (node (lf 2483134469) (lf 9150359765465805717532) (lf 2483134469) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 9372063002007264231514) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113263389532354) (lf 7305676339897124077576) (lf 113263389532354) (lf 113263389532354)) (lf 8121147495)) (node (node (lf 81605370723245044590002182) (lf 9150539918246993887276) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26391299260428) (lf 1130512367516958732) (lf 26391299260428) (lf 26391299260428)) (node (lf 48384216432660) (lf 1071938082557460500) (lf 48384216432660) (lf 48384216432660)) (lf 3162383)) (node (node (lf 954848893111279748) (lf 981886979388538938) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12550824083) (lf 134700912672800) (lf 12550824083) (lf 12550824083)) (lf 14967070927) (lf 3309935)) (node (node (lf 17594132365324) (lf 1035947767908483144) (lf 17594132365324) (lf 17594132365324)) (node (lf 13624713411) (lf 1130525565414785092) (lf 13624713411) (lf 13624713411)) (lf 13282160193960349040712) (lf 8412417942723020161048))) (node (node (node (lf 73735) (lf 1035913683047874588) (lf 73735) (lf 73735)) (node (lf 1324114368157466630) (lf 9372063008604333998182) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 15906480325) (lf 74773770731528) (lf 15906480325) (lf 15906480325)) (lf 2105595)) (node (node (lf 2214731785) (lf 9372062976718496792620) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 1130514567077117972) (lf 3288719399) (lf 3288719399)) (node (lf 66526426865737) (lf 828750302701420570) (lf 66526426865737) (lf 66526426865737)) (lf 3195163)) (node (node (lf 48929945346069) (lf 1035930175990972474) (lf 48929945346069) (lf 48929945346069)) (node (lf 16711622809) (lf 1130496976098770982) (lf 16711622809) (lf 16711622809)) (lf 15504023779) (lf 1116976279532273688)) (node (node (lf 2080595991) (lf 139646433312840) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 1130534363252768862) (lf 55531042054213) (lf 55531042054213)) (lf 69826572574823) (lf 1035911484024455192))) (node (node (node (lf 684626317392527492) (lf 9150566931048665137180) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12416491657) (lf 1130494775062216712) (lf 12416491657) (lf 12416491657)) (node (lf 1958095) (lf 8781316788803793485836) (lf 1958095) (lf 1958095)) (lf 17114718431)) (node (node (lf 1812127763) (lf 1026932871938015284) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605713) (lf 1130512368188047382) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510733373595) (lf 765702102512386084) (lf 121510733373595) (lf 121510733373595)) (lf 3162411)) (node (node (lf 101715631349897) (lf 9150539929242110165056) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953542831) (lf 1130512369530224682) (lf 12953542831) (lf 12953542831)) (lf 1099004218327990436) (lf 126452897726536)) (node (node (lf 87045020344130017658339344) (lf 9150666036628746534988) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1026937276964839556) (lf 666607518621007880) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1144045712428351662) (lf 1026904284635660312)))) (node (node (node (node (lf 1335431) (lf 9371972893730832941080) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 8855464095949909688410) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745161) (lf 693629116385280008) (lf 57730333745161) (lf 57730333745161)) (lf 2007219)) (node (node (lf 918828892453732493) (lf 8486340038001930223660) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 95669055742114) (lf 1130488178260787212) (lf 95669055742114) (lf 95669055742114)) (node (lf 14295916691) (lf 8191075026037589147668) (lf 14295916691) (lf 14295916691)) (lf 3326211)) (node (node (lf 86321931657363) (lf 1080990361923141684) (lf 86321931657363) (lf 86321931657363)) (node (lf 16174686353) (lf 1130534358689366042) (lf 16174686353) (lf 16174686353)) (node (lf 69825364451407) (lf 130854232637544) (lf 69825364451407) (lf 69825364451407)) (lf 3260747)) (node (node (lf 837756402579759250) (lf 112157300195400) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526433) (lf 138001998348358) (lf 12953526433) (lf 12953526433)) (lf 130857387475110) (lf 1144040757645852683))) (node (node (node (lf 4630814725) (lf 1026906483658752028) (lf 4630814725) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 9371981942711529554020) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1679437) (lf 891813890416492552) (lf 1679437) (lf 1679437)) (lf 66528373178456)) (node (node (lf 1695889) (lf 9150566939844758159404) (lf 1695889) (lf 1695889)) (node (lf 130303739125925) (lf 134699570495500) (lf 130303739125925) (lf 130303739125925)) (node (lf 1098999269653364884) (lf 693636812966674454) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3293455)) (node (node (lf 1252013892092182534) (lf 1116994970222919738) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12416606359) (lf 1130494776941264932) (lf 12416606359) (lf 12416606359)) (lf 1827037) (lf 3219847)) (node (node (lf 121506572230797) (lf 1144034160575987784) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161600707) (lf 134703462678598) (lf 14161600707) (lf 14161600707)) (lf 60480320782378) (lf 9371648634557661675544))) (node (node (node (lf 1122439) (lf 7822338307344378200092) (lf 1122439) (lf 1122439)) (node (lf 1433767) (lf 9372063014101892137072) (lf 1433767) (lf 1433767)) (node (lf 130305886822541) (lf 5903624713299868942348) (lf 130305886822541) (lf 130305886822541)) (lf 2105581)) (node (node (lf 10805715085) (lf 105560230330420) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 1130534358286712852) (lf 7449468967) (lf 7449468967)) (node (lf 1549287205720621080) (lf 6494019610548032061466) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3211553)) (node (node (lf 18143619751945) (lf 1080966172667363386) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622809) (lf 1103490771497566246) (lf 16711622809) (lf 16711622809)) (lf 15504007331) (lf 1116987273641295883)) (node (node (lf 10805829783) (lf 8412670172889455689804) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289283) (lf 5903588682303826657288) (lf 117111747289283) (lf 117111747289283)) (lf 110620845065368920025317422) (lf 1143997876691959832))) (node (node (node (lf 614411) (lf 9150611967044938924060) (lf 614411) (lf 614411)) (node (lf 96768164659336) (lf 134702523547656) (lf 96768164659336) (lf 96768164659336)) (node (lf 14966972615) (lf 8781343810401557757964) (lf 14966972615) (lf 14966972615)) (lf 2105599)) (node (node (lf 14161191059) (lf 981901273039798324) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 1130525562327777302) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9224371956933029675210) (lf 828759099599880230) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178801)) (node (node (lf 828746454143238280) (lf 8855464081656258527296) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581215) (lf 138000118644778) (lf 1581215) (lf 1581215)) (lf 65428391796839) (lf 136348502523976)) (node (node (lf 10625612834976808763408) (lf 9371927890719907987540) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 98531217785703672605851654) (lf 6272568599774962565128) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129789796400) (lf 1116976278525247512))))))
set_option maxRecDepth 524288 in
private def p28925 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e045cb807d05aa059c0e781ef03d607845eb8b07167a36e402c80db016e1aec34b86ef1b4e2f4c5b641679bbe05445618dc5167a378c58f8e03152e015c05682c3172e0af45c082d502ce1a3c36486eb17a62db41a58b071b5e2b7e0eb813a82cf377c0a88ac3015a0b0c5cb8e03152e036402b8dc5167a0af45c082d5054e195432886250d421bfc034816705fe00bc1ca8adf072605cc6f7c2ef0699377e56180ad05862e5c7018a9701b2015c6e28b3d057a2e0416a83150caa19446ef839304360bbc0e08b6d15be2f4c01786eb0d1e1a840348baf02aa0d0c5834ddf9b8a377a6f1c1bb1bd5059e02b815102ce01a40178ade9b8b37147018a969b8b37bc1778b6d158602b41618b97057a2e0411182d51bc63712701c277175d380617f8d7504a537f639e86ea9bdf07c456180ad0586195c32a8651072637761a783a695872b0c0568dfb07422cf406980790cb237f45c082cf1bba07bc0f581e717ae2c1c58f8def02b238026f7c0591b72370c6f780b705b6099c5b64ddd815a37ec17286550ca23772700c275152d37766ee83929bff1cfc36b4dfd958602b46fd83a1167a034c6e182e500f20a9c32a86530ca20ae41528b550046009c01b8bbb163e06b404286ad0d1e1b546fe8393019207bc0f5843d17ae2c1c5e780f709d606426fec0ad1bba37ee32c8655059a0b446fcc2eb1bed0c5605686590caa194405d80bd07260c5407182cd05a237de11382a49beb1cf43874df38e7e1ae21d0c1e10caa194417283a1072502b60568bae9be31b740fc4def81ee01646f24dd59baa1afa6dac6570caa19446da4ded8caa19441c980cd072a118c0fb80b70e3e1b726f5c6550ca6068a6ebc62500c2018c1a640ad9b922e046eb83fb167a02b45cb834306822c1c5b6805904460b6c139827904a62d5454b86eb0062035c0ac8de18d1e1a8403443fb8caa19440f0839f072502b66e48b81015a0aa45aa82ab1586012c16a8dd70caa194c59e8dc304ee2a5c1fd81a9013202ec0d1834306822c7c5838b6d01ee088c6f043fb80ae036c6e182d500fa0fec0f781eb03ce2f5c5838b1f1b7205646f4c0f71bcf02dc6f2c6bb0d2e1b3409e43fb85aa01f432a865107260d0c1a08395160e2db40ac822307f52eee0f38daa87f7036c6e1805b03ee1b74370868f0d2e1adc37586a5016e095403880690afa0fec0198bc91aaa2eea6ebc0bd1b922e0405682e5172e0aa45aa82ab1586012c04c82ef16da088c1698343160e09dc54b8de3167a06ec0e08dd69bc7016c12986eb0d1e1a8406c8dc31bc2056400080689bc3016c0ac813b04a6376636787350de1375e58f80f703ae016c56f8277152e055401780d91b9f04ec0348da58d921cf435046db8e7e1b12056cda50db637640568dc91bae2e0236dc653015a188c05d81ef03d6079c0f08bd7160e2c7c07b86db1b9d377e59e839f175d375e6eb8b069bbb0e745d74ddb88a210e26ebcdd71b5f03c407b8dae9bb30d3c5d74dd780b21954328839305a60bbc0a18b6d0da2088c6eac2531ba71a743794dd18aa216ea6e7cbcf1af613526e6c6f3016e1a7435f4dcb8caa194c6e04dc98caa371e17582a0815b02b46e38b1e815b370c59e81cf0156029432a8653034606e40d481bb15be2b0c01a80850d5e1a4c3808dc3167a073c05880a50caa19440568393072a0e8417f8b969b87073c32a865303a2074c6e14bd38446094a056c1cf016202b432a865305de0bac5b68b810446094c378869b0d9e371c58f81a701e2040407d8b0715be04fc0ab8bd29b8f075c6e2cda5160d370e5838b1f1b8304040d34dbf85fe36f605b88338dfe1c7e39e86b68db72c7c59e8dbd1b7201ec32d865309d620cc0c881c9038e1b6c024809d0d3610fc38f8429075a11645dd4dbd835206ac0d68adf158636ee02480989b73194c2358467179235ec5e74db78cae18641aa86489b6b02f40738db3874e0e4a6d8c6350ce136be6d58b1e9b5b18e43384dab8caa194c0d34da98c6a19026d3c341175d36961a18bae9b47188c2684da18caa194417985f701920e4a6cfc6590cae19441be831d0c1611dc2fb4d9d8b6a18fa325c6330c9508be11782310c59366e18d83a69b33052c1a64d978c6a19ca323c62f0d06191a6cac62f06ae19326c9c2290051364624b84f09b1f18cc24c8519024e12fa343c6870c5e0d6c32543218c5e191a186c321061a03326c6c023004a15826c5c51b011a08440e44d8985da0a7a14ec2eb0539361e174829e8cf719ec3244d85802e00941f74d8386e636061138d7f85d60a7a6bec0fd0259356e1de8d5a9af711e41de843c9af3059c07c812c9aef0c046bac6eb1ae71cf437f43738caa0dca6b8c05f01ca05c403b4d6f8e2a35b639a86ce9ad703140144229845208ac3164d6988f610f26b3c0e503be05b410d4d65890603326b1c627099d193e343864e9ac3150c54747298e7a1ca26afc62f0c953576328865512c5356e23c84349ab315242a386689aaf150429f8668951f2a242758a8e9a9b0edc6a64d5588e6354e03283b50815354602f84730815353e02f80e900ed35362258d4b88e210d26a4c51b0cd113be21384ee9a8f109c2df4d458a2619a26a1c62b06a63506131834c9a7f109c27a4d3d8206068269dc49d093e00a269cc6431a6f184419c4d3585f2180a699c2f90561) (ReplayFast.packedGroup 6 0x2c32216c21d0549041611182548147001c0b38b59020a2ac405180cf0d3607ac70d8b71171e010411181eb1b962c4416f8d710dda1bcc349869d085a1c5c5c884751c1e016c5678b8b09962e242c78de89ae30b7c02d8d70971f0d0c141442d9c1e1be438e8b8f159e2e2c2dc84eb052610b41538b87887e0272567c6531bb51a6e55880cf014a04140b3800716b20b7c02d8aed1c22386c5b88223170e29f406b8b291bc62c4412980f70de21a6c367813b02a205545c28acf073e2e560e0821a970f001c0b381051c22386c55880cf170a01045ac8b710cb2188430c82770b362e545a385750596160c5c3809c9c330a2c4ac4b8788b211445c38b8b0aca16e451c4e1195da2ac406780a3020a059c707800716b20b7c31080c70192079c0f08b11165203dc06b8a7d1c2a09dc2cd8b950b06384270ac62506993846020805b0cb219545a3821f04aa1bb437986930d3a1a4438b8e11004e0ea41528013059600fc04e8459170d3846329843d1aa22e2c5c48de9875e1012558c1671c1e001c5ac82df00b6195455880c7039e079c588807b016e1aec34b86ef172a160c12a821d04460a945b84ab1820a001c5ac81671c32386c5b88ab11bd23852558c22305be016c6b88dcb1622383c16f805b0dde1a5c35d80b71c2207645584e1b8caa194417582a1057a0e4c1a7827c9c33195403d807d16222dc46d582eb1c2f008c1524e159c1e0b7c02d80b70d761a5c377805b0caa094c5e9821d16e20bac1524de99c2237a4709cde3165138460e881d31622372c5764d7184aa160c5ca4105800e2d646fd8dc916e2088c55681671c1e0b7c02d82530dde1a5c35d810500f2073c0f080b701a62ca2082cb591bf637245b8822305be016c12986f10d361b3c37786970d761bb4349871d155a01e47078623020a02dc0698b290a8635c42674e0f8ca611a42368b8b1af62e226b8cdcb162201846fd8dc916e22ab403c854301da2e4423780b701a229f45c78d7106fa03326b8cdcb0cb6359c0e58ba7808635c25c7c46f08e211cc5c58b890b720ebc275842e820b04146e58b1103b20744558cb910a862ca2082c1cf16b2016c5768de91b5603c407d8acf027e055c5c7400782ce195432882ef020a383c00381cf07260d3c1a58b850cae0e9c1ca81cf014a0b7403e806315620aac17f86ff0e021a3c34986f70d5e150c0768e07019a37ac0dc8471035202140018035052616e456b48c78ca2231c70888cc800f059c70781051bf6372417780630caa19445d381e107f60e4c1a58b8515620e54003846301da0332708c5db11a92e9e17786570caa19441a083a707260d2c0f78b8505ba01f455882ab01aa2e9c577846f00b202dc35b868f0dfe0c042fd8baa800f01f415580d5000d383e0828dfb1b92369a706c0f101ee2eec5874e0b80d2000409d4e09810a0bfc700c6af17471cfc38048bd88e20332082c8bd04d222f4177831502ce04140e781ef03d6079c0f0826b15de2e145a48ba293271cec36649858ca2264c4c585db1309379632c86570c152e8e540805905b203645958b131746056407b8de4820b0bbc5b688bd062a018c0b386570caa19441c980cd072a0e9c1a58de3020a0a9c70047078d3a1c1a700ce010a86381e7038b1b03b62b82703c1d703b22bfa700ce011709381600283fe9c032d24231800708e6036432c86570ca609ac1318a6b150e182c54984711ac217ec2c08a26800f0b6432982ff1b7e1bfc003805900ba1a3c5758af70dee35ec14985b915f12d2603d807d161d0416112804b0cb2189431186210c3202746ef8105049e35ac1f08572917b0bbc18a806302ce196432b86550ca2189431182cb04b622f41c9839506820d2c5b683a7019a378c6ef810516922dcc5778b8516260b740eb807b08c6188c31080591b7e0364540804108e211cc04e8d6b08b20f1a6f4cb1103ae2bb26e1cb0f03ae2baa5a4cb851b862d226efc1c11b75370e1548b7296431c742154ae58e7a1b2245ec2ef062a059c0e781ef03d6079c0f08da700fa0b7445e8b4715ca2c2c5908b4f01b611bc6e28159169209c453948bd82ce0bbc18a8da705ba01f40f081eb03de073c45e8b2915da2e442378db31b8629f26e2c0591bd1370e1388b849b67016401880d702b201a438fc0b70e3e1a8245ec16705de0c546d3822103c2079c0f581ef039e032432c82cb05520d0445e4ba395de2e9c02c846f016d22f63298aef00b222f46ed8ba29b4f0d045b94b978bf62dfa45ec2dd00fa194c23485b9117a0a4c37c86930d7202dc06d8b0909d62cd25b6c6570caa194405d80df1b650c5632a822d0549059e6d380ad82ce2d545b6821f00b602b415386590caa194418a80a50162073c6e18b3d07422e5c16582eb07262b0e1ca8e00862b059c5aa8b6d043e016c5618315015a19543288dc5172e0b9415d8b8100fa0b6c6ef8e0507260e7412986ef0e76375c35d80cd08c602da702c0ad15860aec5c082db00fa016c0f78bd71b7202dc35d8e038d2e1bbc5e94ddf815a37145cb83a1167a035c54b8dd503d6189413c834c9bab0b9432a8651061e0e4a6e2c16716aa2db410f80ad0cb2195417a82cb05d60a940118bbb163e01ec6e28daf01b62cf41fd8bae9b8b195417582a5003e0c542318db9019a07bc5eb4daf85ae016c6ea80b682cf2b0c05682bd0586)) (q (ReplayFast.packedGroup 6 0x2b8c5dd80db15c207446d74ad78b7229da55cc6f917460c0253bc6590cae1884305859b16061b5e2fd858314991a6e003818d1c29162e0038b5d02ce001c051858b164a0e7c32c86570c42182c2cd8b690bf60e644c2458b82ce001c051818d0b162d5c2dc8ae900b211a403f82d90cb2195c06d81d30c162da42fd858d05522cfc13b835314ee0564414458b95d20164234807f05b2195417582a1054a0a9c0118bbb161a075c2c38b2501b616342fd8b688b0f18941fd834c831b001c34d818c89db2d8c2c78bbc831b063400384ed0b0e162c5b145d98e7e1aba2c6cdbd0601162e00381670ca635ec5b0858116d1162606a8acf1549161e0b3818d09da194c2c185871af62f322c3c1670a43163c2c18bc489db07ac6e5818d000e059c2768b0d0b062c72276c1670a42063400385890b721b5c5b284cb16c2162c2c385b909d916260b385210b7206342c68589157213b62ec84ed0ce6185c1b18d5c8bb3196432b86530ca2176255cc18d02ce14842dc86d78cb2195c329865109d6176651885d70c1628b2290c1eb1b962d240c6816701460b64003865316ae2c3c02d858f16ee35ec26585d916f22df423481d909d602dc35c86bb0d261a5c36b871d0dde148412982a70ca6163c5bb8d7b16f211a40068011043e06442148b430352020c55480e31563012c04c452180b611a416c80b70d721a4c38e86b70d1e1bfc6d783010022174c217418d83d6372c0b380a305b2001c329818d1af6132c290869b16ae2df45878b7908de2a7e03f85d900b6132c70e49ef83b21e2e3c580b68bb3018406780db01b203545938a790bb22aa23c5c6bb0d2e1bbc12c469b8caa0bac15082a5048235c2290c1eb031a132c6e5816701460b6400385210d3616e445d8b0d0f162d9245dc07d00b6088c08282930dda1cfc37c478b82ce001c051818d0d3616e4329862109d6166c512469b80fa07ac26586531af6372c0308b1916c62f2c0ec822308de36bc06780db01b203545988a89157217660b6856d808201da290c07d0996194c6bd8dcb05b20a9c15482ab0ada17ec17c82fb0a422c645b18bcb03b2016c082846f1b99148632984690b721a6c290805b0bb21e2a290c4690b721a6c03e8e0f0a421a5c377810516d1178610983a68a43194c35d8733016e17840ec81d50a422c2c58489790096038c10980988d3701f455e8b4f16ca012c02d80e3013a041421f84590dda2edc34983ad164115b62658dcb05b215b423485b90bbe1ccc34b86ef0d362d943d0c05b02091a6e32c86570c16194c3d08a2d020a17662758b0c8adb0aac15482a700fa132c3298d7b05b22ae45b18b4b1796016c082804b08de1bb437786930d2e1b5c35d87330bbe0a2c3298d7b1b962c6416c80e30132132c0d48bcb08de076405b818f01b603d45988ddf15ad06360f58dcb02ce028c00386590cae18842d08b7b0d3615b40c6860b1069063615482a700fa2ac416c86530ca217ec4ae82fb0516294451285d901c62b3c45d80b7031a2c7245dc07d15621ae435d86930d2e1c74377810516c22d8c59f83af0856012c5c348358caa3864526456d8d362dec03e8007156207ac6e5816701460b642b68b0d0446041437686930df20a4c2dc8acf163115b632c8b7b050e20d4165823904921a6c0038ab10c4216840f58dcb02ce028c16c80e3159e37942b688bb110a388c44f48bb8bf62f322b6c6550ca616e44e58957144a293451c818b0bf615b444183d5012e27ba44fcb631512041406c8d76906b1a6c5bd807d000e18842d081eb1b96028c0b386550ca6194445d889f118a232c14785b90bba038c5678b63163206340c58daf106a036c06c8e231ac22cc234dcb7b00fa001c55886210b4207ac6e5816701460b6432d8dfb1c3607247138a9f0556035434d80cb1c512a7e03e8aa5153e2a8408280db03a23732714c6550ca622ec44f88c51c3e20d42dc848b031610e458c4e278ca6118c2368de9156e10e4155848b1c3f194446288cb0baa231a70dc6230a861332707c07d154a2a7c55e8e1b02091a6e16c86550ca6194445d889f118a232c2ea869a96f7001c558816701460b647138e0f16ae2ddc53c846d01b2387c5548b7b1c41387e7148e27000e383c53c8b771c3e10445ba8e2d81c61164715c04d013938a671380071c1e29e45bb8dfb1c3e2dee20a8b7a9c1f195417582a11c1e37ea713c1eb00c2195c32a86511c4e0bac15082a5072637ec00c834301ba01dc0b683a69c4f001c31085a103d6372c0b380a30cb2195c58780e91c462e5c30588849c4b010404c495d8caa19444ae85d512ad221632a8653144e25640c588849c47018432d8e2300ee05b40b481c69c47196c020804303953886016869d00da095435080110d1e1c3c1ff4acf88e22b3a6f4c46908da2ef234ec6eb0de61a3c34e86a10e2e37a270fc0071c1e2ac40b380a305b22d5c5bb8a7908da03640718e1f01962b3c5bc83af07fe1c3c38b868f0d3a1a84379806d0006095270fc1eb1b962c3c5a48061019a11d470ec25916fa386e37781d90d2e384635d80b69c1f195417582a1057a0d0c13d4e05816e1adc35d868f0d2e1a843898de99c0a01b26edc73b0e251a6e0f58dcb0caa19441c9839506061bfc34786b70dd602dc12c869a9ae30d0c13e4b8f8de61cb438b4ab180b601745b0469b831a) (ReplayFast.packedGroup 6 0x29de1a78b128147263c32d86530ca219540f382fb03461b5c3478393014602040e683a11709263e17982e50319028e0f38dcb0c4a1944051831d06120e741a68263124a17c448e898b8bae059a051c1e70cae028c55682f31bc6261634783a68daf079c6e586250ca2195417a818d05e61a3c1c986d70699260e0ac8155158e378c54c46c58d8a1cfc35148c7961e16e458c489f817603946da4885951e29aa128c2510dde0bd40c682f31bae189432886570caa0d340f58393074e0a0c13e80e502da011403b48358c4219443cdc59d0bed1cce23b80cc8e030b5416b8b568df30bd414146ef85ea063417986510b1a1b5e1318d9f0be116361318da084a3372417a865104a2063417983fb06861a3c06481cf03ce07bc2fb85f5169217e413186530c422ba45ab8b2516ca167402c82d501b635ec2c6846716c50bde235846705ed15b606e8e2485f703ec5dd425186a60bec02f86ef0dae0bcc1fd8dc90d1e094405d80d501b615b455042fb8dde1b5c17983fb1b920bec128c2f305ae094402d86210ca21a3c06481ef0bee17d42fc81e70b3a2d241fc86f90b1a162c2338b7c8d1f194432a868e8df30bcc16b805b0ca2088c6d784630bee17d42be85f91aee0412377c6d705e6194432a81cf0d1d1b5e17a818c8d5f2cc40e98af88d4b2c8457081d115c51a6e0e78b2703a2074c5878dcb15d51a5e39e86f68d27194c6bd869b15ee00b40ac80688b17194c5bc8d7b16ed16261758655054a08746d745218e761bba276c6e1073f1cec35242f796c635ec5b0418d800e059c329862101460b640c682f7073e2d8c57485891af601642d08b6108da385434b8b5700fa13b459283fb019610f40128bbb161a075c07b8b7a89db01f4236805905b2196432b81d30c162da42fd8581106a16321cfc18d000e18941a6805b0b160bdc0c6816701460b6400386590cae18841a984ed04ee182c2cd839f15f22a245e685fb0b06208c0ac8b3107f60bac5bc8835113d0e7e13b86531af614841cf8e1f159e37ea2eec32506710e7e3298d7b0a421a5c34982d9073e17ec4ae828b16fd0e7e1a9805b0ca229543cd8823106a177453c8b7715d62dfc5c38155082e2c9c5658e2103c20fec1cf8aa9017a2e52276c58b05ee0634051800702ce196432b86210c16166c2768b4b16a61a5c2fd858305962d0c41a8e1e89db188430c86590aea09fc1a986af09da1a5c16586d70bf6174c5bf82a91c3d1b5e46382a9055e2ddc5548b7f0b1e03740208a3b013a159422a8b748d2f1954329865105d60a94013843d01921a3e1a7839289db087c02d82d90cb213b45e6869704aa387c2fd86eb05961a3c17586ff0b0e0c0406d8b308d5f017c3298d7b179a1a5c2fd88c71bf603742b64697854e0aa46e48b788d27036406a8acf14c5162e0c681670146001c2c58a7715d1162e00380a305ee059c32986210e0235ec2d086930cb2195c305858a8d27001c310865302ce028c17b86af031a1a5c02c87011af6168403e82d904462f4c37686930df20a4c32c86570c16261436b82f9178a163c52647018cb2195c3108b630c16166c36b8bcc8d2f059c32a8651110a1a5c5bc8b6305d60a942c38393043a2cc40e781ef03ce036c5e58b1908de01ec6d7469780b2059c16c86530c4235ec2d0870101960bac21e8b5716ee0094236858f1776260c3cc82591b861bbc34b86bb0e6602dc17e85de8e03194c6bd86550ca2188c3808392910b1954329865115f22bac17582a50726009c064843c8d5f063400386ae8e0307bc26a46af869e385234dc6531af610e42288ab68b17194c5b18b691af617ec5b0858114990bee06d80d914dd0bde051800702ce162c34d86af0b721c0406d82f7073e221217bc7010b161abc11181670b72016c03f80a305b2196432b8bd30dda1a4c37c829305ee0bec305898a8e03059c35785b915ae1a6c2c5846900fe028c16c80070e02073c0e981d716720aac442839f0cb2195c310860b0b36261417c8a4d0b062b046f18b1c930b19444c189850bae263a59cc22300b60a4c37c86930dda2f4a442c6590cae1884305859b0dae2ce2380c2231b5d1abe56b869b0b16016c0b3846900fe028c16c88851b921c043578b2703a602dc35d86970dde2e1c53c827716fe2d0c2c1821f04a92e1e02d81d3016e1aec34b86ef0d6e1a3c350815900d2000c5bf858304a91abe0b380a3031a01fc234858b0d362b5c44287010d5e3724706805b05b2001c32c86570c4207841fd839f017a0d4c10d8b871bc606e45548acb055e2d0c13b860b0b362dfc53c85fb0b0605544114b8780fe370c5bdc0b70d761a5c36681428e03372406780db01b203545938a791552017c0bb856c8d5f372438081d31b861abc593470180b60b645cb858c8d5f37240f38dab01f62b2c6f581a900b60b643288de3155200d404286ad0d5e1a3c34986eb0e02096418085d30bae2342442cad70d36162c02d816708d201fc0c680a305b219641538dfb110a0b2c13b8b7f14f217ec06c858d039e074c6e18de3164d22166fd8ad70b16059c234807f031a028c00386590cae1954329862105d60a942c38023043a2eec5908daf01b62c24305859b167217ec2c18a27110a2934213809713e12c860e981d716112b5e2c5816708d201fc0c680a3000e195456b8aeb05d60a942c38023043a))) (q (q (ReplayFast.packedGroup 6 0x2a3e1fc862309a925363288956906719445a54713882e015c702470f9af62f2a379c3630c2d1b3e0a180c9018e194436785f5000d1bc60ac8a988d9f195c32c842d0c151afe0ac8ab68d5337a45e48465179d19b635b80b6885b050c06480c70763194413185f682e705cc05b414383d6050a0b9c8330605050e0f7814303ce073c063805715c22ba457f807b085a2c840b98aeb07622c1c16f86a9076603640688b3315d90ec60a181e715c207bc57f80c90caa031c0b98aeb15d20a84590842d00f6073c02b86510bee17d42be83b107660b5c1898aec8767373412a4173828607bc57f8b2115d210b40f38ae100f6073c06480c700ae194416d8173160e17dc2fa857d04aa1bcc39686bf016e0ec606c860515d905ce0a18ae905b607bc57f8b2103ce2b8403d81cf018e015c32986510caa05cc57c84eb0b7228c44a6866d06c6161c57180d7016e1ae439f871d085e0ec41d9861682e710b40f38ae100f6073c06480570ca635ec21c843d15ee10fc012801b07520edc2c78af3006610441ff870f0e221c4c39e873f0e761c2c34886bb07ba004c05b84ab01ea035c0688ac515c62a6c5778173038204ba354c583160510b60638655043a088c1528aea82871aa409c81e7018e050c2c38b0882872a3c35481390192031c328858702860b5c16d82df16522c9c59e8dc9062617d20a1c0f7039e015c0a186cf0e6a1bc42164a8f8d5204e406385871649291602b8aa48d930e7c381407180ae01c2354c15901ae079c0e78057159e1aa4586807b156e1b24367873d0e6a1a8435e8a45016e2a3c59f8aa5806201a2547c0d70176015c034802b005a2a94547809916b20af43804a4585ee2d82354c15901ae079c0e78b69148a2c443548b0b05462d8c58746a982b2035c0f381cf0192031c02b8651043e1b4435482df0e5a2c7c3798b6c948b073c5b48a4502b2035c02b8ab70d921cf43508b55155a00b40344b6982b2035c16b86d096ab015c0ac81cf156e1b3c39a86f10d921cf435080d70192031c3288b690da201a416f800300622d545b6c2570afa17da5aacb8105462d525b4c159039e035c5b1c2db0da12b3e567865b03e2079c0e48a4580ae05640e78b63156e1b2439e86a10d9e1cd4378815901ae073c06480c700ae1944368806905ae0b6c16f80030062291412b82b90afa17dc5c04b6382b2035c0f381cf018e1b4416b82db16220ae45874acf8cb607c40f381c9035205640e78057161a01ec07b8ab70d9a1cec36c819116d22b3c5b14b6989d62d860f78b649673015c59c4b538192031c328846508d22f045eb8b4b8b2e17da5a3c0570066107403542f78ca60bda216c0c70caa2f4c129842d164d1b4602b86a90e5a1bcc129800d0006373a354c0570d521b447054b4388de36e259ccde10d6d2cce15c8a9a9643194c233846b15f235ec57b4afd802602dc6f986908dfb1cb437e4a458caa2d1c6fb8b708547089c15147198e121c6215cc65505760a82151c65505720a8a4c5ca4513151f9e31086510fcd2b2e02b80d115952b5e0aa8ad2959702140358ac1873e1ac255bc0f702752ac6328865503ce2aa61728392852301f41484aa19b5603ec0e6459988e61662528c65514a12a6602b80d703a607dc09d89930dc1260e32986550346196c6d580fb039a020453b8983158a057c5714a8f81c20b0c5584a5b87422c42528c22d05d20a92522ca4515c605945344a4582ba056c537498b95fa2ccc0ac8a8c92af18142fa48c5892e136c25948358d7e02da40cc3a11bf51f1e57786f794ee2c4a377c32506751926241848109a9186637b8d7305fd0c56192836a81470c5405186510caa263c0c68a9916221bbc586805b05ae18641c98da1019207842be85f5161209642fc80db1aed186618a80a315322c4437782511bf606344c78657072a18646eb8b6d074e07843994619961a0b5c02d898f0ca61a3c1fd80c9039e07bc58488351636036c6bd8b1900fe119c6df4315814618943288655131e255c18a8a7703ce1a3c1c9834d061e0c7413188cd0be2262c462458d873a2c4a18ac0a312ae263c30c8657062a0c3c1ce831d1b922334587858d04c6192458e88c50b52233a2c6c651161a0b6c45d857d0bae17c4056431581460e84584898f0c32189431086510cb219541c981eb15c20c541a6835304e609e41aa8a6b163a15d40ac88190f8e20ac18985af10510c5632a898f0ca20e4c0f78b1b03d62b840e783a11612099c137858d062a2c2c5358167161e2d2423782dd1b65255e4c786190c4a188432886590caa2344189830f14b60e4c0f381eb12ae0d341338263163a15d452885a31489255e30c86210ca219641398355163a15d452e85af14891f9e2cd859d090217d2051c6250ca219540518d5d151e263c3f38a7703ce1a3c1c9834d063a098c4af89570be2262a3f3ca8f01462c4c1d08b090caa0d4c13c834315421f9a547c0a3054e19546e4898f15322c3c589835307f60d0c54787e716122a86570815914d52a664c781e70dae1a3c5c24693844e0a8a144c0fb034d028e328836706d20cb4192828912521a4c0518a6b16262a3e13c827716220aa45854a7783ca372a349c05700fa194432a898f014629dc1c980c9039e07ac0f781e115c22c6c58480d702b204ec36486cf0e7a1cd435086bd016e11ac23386931631) (ReplayFast.packedGroup 6 0x59a0b9c42d027a194432a82ef06960d041c98a510cae05cc3248deb0d76001c1d3820f05411aee32986550c9204f40d380f11bd606a43288393072a0e8421782dd05c6059a324c655027a19441c981430e022c3c16a8b110e1e188c3244173885a04f4328865505de0d041c9806300ae194c32b86eb1bd6069c17d80f10dee0e9c10780cd08c61aec05b807d00fe05ca35dc34100ae1aec39d86cd0f8e2b5c09d47c78682050c3e346f78ca6195409e81a701e237ac0d482fb0ca20bbc1a58393072a2944031805707420ec44c1842f017e118c03e8ded016e2b1c0178b388dd710b435bc34102862c4a216c625085a163453b878b0d532ac41ce834c8b1b036406b814314b62c22216c13d0ca618943288655085a0b4c1c983950b1a29dc6f581a70b0e0d340d4802301e20e7415286a9085d163632a813d0ca20b4c1c98143161a0b5c2c68b10885b0fec0c686b708c6194c32a842d027a069c00e8deb05f60bcc4b180cc8d6f10b44c785898ca6195409e81a701e2008c6f581a914ee015c32883930b0e0a941ca8983085e01f405b86b70d761cf439d86dd0d9a07dc09d8ae2885b0fec0a18b1116322c34216846708d2261458d442d82862c6403f8057016e162435d8e03161d0fee0a1813d0c4a194432a82e507260e7437b834c820b194c6bd8143027a015c23e842d15e600941db8dab162a2c4458b8b0d161e00cc20880d900da1a8439e86eb07f604124b1c65b01da255e07181cc8f1704f406b80d91c262a621d8c65b0ca619541d847018286231a217caeb0de22c9a1fdc58516390ec66f581a7003a03ec06680e101d6073217bcdf50d410b8e23b895682e7050c09e86530caa2c645bc8e17034d050e09e8143019e035c06c817316520634150c2f308ee0fec4b141738286035c595414385c606340a1846305c604f432886550ba20bcc1c985f70bea0e542fc8173085e098c05a898505420ec417b8b648763015c54d42a19716119c5c8417385e6174409e8173085e2de4233898516f905ce2318ab682870b8c0c6865105e611dc2fb82630ca20bcc171813d0caa050c15082d5076211dc2fa85f907260e542e8807b00ae26145b281d902e50ec60a182a105aa04f4328865506070bcc1c9839500ae2f4c375873d0dfe0c0c2fc84770be90a8617984770762050c09e82e305e611dc15086510bee15f42178b790ba201ec0c280570c422d5c4c2859d0e021e2c54f8e06955b038c04f49ef854e0bfa4a6c0e30131050e171814303190a8617582a082870b8c03d813d00ae19442e8847705e60a842fb8b710afa25340a18b59130a0b6c4f78b90929b0bcc23b86510bee18841fc859d06822e1235fc6530ca228d451685db144d02b657480ac8d531c0416d8b5885c704f4354806305c61afc2318ac48d7f1aa435f83a1160d1afe35482e314a2018c55683a10696253403d805715de2bdc16e80b70d761cec36684730d7d2bde23b847317912bbe2398b76955b1aa41fc8b02929b04f4562470f929a17d235fcaf70d7e2cba354c13d0c4a194432a82e507260e741a68aad164a0b940b38b4308d21c3c35484cb17952ab6556865505ca04f43288aee955b0e84556847516612ab632a82e5027a19441c9839d155a11cc5cf4b2b827a1944172865507260e741d08b2a955b11dc0b3865505ca04f43288393073a2d7403d805705be2ab2598c1d903a22cd2592c46312ad2c86388871d8e7e1c7258fc2e101990c6618c80cc9617013404d498582ce1944179813d0caa0e4c32b85431309255e3288956960f06141a586a49607188c1a584d095f30b943874af38ca610f2577c393073a03bc4b1cdd7019925762fc86510caa258c2eb865512ba2562574c2d905be2d62570c06305c603323cdc6210ca21e6a567c2f1085d1e6e173879a958b03bc0664ab785da0a824abc2e712ad0ae617082b88e1f194c23880ef0e1e10f2441c5d50bae25740c58882955b163c3c54aa588e210f2044c02d011120ce06b80d910662cc2217c47d0ca610f40108651085e17d2389c0d908ca1c4a54dc3031aea2f4a54cc0d901a22ab2547c0d908d61614389494d861a0e746eb483387422e2a150c655054a007c150442f8ca6162c21c42a18cb2195415082a5019a089c217470f80420332367c2a904a11ae61a5859c8b17123c066442f81c60b42216c65505da0a94013865308fa10f20a1c6510bea20cc3028b88827b04f40f181df0c46133a09ec13d01ae050c1a08b2a827b050c0f380c9018e194c547813d162e35ec4198a98827b07840f7814314a204f4216816705ba369a09ec42d02861b3c547870f068207ac0b381e7028629445a481cf00ae02dc35c873f0e3a162c329894d153635ec09e800f01ee10bc57c413d9656079c0a18a511692073c02b80b70d761cec366813c95372a3c5cf494d828629445b946c18d8202da2c5c1e103de2a3c36781e7028629445a481cf00ae162c38781eb085a059c16e80b70d761cec366894d15fe1afc59a494d82862944547858b03ce07ac216816705ba1b3c3878b49039e194c2758a9b1af62cc44a68af895372a3c0f3814314a22d240e78b2f15ee25360ac8dc48e1f03240638653129a2d0c5e08b530e1d162e2c584eb16f92a3e0f781eb151d04f6577805702b204f254cc14314a2079c463c0a3118e2c7a217c5b9085d)) (q (ReplayFast.packedGroup 6 0x11cc2054963893212f2162c2c512c52b1e2f48678958b01840f580cc958701ac55ecac1010d2ae65728df0956f181419146098c12181c3344ab181a22a7e0168068953717143344a998a2e19a254bc393065e0dca1bcc37901992a4e17281ef085929de0f78a76951f0eac1fe4a8d80a60fba544c1eb00c20a8a543c1f9010e2a062ec86de94fb0d1c3164a7985ae160c2fd85de94ef0bcc6b24a738d8e1ac2537c32506c929ae28b84be8d3304ec6b6869894d3264c37b4a63876a0fba52dc02707e129462ee8118944b0b5c2c185fb1aee09524c2c565047d260e257811a8e7f1cfc36149798452093a082c1050135258e22e809c92bb03dc09d48c785e60ec245dc2d515720a4a447cae50ded22163e386b091070e7c0344833876a0fc23f3c3b507e505ce15582d500fa1cd400181728f8f264c09d479b87760ee4316445f80960b1c22f809c8f1719fc29786788e7f2b9409d473d81aa00dc15787348e77093c39cc55900511bfe24b82ff87a612c2129c0d505ae00dc10f82af04a61bb46fe85d90dfe021417f81a9072a359a39bc1590ded1486290825282e70b540b9473580f238221d9c05b07651c4e03f87128e630b5c547469d80ba1a72150c1e105411cbe03c8aca8d7b074c35e458780ca161a396c1d316d1022603c808880db015c036406980ae01a2037c05700dd01ae02b806a831f01ec0c7425380b6094a149c07d0525064603d81908803017420043ff80ba0ffa042c079010910ae03f842a87fb01741fe440580ba1012201c05d0805095e02d825684b3016c12c413f80b204fa0a0c059028104ee02c813a885301fc214408780f2021a14ac07d05291a5639d86948e471cec39146e98e761ba2363c73b0d8d19b639e866c8e371cf438d47098e121ce2393c7090e611c96384872e8e1f1c24393470d8e121c32380c72d0e6d1b9e39a87248dc71cd437146918e7e1a4234fc73f0dcd004e34f80128d331a6400946958d2a004a348c69100251bde07b805915bd1a3e4c7868e8cf718bc33d46f1809e35f2327c62f0c9d15d631885748cf3194433c44bf8c6612fa280c6530a01140e32985028a0b194c28244ff8ca613fa205c065081501de02f80768ae718c42b9457b8c6215ea2bbc6310aed15e63188578898b18cc26244c18c66130225ec6330979130e31984c28c9b18bc32645078ca6141a051c42101451bae0568a8c8daf02b454446bf815a2a1a354c0ad14f91a960568a788d3702b45394649815a29a230cc0ad14c516860568a6a85c702b454942b98cfe19a2151c2f30e6505ce30c829282cf1724334413d82ca07e2082c45d1ab1028e31280a314ee1aa2051c2e50c4a194432a82a3069a07ac1c980a3061e3722051c2b90caa0b94328862505460d340f583930742196c310864903920b8c0518105099605cc2d08167063a194c32886a5027a19440c5888f1106222a09ec65502790416051865505ca19440f5839305ca194c3108651063a09d4082859b02ce1a6c27586a594621afc2eb8a248d372d945be8abd169e2f5416d82ad0b0622ea324c0e70c4a0d3432481eb1ba919267118e2485c71894151834d03d6375c172842d0c920b8c46346498caa0b94328862505460d340f583930ca61884324831d020a166c0b386bf0baa1a6a324c4eb05c6192215cc6bb054709e4151865505ca19441ce839303de0bd40568653110a0e5c4bc42a38dae19541728651073a0e4c0f783a106861a9403f86eb05460ae46e482a704f202b45358a6f110a29cc53180f7006e06b4069808503221ab436ac73d0da91bae13c80ad14f216e41718a968daf0d0c056827914d11b3603c80d5055e00dc04246bd81e6054c09d46498c922df235dc0ad1501041632881048d6f009c1fa46af808e353a34dc5d3145519262dc8bd684ab016c12a458d83be078c26745898c7219ba05bc6bd016d161e077842f88e60332216c0ef07f711d406643b189020332181c3090199050e18580cc827b25744af41058fce17c2056c6510caa04f4056810505de0e4c1ca834b02860c0c1d086a5085a11ec1d843038286041409e858882870c0c36b81050286001c09e830305de018c6f586550ca20e4c32b8341074e083c0668483069602b457681db1721050e1818105027a194432a82ef06960e4c1ca8a5107420ec40a1842d0906059a181c6b7020b04f432986510caa0c0c0828a77034e009421e80cb08f60e4c2c3839508590416082830386060fec217818c828702b40a180a30d3616e4357442f827a29dc1fd86510caa174417983930b0e0e544c2842d8ca6195409e81a701e237ac0d48a77015a10b437881db166910b657181d515fd0c0e1fd80ad014a02c40a1813d00ae194432a8b0d16220c0c6e482eb054a0a9c1c9821d15850c0e0a180ad014a02c409e86510caa1c041818b0e82e7120c3cd40ad827a05cc21680ad085e16265678006885f05cc21680ad027a194432a82ef06960e4c1ca8a510ca60e842c48deb034e1bdc1d881a901e211f421782dd02cd16260b9842d0d6e02b2216c13d0b1a2be43c540ad82e604f4329865507f610b40d38025087a032c231847d015a1622216c173020b0fec0a18b0d16220b5c082818c82e7050c051813d0ca6194432a842d14a20bbc1c98395069605cc419858d1bd6069c3c581a901e20e84171842f0b72) (ReplayFast.packedGroup 6 0x746a481a09607125c2584ac7958e2f7c0d78c0e958f06c40d58bdc94e7021c539811a949b171421b40038022000c5884a2d8b8615ca513c6a11bea0ff24fdc5cb0cd127c61d58b028d931b2418049e980ca01844f1c49909a1257e31c85d70cdd2566620815b1805193e4a48355018603040318061069a193c1978392929f143c0cc81c692930d5433d494380ca018c2f1859e9117172c2bd486b8aae1672432cda502811a7634e82548f470eac20683fc8f23087c3c6c2df04a91e0628c84bc8ed3010406e8076884b120420544238cfa2b1a1edc45505ff0edc21a428f81ea06bc0c8418989460f14316418789fa356a089c6370f160bcc0898187068e0e2c4ac8769129217b41c880cd127a135c0c4848d12850a360f883988313183c17f41878a2614241c585d11286253c435895e822718dc0898a4d022637dc3088a2d030e375444541878f160bcc2f687a30a5e19fc28a8b3f0a95044e6fb878b05e6174431b86110c1e18341c889fb0a22144c28a89e30f0221944f885ed144e1e343c889e9019a033c1b283670b760a3c1468187031210942118e110d2a0f6c08984b4944f144c28a88650c2237524f8ca2710d627c24fdc78b08ee14bc3c582f31bee0e44718878b05e617443c080cd0a5e19fc3c7c0ed0a951e063c0886b0f1d278e4fd886b13c50a260e48289160d21d60fa839890cb21d443588649c6312346b080cc9bef14bc30885091662164e0c28366868f14bc3c586511bee0d1c24c8633099a12f42c98d5490d718346f5483f907e38c43db810f10d538c60858115101120fe3ea883f021a2402717c6550cd138a62f186789c4f12643164e258b5e36a2711c68d0cd138861eb8e1f8aa2159a70ec5af1c3715a470cc60d0c81385e0f08bd48be30bcc2f84e158c6a18fa709c5570ae5383e2a7856696f315d42b9805316f1383604184489c1717546e84e098ba615542dd4e078b9a025c1664e0599fa341c2dc8d0e9c07153c30b4e01842e05f26fbc4990a5e133a6f9c217074d37c61ec85669933170c3344c979932325c0d68c689bdb15442b44deb884e16ea6f4c4270b81379608784b29bc700b4589c465162537862ab862c9bbf15546ebc28b0b7937560c583669b9f14bc2a54dcd894214126e5c20d0391371624b84b29b87176c6d64dbf85160d926dec65d0cae08ca6dcc62d046a0dca41ac07d05aa20d26dac07f08ce19b26d9c0e1057602726d7c1e706e2067a6d3c0eb1799114e28984530cd1367e02280769afb16cc2d789cc9aef16a42d685a5138935d62eb89d89ac301846b04d738aa215aa6b8c6270b39359e17c83969acb31c40ae8c5a9ac301942694d5f890219e26aec2a90521353e27584289a7b013c0994bd7892e13ba4c1c03d13052f5617580cc97a7106c25784de8d8b106c25786c500d52f3e07980f718b91b16362811a979b07840664bcb80b2379a5e4c221055a0a425e2c67f0cf12f063428320977b15743164bbb85aa08841548292976f11b42c083fe974738041804b8588f22e1214ec37105392e7e306866e972f0e4c1b78a96972b038404e4b918a36025c0e64b81842e14445c04b8b8a9e15a25c4c30f074d2e1e288866896ef144425e413781f6067a098c137002e04c23cec5d50ce11d0e3a1879d0d0a2dda5c2c3bd08152e062a58b7f95260e9a5bec6830cd10ad611e82b487ef184c2b543ed87da006c1fb4b7b81c602725bcc3b707dd0d7e1af8d5e96ef1d0c190879c96eb142c24d84be96e7126c2614b7187ca130a5b6c68b063a182a5b4c49909811e7e26d86428ef31a24334475986a6060a3a1c7430f3e18d43bc87590c851e0e31385750ae6014c1dc83ee8eb31d6426b878316cb14443c4c499097d1d9e1f284c48ec30f942bc47598eb21e24083807b00fe13d430a87608eb3128408385090e861e7c03d8079036a1d645b287670332365c28e850096cb01ec03e836896c3143c5b04b638296133a5b0c1990a0108ce11982350c592d662ad802896af01ec03f8b1896ab18d43214b538d160c741d34b4f8966183c3214b4b8c1a159a3b0c33b0ec11ce62ad87388e8719fc3a14b49893613fa5a1c1991663128428047998ba219e218cc30706311d0e03d807f0e8612543cc84f50f112cae33c85eb0bd22c72594c5eb01991d0e598852f0cf217a42f58b290e86124406681e70a022cac3c44b3f842208140664b3d824e12fa59cc2f905652cc6595878915d614a45984b35822a06d2599c3c9088d2cc633c847d165f0bcc2f947998a5219e42e8807f00fa16fc3cc4b2b965201ec03f8b1909e613d43c1851d092a13346aa84bc965301ec03f85090a221e0c58c8788964f0bb4113829e964b11d458ec49101992c6e2a885c09633125c27a400980b61c5c6ed8dd31c22002412a4b1780fe11a43364b1581be0332589c3af082e2c461ff82f700d92c3e0f180ed07f52c360d88084961300cc06c841d00d92c1e28a81cc960700cc20883ff05ee01aa57fc04101352be623b85f295ef14dc25084fe95e70794080819e95df173423044fb89f634f2576c0bf017a17d2540c085150207e239dc62d04521cea575c4a10a12149427f4ae981f607740dc819e8207067c0d1810309fd22ee154822111752b8e333854a8b27164c3164adf8ac218b256bc5190cd10f061e083bf0c592b3e3cd83ee9597)))) (q (q (q (ReplayFast.packedGroup 6 0x1ecc26b87bc980b144425f4be58b6216ac2da8a3c97c32c444e885d313ad2c462eb85d513952bfe47489a9022a2152563c4cb069920d62d185b10b5e273a3c6c9c71aee27023abcdd902811d5606e8afe825f010c07c8169025d1d4e24d85008e9f07a409b474b8c5a1e6c3a2c55f005108b61168d868e8308cc15246fd8a2a1a2472046d78c6e190200ec58f0f190056030801d002a1b5c20a841719a51b5e030805f1812104c60546bf8a36073229fc51709850ae628982918ca20ae20dfc0351a5502e60838b64815b13f40d040558c3a1352010c2910dfa20d200ac0ad002a055400e8411082a041c030805f0d7e05ec690802116ca14943a78b030ea5008600e8417082a34c200ac0ad00aa007435f8157020e0194030805f02f6134c6d1854116ca149471f8021002a1b5c05c8e47037e2c441f741bf820e017c56381c50e8903166b884d080ab02b4079801d020e018402f853f0d7e309c0bd81d300aa119409d8c5313d21b2c602874f0bb2311c1e9803d0e9606fc2288be480ab14fc02f80ad020e018435f817b184e031400e874103a6017c54586eb01e601543aa8de701a62f845f2475580c6017c61982d705be30ec62c860518ae1d541aa85b50ead306633e866897c302e471b453f80be02b40a986bf184d0316056805f018a14fc0aa8157188114fe00e806100be300c20a8ccc818b017c29f801d018a30f2442c1d302750316062843f015a017c29f86bb14fe02e45f0803500c2300c07986bf1846074c44281be818b02b40838021002a2d941f740b99c8e031405c845909261a2469686688a7f019468b403b81e604ea00ec01d0a7e00ea602c021002a2fbe2258d4d17c72dd41f74b1783b604ea57ac51909892ad617c839a8d7f150c6b0453f956a14fc35f4ab580ca391c5f7488384e615d235fc06500be1afc6ac453f80ca1b5c441411b883a2ec200ec03b00ca00746778065083e33b2060c4ab0235007606081d300c201940ea8cd115ea00ec056815f00be1afc0838d570a7e00740bd8d25039a1d12441cbb1083a2f0a22fc2d9162d030601d80ad02be035c01780c107b7220c37040c1807602b40af80d703f2007603280ad007600740d880c11c8e321c20e8c888183019455a805f0d7e355c6b0401d835606a406080b9003a005404d845908a20f6c57581a087b70194673841b19d100ee032805f015a30fc01d8c4c837f06c406980868077017c0328021002a00ec25584af188a0fbc0df83db0a26117a1edc05f00ca0184060801d07b63064269873f8a4a068222fce3908bd06fe01d84ab00420054032805f095e31141f78e390a3606fc22f81070399117e02f8065150a1afc3348d2100ca017c2a28c4e837f008400a845907dd00ee02f806500c230140ab810701820074721873f17c600ec60c81a1037e06ec0bd87890e9d00ee02f806500c230140ab8e430e7e2f8c54286bf0172005401d809b01320f6c22d85cd00ca018461b84d287b7017c0328061180a055c0838c2502f606ac3a2403b80be01940308c0502ae03cc0eb813b0d961b6c6ff873f17c6041c06281a90236064401e803b188a30ac1ed8c4b09d6313c22f817b0e9e30e628c878888bf02e422f805f00ca2a1435f81c3186f1514334473f80be01940308c0501e630dc60c81d70e7e38f261bc03500be01940308c0501e6030400e81a1034e06a408d86c30d8e2b94358813b014a0dc40428c39186d390e03280610a4a134a71ec035035e046a71ac6c70db134b601080150a2238f2695c1b1150d29ce01a80d314e534a631384c298730aac1568c3904e630aa692c65f018a02e422e8e430925348e03280630b391c962e18e12874b0e9433446c18d821c9429140ad815a348628e8d609893036416b866d17961a84000806897df2fbc690841f1a452fbe20d8e34815b2fbc6248d29082210540568e450a7e3492056cc49015a34a2693c23d067902b620884151a4e34b40564d278dae2ed2056c415082e104405686691c8e349a694cc491a5234b405680650a7e392c5df8d2b083a392469047a185b61e82725cc49083e106c694853f1a5a02b40328d23178639263348e47818a02e422b8bdf092534a60328d289a5b019472385411a5334a420f8d2c9c8f105c20a85411a6139160108015097638f628983ee989335846d180c50172019402f8e3d09263914624841308322a147238c44989339146248da30dae02e406284931c8f2f7c6ab4c518a4a3532624c06500be31442068c489c8b02e406284931b4614fc2a0805f15160194626866918ae2f7c2078c469c8700545bd8e418b8e19a271ec06500be38f47208e371899390671e806500be38fc622841918a138fe02f840d0826312271ecd611b46115c36b8d569b4701940308da29c770d640964c35855a30d236bc021002a18cc31883f28d9f1b3c35240a381461b5a71cc021002a0fcc2e483ee987b310c2078c3c9c6f311c2078c569c6b10746954e338a2e258a658c61106752fbe7198bee995f145c2624bef80be01945f78cb1083e32ba719ce33082e105465a4e3380be38cc2098bf69c67017c5f94e318aae15d26fbc62709a137560e986d09b4b145c3c44d179a2e107c20a8d189a2f345c20b8d1c94e706c45394b718932145c5b84c0f8c6a19ba5efc021002a17142e183f097bb0ebc2144b118182) (ReplayFast.packedGroup 6 0x3e8e246848501993e862aa85bc861b1a2c18683a69f3f082c7ca4f9d8c5a1d162ae87449f1708f47c54f9987be130a7c9c1071f313bd677a87888a6f17547c9408d9e6606642508b430a1e35fc282853b0a6e0e1c00c801f004e10dc04680cc9f3708f47bec33d0672041c3098f7d09853e661e484c49f2f234476c89289f2b0d645a94ebd985608f44874d39847a349c75e8d389f2716bc7c64f918cfa178c6768a930c153e3e38d86ac9f1b37b42ff82a91eed008616a80209f1735cc257833c9a9317146a44a9b8cfa2a6a799c0231e653e2628e86729f0f06140e34f858bae33ea5cfcb9f0b793e0e2138eba878f0f040c484a30f3615741e34f81821e0cf27bfcd330b723c427bec3c90ad53dee2ea8f769cef39dc0e34cb1996219ca6dcc6551b7235fa7bcc42116353dde2a885bc876301941d84f7587ae2c0a7b9c3d91c3d3dc60e381c91edf01240994f6d96f62c3c0e44f6b8baa36c27b4c4a30c593d9e36d87109ecb04cc06f4f6381be3d8602681ca9ebf0be42ff4eb9884e3ae27aec5d70bfd3d6e087833a9eb31754788426584ca166a7abc65f074d3d56250862c9ea711ec21b4ea98a3a3aa27a8c3531b313d3e26d8b4e9e9b170c7184f4b8b8615ea7a4c10f0ffd037e0e381cb01be02727a3c4971a7d3d162ea85fc9e87006401383ee9e83011c13f4f3f892a378279ec6430c1e12c26f0c6311bc13cee125857a8127146c2e4801b01260fa45524749802a1d2279cc08108913cde2aa85d30b793cd649285b511d93cce0ca8d7e9e630cd419b8028954b2a942304f2f85c20a7a60cc6310b863062796c3b7086d3cae21384429e5316d43224f278a32049c2624ee1824e3b82792c2630aae166a5bec5c316f93c8e2138f189e4314644b14f1f820e38f278ec6310b92352278dc61306713c662ea85bb0c1a19c278bc2f91d993c562578644846b08d414f4f13847215da788c2f90c013c3e1978d7e9e1b155c2bb4ef78caa3bdc0144f0b855e0cf2784c3b70875290652085af0b6a270a520ca410b66274a783c66709793c162e485729e0708f46238b749e03171c7174eff8ab615ca77ec26f0b3d3bee2af862c9aff35fc1b94ef98a2e0f944b14ef7866a1d2a77ac1071dd53bce32a832f1ae13bc602883f09ddf156c12185749ddb126c28584bc9dd732c43214ee98ab609142ba4ee7876e334a772c053009e130a771c3d916051c0638087169dc3082c0e643f787ee0ce276fc3d90961352632a8d489dbb014c1f94edb8c6e190a2c4c5db0b113b6611e8d38969f043c5a74ed7892e045474ec3d9096939f674e8e7c9dab08f46f64ed3821a1f7a768c47108713b3e1ec86149d9b0e6c76682b696b315ec2ba83e916b13b360d8833c9d970cbc1a64e9d89163a72739c10f0f65023604681c91ce6072a764c23d1c6d3b1e19089269d8b07c41cd4143863e050a761c5b31c3d3b067338cd29d7f085c2a54ebd895e35ca75dc3d91636111c1568c2a99a3143c6684eb98aaa176c2dd4eb78ba22db275ac61d0cd13ace0cc8e2f0c3a14026f3cde7053d3ac604184469d5f012c04d4ead86260b2a755c2f505953aa63cc85ba9d4f0c4c74b4ea587b23a8e08a86149d432d544944e9f84720ce20cec4a9033a140274ece991d37128426646158c2a12d274cc3bd08f210da74bc24905953a562e88dd0887b02fc21e4e8b8a2e3a2a749c5af0b6623ba748c0f9099d3a3e2d785b113a93a3607d812c9d170f9425e477f802a1dfa744c2eb03ce0e4a743c1070ddd3a16012801b02653a0e26e86429d0306140e4479f8c6a1e7a73fc4a3005139f66bd84cd09462a9273dc287163539e608788c49cef041c19d4e7586260b42101c0ed04060332739c209026539c631a84d70c8539be2d785fc9cdb04543774e67878a399a6f3c2e11bcd08d611a82270ae939ae2d486409cd3079408081a09ccf0edc2b94e6587ae2752731c14b09a5398665886409cbf189c2664e5d8a9e168c2b34e5b892e12d272cca130bae282a72bc5d50bb6273272ac5d50bb628323dfc115021e1efa729c4a50c592df63178b7c9ca3174c5084b119622274a727c0c30051393608a84b29c9709342bc4e498b5e3852722c6130675390e4488115143139062eb8dac9c7f07740664e3d84720cf271cc115067538de08a833c9c5309242bd4e2790b616bc42c44b7822a12da3bac0150ee938762d88e209bcf0bb43054dcf95e6133a6d3c4b30c2b185419d4d8785da17d2144c51505112a060698a808e6b035439a4d7d8b4a1b5a0dfc0d3037d04f606b813c82e703540b94d7781ea38f26b8c6331c4d35862d28d7c9a630b946d34d2d8cfe373a586c03516190a8607682a08e5f00b43974ce78a1e339a695c1e9015934962d18b8a9687143c5a142c581c60b1235ec0590d79022606880889a43194c32a8d1783ce068a676c67d1c5113ee0f484fa990f321c676809c99df10e421b849b076e130a676c01900360a7c065843699d3163c0014ce78332140a669c471086d33460cc85010c560dca644c07b00fa0c52643c0bd017e0a7c013843698af120c17680cc989f15542e04c4b847a3872623c107067931162d78644987f03640014c3d8c560d3261bc3ab08011a7623e82ed0be5000e001869c9867013c09a4a398b5e16a451c4c2b87b235ca612c1150f9e135c3ee4c238f6a)) (q (ReplayFast.packedGroup 6 0x4125c0c68d170130960868c249faf2e3c12c4fd5808a364a785cf0b07353f4e1248e30870b010c03b426184c2166a1c1c67f0f160e141c184771b3603327e8c5c31f213f3e02883ee9f9b03b43994fcb84323f127e4c3251f8f042c19d4b298bd22ca27e2c385070603321a3c511068d32ae0a5817e988332ac62081551999028e24580a29f8705342688d6b099d3f060a6834c9f733b647294145828a0d3279dc5c307d23cea051c5c30c62028c1248fb89c9f037404e4e258ab20f8c2b940c38af615d42ac83ee8147170c06180a30e4a0f8c2ab8fbf1dde348c6a440c381463efc28c8e250b863bbc344860b0912030c2b986270ab2130c2fb81231c9d030e71285c30d12122430580a31f7e3bbc1f185f7018635227dfc5c31f630fac79d4fad8ab6090c12d8331046d389618f85c31f620c741858e251c56028c28c86310ef20e8417d4e258af615cc13382731f59028e2e180a30e4a3894344860b09123e2a712c5c3014615cc314857b1f620c74185826704e638927decdff0d45028e2e186890146182c2448a631f153eee1098b068147170c3188fbb0ade09d41338b7901461de27ddc5c30c623ee62ba86210ef13ede0a584d09f6b097c2fb4a638b8638c42ab82630b3a092c5314fb383de0e4a7d8c5c30c623e9a7d7c0e905053eb63148e249f5707340e480fb1a793ea6028813296630cbc6cc46a985160c5230cc5251661094635482510c313e9e32a87789b930f8c24e84c299830aa453746cf8b8615d234dc6a90d9e1a6a466c19711992a863348aa103911a96029857284a3372412882ab0d490ac614582b085f7072417d81cc993b0edc0144c91998232745f98159192133066138c0902be3302613c15302aa309a6e3cf6d11311b3e6e386ce852716e41494f97878610d27c6c14f06993e2e17985f69ad711fc20549e98a1e12a40cb89e91ea614124f4c50f13d2140421b81971ad53e1676c862c9eff0c946df4f79817a02ec1c94f6d91b60a2c4934ed986623b62799c0bd017e17da77ac4a113d13b6619980289d8b1a243bc8eb39b42182a624c05b189138961a681eb0725387625283330c59352628c8d3b0052048c25f47798a2a1de269cc14b16c6134c251840a989707841c94aef8a362bba4f4c50f09fd234659f80cd01160a22466c4a90a011356298814f09a922e604582cc86f30ddc1bc48b58a2a388a406c4a7086d14de1ba848b0a6e18cc19784991b7227a46a447a78b5e3b5229bc38b0a6e1e9c46688d11c4a2f0446747a7803e0e2c29b87a7101a135c4e9838b0b5e312c456cda9125120365098e25142d1e9e29b8bc10f4e34e229bc01f0716387429b880d09ae22b41c584d70b5e36a4458480d916a389445c453787163acc40685371f16135c4794eb387163acc50d8da90b6626ba759c5af0a6e3b544854e1d9c3a3acc5e08f789d672f0445b4e1d9d6615445e08f6d1c3a24ac11e856b07ae276270ec38b1c3a3c442ea89dc9d670e2c5e08ec49a730e2469c4e499b1e1f7a406c4d71f1623ba3fdc7d109ba23923e2c7c509ae136c3e147c5915213743e2473b8e76135c26d87fa8e7726b426e880c8877113c334401f865e007c21d86330e7535260c98d39870e3e8a21dc43b003e34e428a8ef49a7310ec00f838b1a72249472489289a7314543c485511e6618cc28a86550256126425e89e907921d2c2b3891f8b4a16bc48f443b865e10ea67bc1990a0910ee00f863308761cee3448d490a2a19545b28499025612f43cd83f088773acc00f86330a2a19545e0832f1e662d9424c8b431ae204ac25e8db913d21e6c77b856103261cec2f88233070e3e8c21d8cf7119e249c52c8a5d149e08f47c24cf799ee3b6469c823d117e235c79188d29db324ac48788fb1e4624ba67dc8c9047a248267cc25b069933de67b8cf90b7233ea759c515068e007a69cc8b3047a23ea581c4891639235649585b111e118fe1418d9f04f902362d38a52803f0cbc1c5808d003e2d547cb401f871618fc04688d51a72007c7598b5516060f5c4584eb396aa230269cc08d071623547598b0307ae34e45aa88f29d67023431f838b003e2d5476c891091ab0e2c0468fa7011a3b645aa890a803f3acc00f463f811a3dfc7c6863f16aa235231fced9125a18d4749863e9f4f2d5445c4f7f811a3dfc7c6cc4501193dfe08986429eeb17443c5408d865e0232771c3d91f513af62978cec9d2b0834696408d811a2f045a18e951d7a28bc24b8fa69d7b02345e08e9516863af47718f7513453af645f8ebd13d53a560468bc1142a27945a189fd084e110c1ea89b09ccb3a543c54b438a4a2d0a046cbc106ea0232673c8d3047a24aa046c38b011a3b146738a2f1cca2c0a673c48b071602347628ce71ef3234c70e88ae99cf3db47bc84970962339c1eb8f5913b13de65198e1d13793db64c88e1d12e13b1645b8a1d142a122c50c89b10b6217547c6401f8a2a06646bf801906e60bac00f8f6d16853ace2e2868903323acc00f8d7e9d6714540cc8eb306e6362c293852b17a9339e46b89950a2a297c17c8ce7146e12cc0838ec5030a13d47bf823d125d339e0cc8373050e0bac7d5852b1ef2339a1adc35b074d3eae0cc8d7f1b16007c06684310a4e339a7d4c3d713453e961ec8fa49f4f285476f89f49f4b0f5c4cc4b2b8cfe2caa762cec5038d) (ReplayFast.packedGroup 6 0x6ac63d41a7835e335a0b9c03100d500de0f8868d072a144431980810e1a07fc5b2854b06ee0d6c4c584e7006e048c0e4866905fe05cc1ed839d098e117a0b9c1f10102072427381f10d1a152c23a805101a60e541ce8269034e117c27082a70b8e0afc22981fd0162074c2d08173005a1cd20b9cbff180e05cc60645a185e617d2229c2bf054e117c06986df0bb2114c04282d505ae00b461744e18ae2115c52d900c88a71b94383845f01a627ba01bc70d16ca0ddc1ad84e703e2262c28881ff072a18cc27082a71c46173401b845307b504de3718704806f034c01b80850d5a1acc34b86e303fa073c05881d103a638ec07d813706c22f242d0816506e233222d0cdaf17fd139e4ac816502b23332270c4e106b60ddc288868d03e2152c386863309cd13861ad837703fe1c341ca845f09c207c43868b6506ee0d6c4c5815100a21a342888633025a008c80685710cd1117e22f816502b2332a22fc45f1801139e0f8898b08ea338a270c4c707b70f6c0b28cc4898f034c366873d0d6602c437181fc88bf056c61d43db985a056c5fe435b86b60ddc1ed8b6488a701442b88d2087b712e4268435d805a02120d3c1e90a520dec0d3435b86b6034c0ff8395040200b41ed435b8a221a340f88b650a9614942988d55076a01941ad839503fe034c10086df0bb21b84391899306ee12e438680810c6612ac1ae81c908a6138422f80f1024203f444286490c5a155c60585b30f6d117e0f8808103920ed4032805101a600a422f81d309cd117e1da806500a200a423a8649098e08a45fe8ce308bd139e09d800101ee02142d084c70452304c1568c1088a7302460e81d312b90d7602880fb06b90d6e1ca81ff01a60804370872313260e7c1bb81f10d1a14445b2854b097201443868633095640a41ad8065076a3554298852509be30240e9813b01e203dc7f2835d9dee069a1adc37703e21c347f1835b01a60e540ff82010dc20e7c81484530e461b741bb81f10d1a14445b2854b08ea1c3404080790c6612ac3d98123039207a46d58ce309be1d1c5aa873f1876200416c867718b10d6e069839503fe0804370872306ee07c4346851116ca152c23a870d0c6612ac27386eb06ba1ffc671835a86bb0604093835d10b51cfe6048c4d18a6074c232866c88a7144434681f118a2152a1bbc5110d1a07c45b2854b0102114c0f680f900a205ac292812d06ee0722229c68d0a22152c0f6806108a5117e01b86cd186a0212229c68d0a22152c1d382e508590dde1ba8dc085ff114c23d84fd05fd07fe5b2870d035206b42d08c1703e21a341ca85110c66152c23a81ef19c632f4717837706f60e9c0ff80fb0e7d07fe1a18e4703de034c5fc8e3b00b2074c0ff86e10dba0e7c54f845708ea30545928ee70bea306c22f8c20997b144434681f10a9606a43a78633182e034c38681ad0b4211d46718395074e0d0c71d8bf903a607fc370899302812fe665e8bf9083e32fa71dd027183a056465e4d2187e2009471d45a19a421682671c66908ae18240778492982f1a340f88b6500a206b4069870d072a12ac8198e8d182e0e9c1a18ce317f232f4814902f0d4d338e0f8868d182e0e9c5b28051035203ec71d4c17872a034c3868b6500a23a34288868d03e2152c23a81ad035203bc60b90290d4e40b41ce903119c540b607d812d073a06041728ac49d1b06a40a88e8d2059305e288868d03e2152c23a80ef05ca0e7460b80fb158a0604096503383e22d9402881a90e1a0e542558139206603ec7f1812ca067074c09c8051035a034c8168fe503fe1b8439184dea06312ac817c6e709bd40b60d681a902a204b407c90271fc940ae1d7846507fd40a6016806aa04f05940ad8bf89fcb034c60e8cbd005a074c0ac8fe503fd409605d80c90925408e04187c8a037005c80d470d81d21c32810c07d00f631e280fcdff0dbd40762b7900ca03700941f841738b7205ca3c8c4590ea91c360f885110d1a1abc1ac854b074e11d402f83090a62033235ac70d0d691c9e2e585728b6f010c09943b38b061e4437a87270b6d002e0058011076540661e285050a0215dc380c3b71ea5177e38085de96db170c5b650178cbe0b2a80ac5c70595404e28485290a010e0e10b8382a023052c0c046c981b21b2403646b780a61adc127500f8aba3b646cc500d80a6093a805c30b063e09b406690098bca166a2aec55d080e16721e2c6270a0214141e28f52a00f18ac26750058a4606446ff872aa0070c74800c34f1fff098c13e4ffd9a7612f27fdc28714dd3cce18e868b1e9a182c2bd84770bee3ccc178827d04fe0d6402380769ff312942684fdd8aa23f742b44c3f85ae30fa7fbcb0f1feb11cc26644c7898e08ca7dec02f01ea06ac06b81911f7a01aa7f9c1db00751b2e23587a2823b1b2c36d811c9fe311941d783fc9fdf03d40e881909587106c2208ac29fdb075409e4feb820234aa362c02f0d891d4e2858752998b05646624fe981b201b259ec5191679349611e8d249fcf0c941b34fe589da01aa7f1c3590301054e0aa815318513f86314834c9fbf142c27f4fdd9eee08e414382ca9fb7171c34583170c153f662e58d290af12bbe04b8aee99ef143c67b4c198ca23062714c5cb1c511d862e48760961b034c58646198a121862466c50f11993ba62e58ee88f8f055c3e3410581c6))) (q (q (ReplayFast.packedGroup 6 0x32ae1548300992f0d046344c8d88963b9a640c47900ca160c5ea8c6504461e845128dfd05521a846308e99089631ac5848bdb18f709dc6344c59868631a2629cd650da131461348c68989b31c42098c7498770b0c7164c3581160732617c499099d069e0d38c96984b05740b181651919308e4bb884f022a2382610c7bf102530765ec8bc30b1e2d9a60dc05307e93036024813496d7014409a4b5f96be160c2c28bc696bf2dac2c08b5e90db04445324841809a2eca3dcc7b910da043c42047bf8f7e3b4c4244c0181d20e125ffc4af081a1fd25bccb7907d92ec62aa8dea9727098c1414b8f8a3607225acc08305162ce25a8c51505212cb60968b6496530aa46334aff98c215946354af1835a07e2570c4a10a0d2b5e2e48b589583098c18985c704fa09fc1a9876905a12afe28b83e51a521d82559c5cb07d6392a4abc2cf01c2026a48fc55b048a1d82084c32902120cea2b6c2bb0ad9022656080888aa7154c484491381ca367a3a8c91f122616a448b474d89d6243a2a9c3d911f50f36570859a827f03cc09f41179bea1c82088c111022e255c2578553021e1d3426b875117fe0f3440047518222045c4ab84af0aa6043c6d4874c85ef01bc17b8ff08e9b18bc318881d1c3e20aa2c6c45101c611c42494553983a094e26b84db0f9d04465ff8957022e18cc1e68111102618bc3198da9102104460888957022e041c0ab816304a61da453f834314cd094e33281cd17522a4413c827704e22c045c98b51157e094c5b343cd8cca1e2c69682f30b1a3f3212bc2130a9504464ab863302222acc60684dd04ae042c42942578c662392088c9570c6618bc56b8111184a1f42088c957022e2b5c5788633022a1fd413187510e9a303408481110c6220fc70d823b0afa2d9c12b86ed0d22154c1e6856695e3255c56b8115181a045c31981150dae202a56bc6330c5e308a559c62f09b6043c086884692af0d4c4ab4a6d88362ee20dfc1d5037d255e08b8ba890b3038c22c8b0a895b085c7ca44238a62152a1cec11510b50826594878a83ff14f4211414986a632aa08bc107022e052403a80ed0eb105262568209020e07fc0a4858d185d082630e885883ff2ffc32e86631836033208bc4ad17fe1974331861d022e12441fc84d1099a14c4592830b1512182a08bc1ff041212b408386310c66045c25787f5135223940b081630b4a042c4d58853073a2c1c3b48a6c873b12245ff865d0cc616345c78957167d045e0ff8209095a18c4319848b07da2ec45cc811709b605844d48b2d0b4a2acc4d5411783fe18cc31884ad09160fb45cc820917fe041c332865d0c5e1f3c3fb87f50b4a045408b87f918460e74541806f0d422b94559854b165a132c35e8af095672ffc30d865d0cc616345c7900b0c150e76332861b0ed209c40e581cd0b3607745c742098c6218cc26b8c3a83ff12b45ff86310cba18cc33182090826107c20c839d0912124424583ed17622a0c03b876900362b2c0ff858d171e255c06641ff9566041c58381fe873b0e740838ad700e62bfc5d98c21180230be1a9817c984305dc5cc4c0182de2e625d9c6310c661f9a57fc61d09a205bc5ce4ad797fe19743318c0115062a142398d55019a179c4abc30b0c150e76318863300ea2a0c24783ec83ff122c332865d0c5e152c59685250362356c43381ff17650826083862f0c6626c44788115021e216c3ff839d0cca08244ab439d8c3a0e7442cc4751fe90e765ff865d0cc6216460d839c90b318745b144ad820e18bc610885915ae12b4478811515fe216a1cec203019a07a41ce4aff8c5e199432e820d0a960e7428e8525030a36444de44ad90b22b5c2568c21020e1994318865d0c5e2bfc48c811510fe08342a5839d0a3a14940c28d9114412bfe56b81070cca197431785b112560454448820d0a960e7428e8525030a13c45194ad78c6218bc3198c2e90b318c43198859186a16cc2da8a0490b330840a881070c6218cc25684d710b22bfc56b820d0a3a14941ce89b5030a13c242cc1070cca197474985af022a2164106854b073a1474292818509e226ea610c6311842313426b84db0ffa16bc3fb4c4d8c6218cc61a8c3b89ba16cc4044c358c6218cc616c9a90b5e26ba610c6310c5e18cc6108c2d185f281c50c85b1136130b60878c1c984318c4317881d105a16c43ff4c1d8c5e1f7426c88f098370c2c179860a982f053c267458d8c3a163260ac7dd047a2072608c1ef099d30363178633121220440858870981321c40878846980f281c50c85a3141d300630e8149099e078c0bd4bff8c3a018403284d097fb0c2c12f828297f320940878920971f179c7e64ad78cca18c432e86330fee2bfc54fc20d0a95296e07d8d2a93df022c168498b85ea3f724aec63315ad1d3e3a784fe92b308f470d488585320dca3dbc5d10bf91ece00c8a5a8e8f092439fc5cb0ae91cf67dc80288e6b12847cb470d864e0cea16dc2dd05b60b5468040b780ae036416a80b68e0f12647db47058c66194c28586688dd714647fe46e58082393a366c04b16f5192624c8b6289cf2d9428884e180a212f2263c5d50b790dde2e58fd283fb120c2d041a786ee069c0fe445f8b9215ea229c51909850f6e1768fcc873b19940e34377836207f21adcb8f186d0bfe2368ce8857f16bc70f41ff911a109c43b41fd9902) (ReplayFast.packedGroup 6 0x15741118ed904960a040238576844718d44df8d99102e137468e421f8c6a16d44df41418b9a0b42075c0eb0282178c3db811282830bcc57c863707221e1c248820881d718dc07581130bc617ac2f4878707222c72075c6370b6a26dc2da85af0c220e2c4dc8937136a0ddc6df88aa819f009400d812c818f031c086810f1089031e437810b120d02ee05d8869021623fa05dc10d021e20f205acc41016a323c0b18c02816b05740ab8bec816324742d4892481571954328898f072501be2e5857880db0f242108aee8063198432f894d08c100ae1798bcc803b1154784401181b608fa005c2e7156d00263c68d61106a2762002c4551c55000e004825918d2001462c8c5b003a2f6c0058c5f02b2000c067801118c229143508ae501620502008c00505ae09cc633400b800603ac004cc67000a0b5c2024005800a002463180b318b2316c00180cf003a314c5ed40098166316462d8003019e00745ed8c5118c203b462f815919910016202800918b2316c00180110016074c002400b8016319c62c8c5b003a31245ed401198b2316c00180cf003a2f6c05586d08017316462d8003019e00745ed80eb1baa317a004c01d17b631646b2400581da317a001c005000631b40328473005601ba002cc77000631b42398005003a2f6c015822318e90016234800518e6000c636806514ed00160018c6d00ca00ac237846718ee31bc17988bc8007000c0598004800700745ed8011179e00c463182d7197e000c63a4005801201840058465000a31ba005c0110062318c16b8bcf0015001600e8bdb005622f466280110062318c16b801d17b62f3c17f8c7718ea0bb42c28c650f421bd46fe87190d4210040028fe880130fe4008803118c60b5c00e8bdb179e01b42be800918ee31d4001846b18e629dc6fb8d22801300440188c6305ae2f3c004406d802200c463182d7179e01b463b800988da0022036cc5b002200c4631801d17b62f3c0158c750b0a105c3a18c3f0e6231cc290806d18ca1e846fe86a11aca01c2036c77707b500c601882e918ca0bc463b8011179e00745ed8c750bf6314463088bb00da16e43818c6f073e32345848c6a8063018c01588bd18de02d40188c6c816b018c015842e8063018c015803107f631ca018c06318ea004400e8bdb0056033423b8c770b020b64389803118d101b616a8caa80630d0c0ed8c5a8023319c63a8259002200ac2c1858518ee31b417383b0802300745ed80bb00c2018c032801118c631b420b8c6904e6318410f803100da1a846fa8dfd04aa02d420140bb84b20a4c63b802b01760b9406640bb85be00745ed802b0196118c05d80c70007105c00140bb803a2f6c7eb80ba852700ac2ca423f85b2384200ec69d18f608fc63b805f01d200ac00e8473019a31841498c75179e087c51282a906b508fe02f80e90056231c00ec0e900be00ac00e82a318ed01be17980cc803b31ec63083b3003900466b28c5b179e319c015823f0b0e31b420b80a9014a029c0378c73085a018c631858500221c5c1ff406f9aca316c5e78c67005608fc2c38c6d082e02a403780bb0806018c2c28c6280df105c38a87191ada1aac58b800100dd08fe5e7823e817700ac0678bcf18ce02ec63b8587019a31b4238867d075e31ba33ec417176d165607780ba8a43317c5ed8159015202cc05a852100c61b44631452180561484173842c8a43319c62f8bdb0e5a101664b8c6286b70bac63240098b1e0022005ccbf00130024005840485270ecc63142598e12318a11fc2e518cd05be2ca862c818f161c636401d98c6087c636801d0dea1c64236858f189a100a05dc2e70e6501ae06b816500d5016e16e8292805700ac6338a790cfa2f6a015c05b01761cdc63182d718ea29e45ed80c70d5e01dc6cf8aff0032006c0158c61043e05bc12a86ed0d3e08fc15382a9053e31920b7c57d0b0a3544636405b8e6e318c53c8bdb18ea31ec630821f05ea09f41ad8c5f01b60b5c02d81cf02a205bc62d852103ce07bc62e8c7300f638443ab825908ce09546368c6f0afa2e12290c73718c60b5c2904a7998ea29e406b81e118bd29e66408c71083e01c43508ae514f1096605a873718c6161412c47379652320439b4bcf81b6036462f835b17b529e60e781eb03ce316c5e7813a8e6f31446308a7907662f6c01880d900d21a8457281e103d6079c62f873718b532066388d6502ca077c62f4b2987662f6a53cc70918cd1cde39b8c5c8e1309b4634422380ca03345ea82d305de0b946328c6318ce088c665825501b21bd43848a790b723204637442b875a10aa212c2f1090217ca1adc35b076709c4634435b98e20ecc072805f08ee0d6c70b8c6486b7318c63a842518da161466b8c6b08320d6c3d0442598c60ecc6668c65044631d466b80e5197a367c03b8c6115fe006c01584250afa1e84376869f18d208fc13c8b2887670ecc66bccbd0d5d0ece63a8c6318ee31ac66b8c71083231ec1d94cd798ea17ec34e43b398c22bfc1d94ccd8902039402f8e16999716142c18c6d118e31da234cc7708da11bc2348c6d18e631bc2928d7a999300c443280688023003c008813b1bb2095238bc7150e2e35b46e9813b001a0952662c41518e132fe2c28c74997b05dc634469d98ce19f613c8c6889ef0bb423e85f70d3a10dc21c867d004e13dc1528f01053d)) (q (ReplayFast.packedGroup 6 0x25942d8893e948329045218e8f14b1300e32e83a697db1a342a54be78106000a5f2c3f307de2f762e48e3097b701e403f8c7c89f313e423d8f968c4713446fb86230c561cf25e7cd3b09852f361ec84488e7b3da439e44c1924e13025c5c6530c5a12a62548b8a9747083428a81c69717129c0144b879ac6166a5c2c5a51c3d2a663198a9896ff39f447f4a6994d2358a5a4c23d0bb92cf625084ce8f77031c3dd81150fb52c8646488d30b46230a389c02f01ae057c03447098e261c223c3c78716423fc2594c68d1f960e9a58ec1850a0a1d4c23d8cee962f3a2c31387609613126425e87070c920ed46b54aff89321e243838927076a12f2485c24906263d2c42c82d090e714c460b415b82b62f9a3dfc7bf184221cc085890a95e33a1c5b24ab78262139c0964a79804a006c09a4a699ad637da531ca690dc129166ad8f9709a1236676c8dee909701ec27584670d81201e120824700511f4e6c28b6a817702ec40381150fa51f2e46c884b0f952366085810d11b128ee24c8b76946b00ac6964a3194623024086810b121128c640887bd022a1f72515c6290b3528962ee893e91ab3a4c46a4a23864a3d6a4fdcca102a6330a396ccdf19aa336c65c872d1825212e4fd884b021e1ec24fdc11502161f824f4c2390bb9263e0d5839892bb09247a549439aaa37da3a0c61f0c4a18ac3a049298a7a357a1a2c629068a166a493c121025200a2434c1d110d100ae076802a8a7f074429f44038066100a05bc07d016d01c606c8070924b170c79948c78046231a29bc5630a6d007e2b1801e8f0f11945ee45978d1a1e1a12bc68d04ad0b7e34582de884b165c212400b81de002a48ec5171f3109466fd825083fb19dc0fe491584564072488c0d12051243623e8d8682af055c7f9490583563fba290c67f0a4123fe2858b4884f706e413d48f980f24082273c49909cd23b60f28dc091bf194431085f10b3a12042d0405f80be3f523e3c0f30f8d231e00b89e89183250c7c848bb82ae309a34dc6550d3522b63298f549157172c753489786623bea147c28f1c6a35da0d0c4991b1e3f7c0d0486f809e364a434c0d315e11e460ba8c0086bb0aac1ae43b9808e1abc3c884591c5a09241f883ed07722cf2422c1e717a9210e27e8d688fb303545d180848f4304ac09187448f1f190430686110ace0cec1e4810709811d8e2d289ca8eaf1744792474f8b8e2572107c31b041e0e9a381c7031fb51cde3188c98816302c43d046ff8d1a2dfa278c18b09e102c63a780b08d0b041c7c340b18dfe1cdc3428927124a1a3446f878f05f2225c3b18925016216bc3ab478f8e6e1a341cb88de8ec719fc45647379086237c39b87630fb2210c46f878f108a24a470a84dd11d9211637f86871e6a249a12bc51504ad210e37f8843108a3b1c49280b10b5e24541bb8ab5112d21163c78929064236a449348438ec61f640f881f50a961454421483d8bae17f23b1c78f0dfe24944948e41123a1d8c17f480b8b9a38ba3dbc63113f500ae23b802a8f1f252449386ff124a19e42e88f350bf91d5e1bb89148dff1edc37f8949124d1bfe3ab87b70d121d8c37f878f0a96078410447b79016249c3db87d911da1d5c75084d70c922412405c7b705261f623dcc5c71c451ede4768bc1124e137475047a19782249a3caca630e491bfe47685110a26142448288f9121a135c37f478d830a18623c3c5111d7d095631982548eaf2f04493874f8a3a14bc6cb89288e6f1a1c49347338b960c3c74b47318f1e124a38bc23d17151c4e3898a530bb62962389c5d50bae293a384ca5714be174c52e470581060ada381c47716a603b401546f58a2e12f2376c1991afd1b4624c8789097a01441f883b50686134235ac03907ba1ad404346c59e3615a234fc5db1f411a7624d8f7c8d0716c42d789dc890719dc2418f8a8bd7074c0fc45e982c2260a29fc15f1f79148e06785611b1a006409645218a6617b433c44698046009c7a18ad707e5118e3dc8463021a04543eb44639016042c48140a989be1c843918df50dc20ff405980a903f110be23583fd085b045c26f440588ce148a201c41b1fda13b403543ff81ea1b121fdc4671a9d0f6e0e48049038d0ece027804b03950ec612d8d9887270a2c79b435f81fe39fa1adc52d08e6134a17fc3530296098c0468d43069a1344312861f0c52101c7c2821700e60602174c3d508910b7e2e3870485af1d3c6e642a381f6068213dc0fb03ba0682111c049013502361318d9902962cc431586250c3e18a426784d11ef211fc0f78407019a3e141728073044609ea004c00917ca02342d985ad147502365f28a470ac62f9404642938d060d7a12cc5c50d12351212ac689170d08fe2e382471ce9087e1f3853e81d7087c075878a843f03ac31b86350f2a28ac10f88170296098c6a1835316c613446cc852d080e3b640398223030234c413d421f847e18d410f8a23137e16cc3224223809e01140bf421f8c6a18dc7928a2a81d718dc31a861101d628ac488821f1462088c74f8f4c844718d44888a230c6a088c2d989be844718d431b8a2b1daa23046f682391581087e31a8a35043e088c1a988170c8a08fe31a84dd137d088e31a8a350c6a18dc51582630aba087c11f8a230f2a183411189bf0c563b6427389ff07ae159a11fc6350c6e28ac13187950aae) (ReplayFast.packedGroup 6 0xafa49cc8511f8204b243cc5b5167a1fdc43a88558b52215443c851509ea28fc42a86350f3a28e242ac63b0b6a2cfc42a87f704c623a45b08c2d1cf2288c4da8b4312712d862ae863309322d9427387a11262237c2cd4b4b8a4a3a6a59fc009167b004c17f41458666051233cc67f0cf12cae131855c824b098c0a58935024a01cc0bc4b298c760022524cb5514912c961bf80cc963f128c49d42198432366a520c359148106ce5b28a3b020e06ca58ace39136106ce0d9803703692c3e2928b3c95ff0e640f88afe9607171c7564aff9f12152a56bc097171d2a4e1458f7a94ef02440144a418d1a37ca51ac20d038d1bfe10986ff04ad1a0e00989c90d06276a186c0ed0619270e1ac870293733c2c0db498b9f9223a23c7c4990f1d19e64c5867893530c1418880cc934f0a0413e80e700ed0afe15f893e80270d1c009499f821a39ca181c31b0605005600a8bce9337005462b4999802a38fa311c0150c45162e00a858a932f00545c5498b802a28d239ec0150e79130600a84c092db005457f486f802a21ba403c015100d249e00a892691b3005446c47a1802a1e82015c0150055211600a88448dff005437f4703802a1c0a0a1c01502850bfe00a82fe88d30054234435f802a0d7a3a2c0150e8924ee00a8f9c811b00540464935802a403a45ec0151179165600a8594926300547c24739802a1ce2181c0150605237600a8fd08dd700543754209802a0822468c0151f890e0e00a8382917300547fb48a9802a32721bcc01506f1229e00a8d4891470054595489d802a3e8a44ac0151605214600a8ed8861b0054186480d802a3cc23f9c01515ad1d2e00a874a8f4f005458f4775802a2f523b9c0151a611dc600a8b808633005418c4763802a2c52362c015167d190e00a8b248c2f005458745ef802a29da2f6c0151525033600a80cc80530054014457f802a34ea2a7c5151d29043608a810d0f9d14d628984f5802a1dd2278c3d90fe5004e1c58012896714a4809880d0a05040e0818502873b00542908fc48027004c18ac5090c85080e0c282870629004e009848b1292080a196c23d0d890cae1878140857f24e42d7893c84070e040098203135e26a44d889ad057e22a43d388e4857f26c42d785cd11ca311473081110571080e10189b5137626f42d7854f11cd080e196801309ea0afc5208009065612cc4ec8203115e0be4158823d11e1080e24b88d509e200542f685ef0bba159425a8107021e0e745c882030ffd12ce2a885af11aa125c19281130c2d0afe009832d09ea15fc4ea8e1f057e23c476a88af096612bc19d44f1802a14845e2851d0a6a0e3c27888d110b512ce478849709663794083839d0ffe08345c846f38b9a025c167457f80260cb427a857f12de25b446e8ed5114617347ba8591931617fa2bfc57f022619022bfc32d002613d42a7857f0b9a3dd47af88948aff1e2c2a785d11ebe17fc17a80b11fba22522a7c54f0aab2d2c320454f9cc212bc62244f5938e27141e8800904c613d451588e91e9e3d443fb44f5802a098c2f685ef11d20c947a785dd1c720cec3fb823910aa041c1a9820304fa0a045c880e706450f467ba85fc865b004c49c893d127e24c449d85af065a173444e83639eea3d7a196c5af12623dd46f682391eee3d7c2ff82871d562272195c96f0b5e25c215fc32511e1004e0098647057d004e15f8363132e00544cc8497133624d40098ced0a3a07bc4cf855109e22144195861106ca36fc14388a7071e07fc2e3831911720332195c617064a238a009c9a3092e266c3b98771133a153c2d28637133e37b470f8e030f162ca401f83d1065a0cac2e8801309ea164438c8ff086c70afc1b189b5134e26f47d289b91c3e169475e89b686c72d8415f855506c626b44d884270aa2170414588a91afa171c46089aa86c73af424b86f30ec627544e78551084e17046e88d3f06c615fc30b476389621d8a379c3d91c3e383c4e5455596c20afc4d489c7092e270c2138d3f09de147467689c10c6e15543798c4e96c324e449b877f12750afe4a482bf134626844cd8f751cdd2ca62a8878b0c2e17441b18f76857f0afc4d389ad13521dfe2138e64857f2ca45b08b73057e26ec4e989d909631544213849707b212c470f8d3f163618f437942bf96522d845b983d90efe26f415f89b88eff2ca45b08b7307b21dfc7958a408eff0f6470f877f13a92dce4e189b5092e34fc277818b0a3a215400a8bc50a420bcc59f90250926038c1444b61927624e449e893f0b5e3dca594cb2907b22d844e989d9170a27325b0c3d91cba272c15f89ce965326d44e189c51382109c704477f9c3237c23bdc66106411dde00a8fc506362ca23baca350f151d263158cf68deb26c477189c68c87005451a85e0873b0e744d845e18a522f12254c01519a22d8414c84a883bb07740dc821a84030f7c37a41fb8b8a2a62062c68d0bc1029610080a503f501962858b7280c71a2439b406189d2064200ac06500c6018406286430029193e2108aea802b00543bb46438c86193c3bf46438c6e190c735877a8c8718dc3218c270e92136c5ef8a3b0ee92f7e6d18bdf04aa1dd23bdc0150ef5309e1a98c26987b174c0584141812e0502613c06500c6018461e84d0984301447b0474185d61d022c5c4870b15305e2e985fc9827198c32e860a9813))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cbc3c549a1832a00a211fc091047d26760cd81ef0a0525ae0cd8504921739f428149079c560732475c4d707a63cf242bc3c91d61127e1f2849e828f051c321482f8b8e242a414c8570595209e28a88239832028a16bc2d716e920862e68a988fe704c4001479f891a23423a2ce2d1f7518f626e84d7101116663a2859a89870f847824209850a0d0413f40e387d60f8c4288d711f861ce2039c0e300e61e2c1c8838f04122be215fc5c90fe5098601284a51f85038e039865101c618c42ab8e1d04c2126444b82bf1e1a2cac26142bf87c61662130c0e30c6201cc32885571c3a098c79283770aba262c7868be50702002c43e417f907e0afc25e407380e60984071896f02fe28ec1f583e310a218f4453855b1dde19646b8463d89323f0c59645a9830a1aa224fc5190b922dc422f812312d50afe24e849f131505fe58488eb0cce3892039c07301c609844b782bf02fe16a4481407381c609844b78073057e05fc2d487d70f3e248a0bfc261057e241c1308073057e1f6c26d80e304c225bc0398edb02fd188e1a7830f01890afe071826112de0afc2d48623104218f426d8a110f3a282a410c623057e16a4071826112de2d3c5aa8a108c47038c130896f057e16a403988271ed6208215fc0e304c201cc4b782bf1db6188c26d8a1b1b86284a311c82f1b8620a22d6caeb1d322d2a15fca0d1e9e208a0bfc2bf141901ce07180730486092c0a5826112de18c458786430c4635542b98f050cb21cf4803851d02fe16a42da89cb136e26ac5eb899c82ff05fc4dd89af13a62f5c4d0417f8b5a28347388a5480e7052c1a980e304c225bc31889b50cb2172432185771e8605fc0398acf10a20ed431149b58296038c2ba826112de190a4c5c24b048600a24bece311dde092c014496f84c621ac20485a11e490c362bf830c84a30e8412849318bda152a0bfc14b202205fc10687d2907f15dc2bd86271e0d130e31885730cb2199c26145998aae0fac41f430d924e3012130c0e30b86098471280a31dde0c347df857f0b3218c42ab8931067e02aa4b5ce250c6215cc313862109851666712851109322d942738b0909ab3f0c096433f893221ca130c0e304c2122c26a824b0b861a244b7860b0912124418686310b32052c4b5814d00ee033439c8bfd145a368419f8ace92df1224071814312d7053c2cc44d581c6098424586890b8615ec061804709aa182c13f84891f69135607185c306160c7c2bd826109161e0c2448d5509aa0332186c689069e0c741868b6c92a712442448ac48b33122c4b542618aae09842cc85c3091612443c18953019a101c26a42618bce09824b5c5c30f06190c2688a2d076a254e2e18a2d151a15d2475c49916c635ac7db48579d5e0b323f9c57b07c21fca321c55914d116967bc8d9e824b090c39e40e381c6049412fc3910413124410440ed8626171c76240e381c603b42d28857024a122c24c88731476139c28886330da20fc41da84cd04be02ac37e425f89161ecc80689a704be190a42bc0e30b4a04942738b651476122c3fcd01b0259038e07185a50a222c222d2c0e301da16943fc81250d12215c2d68637139219c41cb8aff0ba20bd44bf485781c6169451f89c11ce228023fcc97d0b5a25aa2d2c5b301c616944d5885711d616cc07185a5024a122c4ce83d91e9e1fe41a9814b041a1854083817c90af16cc07185a51356215c47585b301c616940928f4f0ff2052c2458b0f133a3b5c4db46178a1219a2186c02b074d03b6092834f06fe0df418e830d0d160e9c30b80ed12a618fc1a584d292a712b409249399aaa1332186c473061a033216bc49b0a160b5a2ccc5e50b3121e60c58d3e90ab05e4014483f8c6615fc498468385320b2a33bc387071203322cfc51709c212fc25e83df124d138628b849d0afe249c1f384c4868b1224066417989c212fa071c12501c63af442a8b5501c604940bc82630aba094c49c887881c7038c31e812502f2098c75e83450b36167c313840910e6050c245897f092218fc36886771f1204940bc8263068a167c204859b0c4e21cc0a184910c7e0d0c5c346778d0619da1a2c12504c615740bc8ebd12a61744071863d0ce1038e092817904c625bc2f18ced11820e441c781ff00260d142cf8ac70cce17140a180cd0b661b4407180e901da09fc7758fab107d25fe33386610c1525be092817904c615745aa895392a619da49ac4e71269254e341893989ce122c49ac3f114751a0e7a78682922f1abc13f48d58c4e13242ce44c390de130a43ec0531e8105e6131814b06a63d4449a887d1d9628ac03985e30bce0a04625804f02f123160fa89b890fb0d3c18e8b9320020114131814506fe01d43a2837d2012033243cc8e50b66240242ac8f30b66246a341c9b30b66282233bc81f0b6620022d7c42111fd0bfe0f780cc824b18ec0928008857f208c3cf8a54824b0bfc31d81250b662cf42d78263069e0dd42ae82bf0ffa235451189af16ca139c5b0893885ff18ec09285b3167a16bc131868312de1ff43cf89af16c221d4713408d86a60232092c63b001221544e2812505fe206c26e8a4910fa0e0443a897e85ff098c0a58f511456401c33b82fe824b098c42a8b61122e2814092881b021e23145118a1f1686254a092c353041a049242acb2910aa16d431d8b3d0fee21e44b583751316) (ReplayFast.packedGroup 6 0x36a448d410380e601d407187c51b52190430687cb135e1e3c0818a028f97183403a80e310f6040c44047c5920223ac474478f9b5228244d7891a854b2d9408380731cc10526152830480eb1f1403a8a3f00e61e3c1a388fc80eb1f1451f87e500e61f2c73081070216045440189e7072235f44f081490a420e3c03a80cc8f97218c3e58e1e8fcb01cc47a80b11c42238a3e5c83b10be3c5473047c580e6038c3e287cb1b5215541ea8a688207183c33f810301d6109c75484ee8f9701cc3c747c580e615546d480e684a7094c3fd44f1938a13c20a2c14502691eee70688488e7703a4249449d897e05e43fc84bc81cf158c07342378abe08da100c49d04011a6e1d086570cb624c2003c0ab019219441318f8b000e09bc1a086ba8bc307644254237866a08da0a3c557028d15760d487ca817706a405d44db879228ea1b1c5111f25039e1ec83d51419038e2f083770bc2038c2ab86311c623c3432c8e1d114d038e2ae80e70bc23d3407180730c8a1f1426d83630fd915762f08f4d01c6098c7868f250aba2bb41f78b7310f9039e07185e106a63d347ff82631e4a0a040738b728d1f0e3c5e245e18d36145427a869b0bc2038c51d833f16ca139c09183e30156232a2f0c0e30e7601cc46885e10f762f522f0c68f17aa052c1ad8d390a3a303c2f086408f772b7c39f473b81461a6a152c04905491a6e367869a8983126426046cf8a222c245e7469b8d361eec407469b905e1b3c03988d10f8a1cec34d86410716184431b8dbf10ae1f947a789468d9f203c41f814b0d9e250c7a5483f8cfe26ac29789291cc5203e039869b8c8218d431b8889124626bc508468f9436135c54c45e18c6e17844c445f58c4e203c229420f8bb6377a071c381041e038c051886b04ad038e107868f0d3624942fa84d50cb620fc24c80e2924b0c7410748a787d60f8c465469b8d1e083c18e85f509321924383814b1ad6190c1f18b2a8d1f23440398bd506a22b7c55887d30aed083e4928bdb0a32083c2e582cb05a202444e083e3114e12643c48dbd03823772107c519163e258c3c483eb07c6048c46586570d3601dc1bf868f041d2c7e1a8812704162c7c372818297b729044929001179d249649288d100e6290439d88131e8a136a5eacda910252c7e28c8ee090d703bc58f45f584c63c94184886b081217d226ac4990f1205e426a4bcf96ca139c24c84d5819e135256fc14b0c852ac610b814b02f9270628c806f101e3f624d7c1151cc1240e07382d090af094c481438386b20e0a3fec857147502260448ab0854b255c11180bd0549136e3fe89c109b626ba2dac6890b69204e40989b309b6200254dc79b0965265e39c89969373205421388049053194454d44b384522b7a025c04b13710c662e3831888b727942138a14860f171c05e830705d620a422d82cc80cb01942594839809a0c120c4c18908c1206e68c88391a291bd640d86f4978b0e440664b95916e2794041887086bf00a41af8e90971f2a94024894c971714bc69c48d991b23eca5c3cd7f07120a8a5c2c51116ee05e44194b8193aa268c21389bc93f720ac41685d51061054e4fd815317ed1fde2488d9e89e31fd427887f695872854561894a9437286c72a8e588b23168c2c84b7385ce0c8a50dca1b1ca2285a594c6890ce219cc2e8851d12fe152a563ca190baa28724abc9570595206e40d8a0707a60f5c4f6481b87aa0f5c4f246178a022b1c28345b38b662ca22dac6530c2d16ce2da85b310352d8e0ed8ce496c30f644084b55878213425a7ca3b076a24d25a5c28b10992cfe2f88a991a3d2cf62a580ef0c122c7e23a849293f727ec0af8159192504767298b1f005100ee079811d00752cb63e288b709b21f221f9c02507e52cae25e86670af1054e0a98c0a965320b42d8881c958b155c6f086590ae52a665628a989623145c230415d9a1205746634b0f961e160c2c28d1a961f34142c08d0e95ff01441f94af999ea320c1568cfc958f11346694ac597c22b1210cc68d04312b1672b89da95870a2c45b4a999622275a52ac14b161d247e329850f0f6d232e39c88511ae1178652a8d35119512ce55f83e50a2e17246e48aa50096005448f894c88fb28ec6468aea82070e44284838b0a521784081847d086e12cc012819e951b18d47244a69802623ca4c7cfe7131e1bba3b0cabf0ec20484094873894930f242244a3f80e636a251cc50f03320f12515cabf07ca247c126801493df0bd474b4319863227bc06644e1923e1384745406587ca0192341c0270626201c2e386828ffb27043fe47eb9b521faa50fc3c9195d284e6b48e7c901f04ac09187388f771e2c23b89aa818f1eec063880e933f145427a483998021044621410d821a267c41c4a0d802626ca45cc0cb1171282e0688a0a8c87155c321435d81a20d72132c55f04c9231e01288c685f7196c17d49c980262722261c55909851d0603d8bda86db0db43a0491d893a2472505c039158528160ec900488d30064234440583aa10121ffc16307fd1fbe3448f008fdb1fbc26d84d70fd91fbe3f784dd12d128062e4857493a7171c12a430585a20b3c18282a4938b0f5c1ea88029027135c26e88129383135c26e880e937715fc60248d180e6191229ec0730c81097629e88d0846f097411b49b985862e5211bc299046d26d61878a409357)) (q (ReplayFast.packedGroup 6 0x7762a385490a8628ec24c84571172133439880631709067e0ee81b906ea067a113c2a705560abc67e822719e918fe0a886af02c233ac2a3863f1242131402188e4924318fc68481511802329408684dd0c9a28c231fc16119d605443578d0301de084c4908ca516d2256c23986c505ca18fa4adcd09095e3414206839912d124860a88c0085db0bb467e48e5826204b407f84bc90c7058467588e5186234240ae816310c63292472c1510ed1218e02481c11af10e163b9828282c30e1465281611a110e164318c3102a203bc1c248c981ee331a056c1b10159225e1da8850815b02b4652488785463372431c1651a11214e0d88ab90d79209620b8d0c9033107c68640ad835206b466e80fb01591e3e5938cfc81df03bc7d7476186e233f2126cadd15b619a2036c55100d9059e31881668397080c0e5406f83320cbc1b988c7078a0a644cb824d184201ba15fc4c313160afa086c10d0fea214c08588e48e0b09241bb8261057d05560aa808887a7390c495430d861a2b5c5c880fb04920afa186c0970b9618c440c8d58802b248400a83d3112e256c1c58a57061a14a44438a0f1c721c242c9c6110ce10c3629486ce802b23242948887002a283c49088631d9228f42c98987112e256c30a8e37079208e47a5838b14a61c2478840158e0a28f477c88c91242164c4c3801505f2294c3828a3d1f7e170c777830d1c4a14a444389f30142020c0018927036e07d4412430d8b863894294888702160c344124705924233ec19c833d0c26041c0bfc78f0ad5005649088c90b26261c2948887002a28f467d8ecc802b05fc4f98517124217241f28eff0e0a08e41258c4700291c160bf89f3124223242c989870a52221c3b08abf104a041c462417f919214a4443843f0e0a33ec51e851102fd273e2e589ee8a5314a449049cd853214da294c593130e145444b895b139a28a40cc89cf14a6359c464839903e2253c1ed810709520cec308851d0a5219cc52b49cf939a28a428a889712b619542c9898707a6018c4648a3d047a0e640f88c47129d27364e689f3143628f45278a5307a633ec19c86130ad60f544e74a4f939a27cc50d8a3d149e109c7918dd11eea295a50dc593130e145444b895b0caa18c40318a531ace23242e58b51149e3c8c52b49cd8b26261c4e68a531ace23240a0c399072e07c417a8b911e3e05024e6c89712b60f4c34489cc940714544ed4a018bba08e41cb8a6f05ea0a1c80a428d9d0e0a345c8489792421774537823914060bd414382a91192225c16486f301020b2c4f985cb147a28045e68a0e9407164c1cb89869403164c4c388970a32276e1cc81f10d090f4e1e986890b8e164c31985111c5e256c4908a010ba2368437e89db110d28062e38313031a09524edcfe7030a062c51487530936404c28e867514ad225e4438593131e261a1e9c48b141e273c4f983d3088610845278aeb112d1dc614b82cc8cc314644114593940219841ba895b0ee2276c49083250416164c73b4a0193b61dc41a8820b074e0c3c464837512b624841928dbf149d27861a886fe93b724844ed83750dde256a4efc34f1711276e3b8810717f230e4507477186ea256c4908325110e1dc41a88fc710491dc6490837512b60c94443833b10c6042c3b8882493b339142de49cd9e3a14dc51e49c593fa27ac1e989bc8e8f1abc0be811f809a1abc22c88591c5a047c09383ed0e721d1a1fdc3ad08820fec7c7808693831bf481242ff88ea0bfa41fc83f123126be31b853c935700a44288cf892df03d42758a04927b218444c46818c621944340816691df25bc47789af127a27a45e089d91356276c00989470dae27324d7c9ab0716276a4d5cbc11b5227624c4cd370c8125be5e0807313b125366ba89ce928f155c50080e28d1f148434749439476204a41cc6411b5218dc4e84781849a09140144693939e27742ed89d48b6f07340e480fb0b6d15560298838876712642aa8780853b01cc70d4227844e145434486930caa1cdc498829d076524c6113824e9253175478c867509d63f9a492c61f06e5248e31087468b23174c2c8491d8c62247245dc127041a2c1a366c5250a122fb2163c6cd058e355a226c02f162510ee226843a82b73244612815b117605845fd415b984a056c5f543f3802e0fca48ec5c91a89240660a87c888c734142358d0a818f031c3df85d708c523de25e83e3124d15fe3138ab30afd0db61b682cc91eb201c16448eb850e3cda474c511061a15fc1f184bc8ecf1454093876682ff23244f98e0d079205fa471c51112d9222644487c8912f3cac5144889900a04c4518809f17ce1ef2440c38112dd21f62b9857500a61cf20b3c51b02cd21ee1f083e910a11f16287819906e61f146e6486b911a045450a4863941e04544434861916e045441b406d9c3e01b42dd485f8932225c4b648579e9223c2425c3331f81033e067891c90930ccc07c8d40907f24ac2d18920907727e41ec8a1c8d071a0c014480f929a2c423fdc04f049d0ec619883b08ff3052c6a184cf0a5e02323f2c19506e50bee22b845905f622d23e5c7cb16c632ea3e5c1d703b2333a342c6ef0d0a3f9a3e2c4211cf515561e485548f1f0f245b442a584ce166a081c7b3201901d60718075020623dc43080731cc2041c08a8b6513bd040e08182a500e6040c03a80e3068e) (ReplayFast.packedGroup 6 0x3de01c8d05005a00041df8b7714f103c6437828080b300b402c80ff16ee000409880fd1b3102b620c8d0c80b300b46818d090002016420d80f080b304e4016800100b2337405680f701e303c461840f799d600b46818d0900020574033806303021a9c37188691906012409640ad80b23374684800102ba1bdc3698d6d0e1e1a9c26f84ab015a30c40b88130815b00040ae8911181a320a02cc059015a342c0ed80f700022ba4016827b1dda04c40b88c3106c213a401c8d0502ba03bc5ad8b5d08e615244cc82d3023e0414641891101a21a846da8d07077a10ec21b411f85a60574024804f190633d403c891101a21a84360869708de2f241768d0e81ef02b468581db1a1200b4681800102ba33ac0788c3110ca018a078c043147604d2056c139005a000427d8b770262150c0c080430269018e019806a807300e40168a3a8073000401c8c8300c6248466340638272018c07780010072320c6dd85cd07f22d6c5ae8d5709a500e61fc800102ba00e466384d30a4a14c42a182a319d602b466e403980c600b4040848b0a263424681840d0002057409780391862341c23080d108ca17244f880130afa218a031cd090002057407782231906018c68380f1198e04bc0cf40f180c6341c23280ef0002088c641802d1a061104684840d02ba2a3c3c3871509d235b437b8cdd01f60a8c1c481a480c703bc000822319060fe40ae8039198e018c231854319d602b452d8cdc815b298c43440399a1200b4681840d000205740978c3112221a846fa86cb1a16150c0f68feb19d602b401c4063800234240168d03081a057454787151ada1b9c37b84e519ba01d407d8c32805b018c25d8001005a2daa031cd09000205740318d0510b2320c6468d07033e03c40318d05191a341c232800110b2320c0ae863f174e331c67580d3024e06b457584d30a62221a078c0631a0a02260b18d0880c70224618805101de01dc0b4802d00022dac5ad8b5d00c630bc22b8d56811303c4641802d00a200040ae8b5b16ba019c5b584b900c610fc7458089054e25e4140406388e601440778b5d1066018c24940f180022162016c001005a02de42c8c82805b03e466380fb19ba075c0788d0902ba04ec4c98d6d0dc21a9c4348ceb174e30c440c8910800300b468180011906070467581bd19ba07440d4815d016e30c406b83fc816f000464181bd19ba01240d480ef16b62d7405b847300ee05a466380f7013a1bf424940f781ee2d6c5ae845108ba341c6ab8d0b09d6119c50240b78002320c02480ef16b62d7468280b708ba01dc6ab816909a502de0168d0307563424206805d0002320c0e08ceb037a33740e8807b009206a40ae80ef16b62d7404e80b7058a0b0c6d98d5719ea33f4685803f04421b2c217871109561a4409988c8816f0a9c0ae8b5b16ba33fc06d81f90dc2376c37486cb1a160b1c6ab8cf5058200fc67e8d0d04422612016c0011906070467581bd19ba074402481a901de11641fd802d023e30c2016cd0502ba035c0fc86e10dc60e7c0168cf5104a05ca016ce2d08b22d6c5ae8c3b057a0b1c67f8cfd08c602da000c1b919ba058467580011862061c68180511a1206a40ae80ef005a0fec682841512221a8c35385d90dc63fb46858475108a17b467e835d19fd0fee28a84731066208c249402d805a03445ad8b5d087e115c0438d570d66342c3718fec8373058404085151d0105860008c31030e340c0dc8cdd0c32034402b815d0a8635346858d091a0e05842f08d0505a611cc362412783a617ac47286dc8003061c68184010352057431f86af174e331c0938ceb0bd61b844c980011a0a1cc41fd4001830e340c31f8cc7035205742008ba719d617ac36f85d90dc2264c36e81d300b21abc09380ef0dfe01e428a8b5d027600045408087054e10fc7e783ed076e018c683849308ca032c23b866d0646343c16c8cfe8803034c675820d0d5d061e0c380d101a630c45d38cea830f061c68443fd83f222e43704187879206a41fe8cc7030e00e42158c308073337401c815d083625a45058911087e341c35384710dc621a467585430e6a18646ad84cc830f0ff466383c9035206e467581871a0a10341d58401087e1104683842b1862100c68584fd1da110ae51d8132880300e40ae89690d6a30c42558132830f06e467583fd198e00e40d4815d030e10fc04386b30dc607e40ea895a830f06e4675803903520574077846d010e1ab4359871b0dc607e405981d51a1611fc0c388450bde341c702842a87fb1bfc01c81a908021c5435983fd010e341421f846d88823a646834401835205746b686e30dee17ac66e81b919d50ff61d5840d007205745ad86cb08020ff47f88d0b0afa02cc2368d070a86343c67585eb15021b8436f82a71326176400586f7010e33fc66e843f055613dc67e49699222034455e495b8996342a490c0f9181923966fa8ae507fa003c09d413381f2010c0b4813291730e7c5a38d0c90c72a642f88d0e8e6301443f380fb076a0fbc2e4897d1595138e7f88d04822f045c271463f82d21aba1fdc6f719b9067e0b08c3082c7104c6864161882a0ebc2328a27122105765ae816119d618fc618815d1a12058c65280ef02a2077c07c8ab716b635640ee81a9033e18642a18d0b0a9233744318c83005a03447428fa91a060fec683843b1a95))) (q (q (ReplayFast.packedGroup 6 0x38b44e080470772015e00e8d0d04fa16544d48db308e6381477e8b0f139500de0008ca50082320c01b8b0c809700bc03584ed027901060008ca5035206c405b400d83e200746838001194a342c684800d08ca34140258041186200bc03586a115ca132c093404183e2342c00e8d07001a119468280010082340c26580398002329468484af03e20074683815d198e05f407987690072320a025cd09000220646188041015a340a020c1350d5d00e62208a72801f015c20d80d70e3e018a006cd0b01de00342f78d0e801b003468581ef01de11d43ba85ed19fe33f400e8d070b7217440008ca51a12340c2578d0d083217ec477897f098a26b2006cd0b03de03bc23a877519fa34240f8801d1a0e00040068c310d5e05f42658d05075e343420985ef0bda343c70282db161e33fc5db85fb0bbd0036684881901ae0004652802f1a1607bc07784750eea342403586a30bb2003464181b1010a2be40078d0c801b1a8c36d86a10d2e0004652802f03de03bc23a877519fa0074683815d1c5a21642f782ff0bda0a9c0d48d0f1c0a0b4c67f805b052a2eec0068a50806b1d5437e86e4803b000401a8c830072010400e804b1a06115409d404b809606a400e83bd08f2018466e80591a1607640008ca501ea00d46418d0902ba260c36186d5032213a42288434809700d46418039008203bc025401d806a320c01c804101de0074025c4510135007602c8d0b1a1234140008ca500c2337407a8035190605740d4802d003a340a01cc0591a16018466e8035190634242108c3100d2036467f84510182012c682841500ba06a401c405d800232940ae885900ea340c25781170d95016601a8c8308a2016400d8f5280b3029468184f908f60004652806119ba03d401a8c831a1205740778b5b16ba026c0d489830d861b5402c8ceb038610e41e284e90322075c53e8cc680b300046528d0900c2337407a815d13061b1c02e81ed00b1029601a801d1905018601a8c8301de11c4228806103520292030c0ef006a320c228847100c2029604d801b086d018601a8c8308a211c468481bb19d610dc0008ca502ba0ea41db83bd1a063414257840d015100d66848001194a0574040803519d60294685847100c2337427e8d4d1a0612bc0598cc701e629cc21f8a44816713f423881330871018601a8ceb014a342c0008ca50362342407a81d100b207b402e86c70bd203c468186df1a9a37fc030405d8dc203fa01ac42101a200d406a8d7a806b00040828d051a120174663840d006a343202ecd09000232940ae80ef02da01dc0238d0316d22ffa01dc073102100d668283ab00023294257805d006a01e40ae80ef01e603dc68581e302321e8c61b80b3161e00ec34c899b064e33f41108338823312bc21640f782ae35bc36540a5884203440008ca5006a34240ae80ef16b6034c0ea81b1150e07e421f80f70dc2340c6ed86cb014a341206ac001194a34245ae8b5b01de02942258d03095e113c21f815d01aa342c6ac81bf19d5034661880d100d103562748001194a057426584fd198e33740eb828e814b0ef423c8d5b014a124a060cb5b08a2356c1de84790b1a029652685b480d3341c6848001194a30c4017815d00d21a9c3738c8d17a6340a01bcd0d006e30c40528280806f0a9c040800101de011c35780c115f209f417080d50646085c675803708d23cba06ac2e10916181c11a83ed0f6626ea060c2a704ea33fc1558d8119f902960078087883e3422007c001194a00d45ae8053001e30c413a8cff010e343c16c85fb0fb223bc15382ab12fe089c67e893116fa01cc42d4087801e30c413a8cff01aa00046528035010e1ab404282a705561e3a043c08708ee03bc17981e70199021e36a800f186209d467f80d50d5e08e40008ca5006a021c15380c10109021e0008ca50daa37d40078c3104ea33fc06a86af047200d4052843f010e03060008ca5006a337407a815d0d621b1c08c86b30dc621a4675854302da17743e5818e814b245423b86af00a61cec08185c3048623a41f78b79076a138c683400f8002329401a815d01de019c068896912221cbc21f86a10d461a9c1538df50db61b8c37c8cff001e33746bb84ab0d6e05842ca860516e6073c1ca820703ee33aa007ccff054e014c0008ca502ba029468781611066341433e83a9001e030460d41619a1e15bc6468d0702c234142cd8d5482c30ebc33e40a582ba03bc23b860505ce2dcc4cc8395014a33aa09dc3b717c6356a09ac4cb02f9007622a80ef1616000461c80ef009a11541db83f5161638ac09a801d0b9623343c087390ae904d622a870082671afc734412f83a6000465280d302ba214a093c6bd198d047e0008713194903c60008ca5035603d40ae8d0901e2260c618810581ee340a07fc0ef117a03fc1728cfe81ff07440ae80db03f103de1db804717dd03c60008ca500b2035c7f683ff1a16340c2658d4d1a0a13a420a853e80b307440008ca501ea331c02c8c3101ae1f1c1ff86d91a0606442748d4c80b307c4000817d198e329407a815d0d5e340c4c1888f0d8500e60008ca501ea11ac0ae8a0509d23534681802d8d963d9c4c1402b81de17bc6858001194a0574015847719d6211406d81d519ba06ac27581f9203e2412000c0391a0a016466380f9005a00045ad8b5d01ee28ec264812f01e1) (ReplayFast.packedGroup 6 0x3b0403580990112021c0348689014e023c0988a3117e1029e2e1848b1d8201ac04c808700d21a24053808f026228c464d40a78d12122c043809900d6029c2e18ec1015e01a40af8165011e04c465940af8ffe20ac4028815083a3caa053c0690b86122c76080a719e2022462a8827092201ac04c882f013e322c03081651a5d029e4138089010e02bc034848b013201ac0548689015a02cc0538bf6816730a408381ab02a639a460f40af8916026403580a90112021c03480af020e057c0a98cf3104e39a40568cd902161d32057c82700d202bc6508099010e1a2405340af8916026403580a901120b8c3448165104e1cdc2888131196902b64468877084e219a054c9b91055029e047813080d7097c05185c3011201cc171809900d60954098406b891601ac5b2879480d701cc34480990916170c03480870c8a01cc2a5851100d61e0c49c40a5902a27f426c89bc81371a942ba40998b8602642b9848b0d12021c034854b0a22145404487d30eb1026604385590aae2b2c72f4089810e122c03485c30c621a2404485751e9618843148047159e023e288854a8113170c34482750922022413b860b00d2023c544817c811f1a24044808700d2152c2888827091630cc3e98147145902263fb86af1e95021e2e18689010e182c24885ee810f14b42988142810b02c42ed892e80d736a44a140698b8618c43448d5905420e843054061900a408c3de405f8a1a017c4ce83870b15017e02f843300c239f400c88431e1d0186030865d00be39f42508433108620346dc406180c21434034830b133a162a034c5c500c2182c247850d0bde0bcc281819b0b15018e100885480c30184329850d0b8a39f427e89250cd10186030806309fa39f2031c05f00c214342e2843300c6379c14d853b0b15018e3298eb50c2d01862e2850d0ca619a430e850d09fe25ac243848f0f4e266c2e2860a80bf01a4286805f133a018403183130b8a0b3404785ef0c15017e32e80690a1a017c4ce806b011e01b61c380cc80d701a42868af680d301842e2850d0ca613f4218806900d619a2034c61f00d101ae189806b0866171440382d1202e025414c802880d7018421884fd066e01a60f78373091e1dd2031c2970b15018673e850d033a13fc30e84a700be0254341405f8a1a26742e286530c121dc42c5405d833217547bd8dd1050e10843a4837280b71754036405994621fca02bc7690b6d012e0398da90c82044c4964041954a026421e880e807300e43ed403d809203ec0de812c807728fc3ee40398c8e1f742e288c1135e1f5a01bc6111b7d00d632387da805f08e4016c51b012e072c3794027804e006c127402b8ea220fa00ec2f900e6180a007c5130a2a01d2006c0bd05ce0f32000c00f08e60004006838519d50006007800d19d600045ad8b5d003a355402386af076a05b45b283ef0fce115c3218eef023a150c803401d9a120034675801d000232940ae8d03095e00ac0168cc702da1da45b48aeb19061ed473481af19b900b60158001194a342468184af003a341c1d6803d001a33ac686864d083200b4641844107ba1c2c57281570a86342a016c755195e01cc4d8402b801a33ac106800115ea32946848d03095e003c00e8d0702ba03bc03b87691b3e1fd400d8c8308322b2c22087d10c9a3c34401881110122bbc4ac8b2c801f00346758001194a0574007802b005a05b43578d031a122bd42578d0d0c9a00ea016cd05186220940008ca5005e00746838d0502ba0bda015c00d19d6150c077800f03be00ac10d8381000219342a38ca51cbe1e243df8a3106fa254c6d8859d018d00ae0a5800f998e00746838d05001e02247f8400f800232940ae87151ada04fa006c02b003a341c01b8d03001a119c0ea807f0002329468484af001e30c40168cdd006a13a401c8e6911da2bd4056815d16621fd201acd0900821c840008ca5003a341c00680371a0601fc23381d50056003c61884af075a05740778b5b16ba101426f872b081a1c74682842908e610fc220803480830074683800d0e52101201ac493006a320a016c0f5035613ac2f48e35120900ae01b802b1862340c0f88001194a05746848183095e106c5b487f4805700ac663800d0a3a00740008ca5005a03d466e81e5009623b477a8af2805b00ac66380ef005a33f416e8040805b00ac663805719fe0b4c01b8d03001a0004652815d03d6161c6828059005a342202cc001194a06a40d8856d1905015e07782d900832a24687402b815e0b4c00e8d07006e340c1d68001194a00f400681d500fe057407986bd0d320104618812f1906015c0158cfe80af087413a8cf5044233f415d829e8057007468382d505b233f40158d0e808335b4353811e806f00dc6638001194a1af44c986e10082057402b80a70bd5015e0068037198e000465280f3003a341c23381d503e201fc0ae8bcb01a6035c64187471861012e07782d3019a11dc68782dd0ec100de01b804b1862021c686404b80820074683800d08ce0004652804b12de3372025c6af008e003428e801d16b62d740f28101009634141da80290342132402f8468809734240b180379a12010400681d5000232940ae8b5b16ba012c6188047006e07e40698c8310b211641dc8e2d1382015a01bcb5d0dbe176401b885916b611640008ca5001a0754020804b1862)) (q (ReplayFast.packedGroup 6 0x156424c8de104c2232a012c04f093218cc3bd802502960c841ab834d0cae08bc4b640259b6e1dec1aa804f0c6600943cd8d710f1212640bc809502461a1c33d864b0052197c115823304620b2c1678fe105ca00f40a78a96812b005c096404f82760254198832f093204fc0278d8f1c660d4c80884bd021a199c0a4827506d9013e09f813b0662013c09586ea8287002440d404f827e0ccc198832f009e04b209fcb69027704ec1988333027e00a41da870707be189445384990c661444266849d0a5a1bf40458492827f04ec04a8333065e12644398b6508fa0a2409689b50ff21b3a031c51700c504ee198832f009d0256198832f0276013e09f84990b9a025410f804f060904fe00d849902f2199c28c855509822da4378814882771894319813b0a220774334413d80122cfa09dc4991476151444b84cc81f71da44818076804b1dec4b1401781f6053400b8ff904c22ecc012827504e604f2012c261004a0d3c424402590b2009400b802306be07bc07d813b026204fc0348023201a406c2e682cd05d6162a09fc017004a008c1af81fd027e005c01282611e4a0fc209fc025002e008c1af81ef07ca40340558541104103ee09d813109761abc19981310c6613540a68ff9094a0094424834f002e008c1af847f04c607bc07d827f135236e409f401d8b66007209fc1ef0a5e2aa209ec4a50666212c35d816e8277008c01289271b0a0fcc09d85c91c62098209dc333002e008c09d83531ea209ac35d413b8c6221ec2b7873c826709bc09941358902134a099c13301ca0bbc0f0834482671a2c1a083a6825f2b445698668824f17740804125806a1bbc080411f8b46169c477404189c21d9c28b820100ca0f942e481291dda010208ec023024603f45c341198102292208bc10f0c2904362cf8754820b0b541108d5c82032f04071c7e900e61fa43f587e901c61f8c4cf829d047201cc3d88075006a39840838da50ab9038e3f48035020a0404071410580e6191477c87e109ae0072067c05f0a2e033c03283e5171d040611c80ff80e6262207bc3970bba0bd411c8ffb059500765e0803501ee1ffc03980ff147e19144c48e61100208e408380e316e21a04186801d0fd903fe0098a3f100103de3ff8073006a28fc40080131312398411c810d01eb2c5c071401d8f8601a44778bc1003a1ffa078c5150f6d03be1a983b081af090411b404b809624aa069c4a316a901be0878ece806302dc0698bc10062035c1e4806f07ca03bc0398da91cc2217408a89b281df216c75189b081af034c5e0806f07d20f941f0832f061a02cc1218468816726846bf406f8c6202cc06b89dd13aa268c0778377002a3ae44de850f00dd03be4d1832f0caa03bc2ad8d711e8503be4ea86550dda35fc4de81851d7234fc79f852881670f2405980d781c6090c071856f0ae20cbc32a863110f902ce059832f0caa2774457885b13462754758842117023a8c4d888ff093614746f08589002902ce124837701c603c44ee4031816e00c4069832f0caa18c405980d70aed02ce5e080d3065e18c4313854d0aae156c0348a9901de038c44589dd13aa005445789a31b7218e40c28eb9137a1bb442d808301662cd44d840f193aa00e66e18014806302dc069832f01e2155c2ac80f50146017c7a58f3b00722574018827304ce3f847348d82806300c42e4860b090e3e2a07ac0b701e2172477f857b01df155c2f88a990ab22f040698249049603bc07a8d1104ce212c01440f584e6344c03989dd1b5a0052077c5f1153223bc07a834f01de03ca07acd1f06ea01cc079c97105f222ba078cf05016d035e125812481a72f0406980d681df01cc41c40d780d224fc06a885b15e2145449f832513ba26c419d80d7020e215c2e5820d038e22bc2d489d481af177411c8e31002a25346d640d5864a2bc458a40d380e601a406988811071034e47780d3147e25cc00e88b081a7092438280e281a3045471b861504720f2422f40c78c2a0f24789833c818312643468b65011e139c12b8d79099d02de05b8bc1138d02de51f89c8816719bc28e85af0b7502be11e8f16815b145c51540a7978610445dc40998f92226408788b6811301cc603408780e6005201dcc3d125500e602f8a12806b021c01a8039015e1f7401d80890fa900d60438035014e1f5201ac0ad010e02643ed88dd0fae00d436b87dc815b02b401ac0350133026405b40af9292021a04cc0e3010e0e043e68099072d021e04387d5007602da043c087178202b603987dc810f021c05687db0fbe02bc3eb85d701661f347af87c10492038c05bcbc10fb902ce3ef80af0fae18e434386410fb902be3ef80af0f9a1a1c6d487dc815f0ddc3e080ad0fb61d5c7af408797821f7c05687db0fba00ec31a87d50f9e021c6ce40ad815a00ec03487d4815b191c3ee40a7807625243ee403b8c761f7401d87df014e1f5c3c585e30fb6174403985fc814f35f43ee409985f209243e040898f9e3ca4043cef904a501ae44c88b7127a1852034c5c300d218c42da40699782209c035868900d2021c047406b80d2021c04c806b014e122c05481311462022405780ad0166371422d40b3921e271425b89fc815f029461281651cd2327c2758c94811302640358a310262122c05380a90112021c0348bf517e6056c0528e6909d62fa2053c5c30916) (ReplayFast.packedGroup 6 0x20ac00e87f10d1a175405687b701f62072056c78d011e01fc03087bd006a2cd40da8811020e2dd2047c07f00fa00743f8868d0a2a084c04780ad123e231c3e480d10936406401a87c9016a20aa068c03510563dc405ac18503321aa408040ad902a02b4408807f003a1fc4402882b04ae14745eb40ad80fe02a440280b51475023e05684db006a023c068818503323f9c08040d18c32023e00e87f10426145403f88050152023c0e48081088d023e056801d0fe2084c0c2807f0152205400e87f10d1a13cc28e808e815b02b4083881d00fe201440883d901a201fc0568e8519a62baa068ce5b102902b6415801d0fe2084c28a807f100a071c0c280ad004a20440688f471029034600e87f104261b32056c01d0fe2145410981c7030a3eec040882b103a01fc40280350f921aa4071894f0152111c3a28af516c101fe03e801d0fe200d4056832b0f92034440e853700fd034600e87f100fa02b4109868d0c62059c2e4862105f615e2056c01d0fe202b4067c37501c502b606886ef006901f611c8035024e00741ba87f0803b0074416807d0916201203ec82b019e2074056807d102a109c012881107b2110a068c10716ca28c2067c01d00d220b2056c07d015a201441587c9003a20b440a803500d2207448085511f060cf42b58363102102b641587c9003a20b401a85c5015a207431880cf1f4e3dfc08040cf806a007441680ad103a17143de80d11022033c5b88107024902b641587c9006a154411e80ad0a6e1ef4764833d0ad620440838a1e815b1f2401a807f9692040200ec82b006a01fc40e80ad003a1f2448082f9015e0ac43de853701c502b603f881d0bf220ac03e80a91ba217443c589fa803b02b4083882b00fe20742fc80dd1462007450f8e1e81bb050401a40ad806a20ac092833b0c220e2c099407f806a01fc06e882b015a0cec30885cb0c62144c14881338f3a20c2056c30d020e02b451840dd80fe20ac03e80a91c12037205ac3c9088501f603e8315106100b6083802c80fb02d440e882b00fa19ac4fd80fb8c9e374205ac0b51056370c06ec377002902d603e882d00ff359c3e4407d80d201f4071805f100a194c01a881d00fe1f2405a87bd1d4a274c40840b580be194c2878199118e242c3f789d30a4e24947b882970d8901fe03e80e300be207401a823d100a20ac61585090d3a204203ec03500fa263c3de407d80fa142c4ed803480fb00d403e850f13b501f64088035064a38e43de406d91f6211c0418898801f01f40368a3f001e1eaa03ec06d00fa183429e407d80fe01f42e0400f80da14f431b8743062a0e4427a851507160e3c29081a3001e37e406e407b811619da03ccec9016d01b65e080fb00da1d6c03d8079036a041c5ba80b481f701b43ad807b00f21e4c0da810716ae2d943c240b58f0a2cd43b2406d978201b43af80b50ede01e403e8b390f5a01a43cb82b50ec901b65e0807b00f201f407d865502660c540cc87af0f5201b463c8a9d0e821bf43d6890d0baa31fa036c0fb0266024404584a90a4e14ac0364133978204cc3c940fb978203ec3b64133978201ec03f8b19004a1e1207dcbc101f503761c880cd00f601f447c8ce10ec60374070834306821cb2086c34f018903ee6448764816b1a1c3b2837519121db2022c37d1649009e0a880b501f604cc381831d2006011408685e50bce009a099c6af0e49009e0228263004e093c428855f06fe0d34066889f11aa244c601862c821b3c94132824e81f702d418e8b92816b0c7407d82830696096c1428703021a2db43fd80b4821b03ec18e828317fa0e041a585f7090604d207dc15101f6244c5a940fb863a04cc13e4031806223c2027c3b51de101265d3807701ba072201ec029101a2212012c0d3009200f4012804f093218cc07d813b021a04fc2598a9b0782114c1a78381027a1a2c3a7413f8cae0d3c4ef89130d75043607d8049007a009402784990c6604fc1398a3b1536196432b810d1d66002209fc13b009200f424c85191dca18cc02780d3027e08a407d8a9b0dd504f60a1813c827f194432a85a50d7504ee07d86ce821b2eac13b82e281f70124123804f01f604ec5b2810d1c6504ee24c804f0c6603ec5de803d126903ee07d86210d72278a07dc65b0932101c25e84990092196c772803d07e21264024865b1dca034c4398b65113a025417282eb1c0d034e01e804f09321c1c069840701f6196c34d84bd1bf6116449a40fb8e0e1264319816f1ea1034e324870708fe18cc584840b0cb60f02024c13b01f601246c7814b009e12643198b69097a04a4333865b12ae034c1198926827703ec02486490e0e11fc0a5803d0f66406c1da896d124e00a4333804d008e0b443b9817a81f701240a584990b9a38cc53583e7027501265b2803d009e126431980490cb235c407d822f027e15843cd8a3a827f098c07dc0490b9a00f424c804f0cb218cc07d8bbd126903ee01e804f009219646b885cd0a4604ac33386d1134d012601e80fb0032006c02482d1060a3bcc2b0813f08120c4433b40fb81f604ec51d413f81f6278a09dc03d009e126426884cf076a35ac1f8810d0d360b2c17581ef1139043624c86331ae224ec3d0801681f700f402784990c66053451d805101f604343cd83f1005208cc3798094821b0d0c35d403d8b963ec402789231ae2)))) (q (q (q (ReplayFast.packedGroup 6 0x25942ea8960800300040a7861d18210006000861b0016032c006400b8002098c000861b0b0e1672000c0430002002c017862f0be20082017c0010c6218bc00440218e122f62005c66509e90006017800b004218bc18582790b0e2ea45ce80010b0a021a017c00b004209e430f8f8c80170084317802f063a010c00a801d00aa2d9c548800b0192053c58081590ee62cda005c30b0626161c5e1858f00162f6202ac31d005e00843178043002a0074185805514ea01742c380c9029e2b9c3b9815916450176189800b16bd015618e862f0086005418583130b0a160c02a814f0b0e002c5e340558c5e010c00a85830b0a0c7418f831300aa01740058a9480ab2f1c2f7805480bb0c74189805d00162c1202ec02f0c5e010c00e830b02b2017459d81e10b0d017618f861d0bde133a018c0510fcd00be010861f1ea10086137826d174a29fc5d4841f002300441aa864d0021004e28880ac8023010c478802f11de008400880310026277405b89d51702382a008c01110b6143c018801313ba02dc01788ef00be01744ea405f8022216c02f897113b624fa018c05f12e201e42e5803101ee24fa03cc8af005e23bc02f8d6712e100c62b18030804300bc477801110b6017c4b88021061a359c4574021805e017c4b888ef0022216c05b8021115e03cc11e8ab5067a0adc0f8810701021afa010c01110b6017c0a089708023035449f838b005e23bc4ee80110baa2752008c9d5005e017c4b8893f002202dc4ee807911de1df47bb8dd1016a19d4338839905fa119c30881f3004208ec19c407980be25c401788ef015e00c61c5803080cb0a64122895680bf23c4073885b00be22bc03289b100f2158c08a86ef024a24fa032c05f115e23c41ba893f022623c41ba893f00be22bc073885b00ca268c041812717021112093c9d511e20dd449f832500be22bc285849b06761aa40838b1c80cb3a1c032412586f600c202fc8f101ce216c1ba893f1cda017a08ec32506761aa42ee8107030a08e41c980151c623c3433385c91ec5039e4788375127e084c34689d51efe277c457402f91e201a405b811d115e08f4017885b1d920cf44d881070672184c0bf402f80d202dc478811d115e08f434480e7065e195428a802f0a3a04944d8833d153e215a092c0690d1207ec6b88a3b077624d2017c51501ce04744578069016e1a244788655005e26f409289b103f6268c4ea84ef092a3e6a092c51500d202dc478811d115e08f401789bd1b220cf40c28107146a215a08ec069016e23c40738655005e26f44e989b1092e047437e848b13461bd476f81110c290476073865513a626c403488f110b63a8c24586f481cf01a408e88af0026039c478411d91e224fc0348113969202da017c8f102262d0c01788af023a02dc11e8a24823b044c2878822822701a442d802f115e02dc7648f03136100be478802f0226143c411801301cf275449f85c70bba08e41898ac10596005434980e6822700bc42d893f064a38e44d8898f05be25c2017c9d5009a02dc017832f0f8900be02680b7005e268c42d8ea500bf00944d8402f80be24fc4788325004a26c43778e390bba041c017885a820317744b040ff92aa08f446d40fb8f36062207ac5210f3d00a62ac8ee90b961e0401485550af5013602685cb03de2574455831304920a5c168847506322162026c6311dd2172c197865510fa1564313895d06260924168804d0d06053426740e987923a8a073c2871f41038e0218bc112ed03864f48f4c80eb15fc027c245046d010e027804314760f245b28107068e14f4308860d00e636a419d85671235013e021834700e636a477c80f5047203840218347004a01cc6d4804f1312226a027c0730c8a13740218a3b07920d1c29e8da901fe23f454687ba8087013c29e863700e619146d480431422135c4e84043808601cc3228da90ff2204a027c53d009e044c03983d0808701cc6d483810c8a204c10b835102961bfc700901106b6010c0a282ef01d22c92027c04f0922122433b404f8916013c07180731b5201a432285ad00fa01d407389a513ae2834258894081cf135c4f38a1701ce3b0a03ac06900e6009451d83b3020601d2027c0e300d201cc3228da9016e135c26e8a09103e2d9451d87070916013a071c06900e6191429e860d03fe3af41a38b8b0026122c31e84dd09e2159a070c0ff11e5037619786550c6612645b284e7004a11f408e893a81a303444bb82a7133e359c50c848b00d227945ca89b105d2281a068c37b142a24247bf894a8023158c018400f801e0042067c00f15f902fe0078694816b0e5c4b840ad8afe23dc25f40a9804a27f2050c07d0716239c49b89e9129226f400980730dae251c4db408f9c7227f203fc38100fb26fc5e08a3711a201f440b84dd178228da03ec07d1b2a28da03ec4d713fe03bc471406180c20ab41578b6e80c32d041558b44806b224444685d51125007603e807f011e02b4054801d0f92018401a8a310262222402c80bd017e02840708439003232a4651829f0552329a01ac01d0f9201fc05680a9011e1ef43fe8804803b00940478a31003a1fc401a86ef019d02b6047807f003a1fc43298509015a20b403480b512020b7c3dc8a3102620fb437a8ad4816b02b44168069103a01fc402882b185620442928b7e815b0c5441885090ca6) (ReplayFast.packedGroup 6 0x2ce0008e52815f00043f740ad800203b2054c0011169029e00082b8814b000437e40a38002202a050c00104b1024e0008fa6811f000470e408980023da2043c0011159020e0008aa080ff00043bc407d800236e203cc0010e9501de00083a480c30004711405f80021e6a02bc0011ab10156000866880a70004316404f8a1a002201cc18b036500265e08008805f1754058400d8b560042004c043007200440178009144228cc2d8800d13d60f5470f8a2e805f00344f5800914420f5411c802f0b8e0c4c79c82d0807328bc0048a21005e00344f58c2b015100be487800d13d6002451088bf047a0ce419e8613020e15ac1e483d916d227f2010c23d07ed002651780210492172c004800d005e28cc330823f018500be0108377002a09242e585d31f420a1c16582f51c8217fc2d580a08043002448788bf004225440348a33023a28ba010c38b06ea01a4519807d145e175445f8f1112f5003600480210cd600bc519800d01462882006c001005e28cc2e280090a3600e43458669001a22fc04b83171bf500e601c895112f6002400688bf051a243a006c039001a254201cc009005e28cc00085c51f4d00be004802f14420c342e48093009e0f8401c880d1dde02ca01cca2f117e254402980391c61014e1c98014809f008451785d5001200bc5108093061a22fc027854d0c5215642ad80b31bae2542027c02f1e0a288201cc239007100be010804f117e014c017895080a7013c29b8008809f002404b85cd009e0b3417a830f072e25ea027c021050e3dec51740398bba243a017ca93145d008601080391465008601780210142013c51085b1065a243a027c02f093e0022017c90f005e00744fe810f014a369a01cc00100fa002428d8828805f01f42a7800980a6010c5e08a3310ee015402b800913fa38e4308879d145d00265e08043145e2f04021805f1442002402b887700aa014c4c78951146600bc2ea80391e2222fa01cc013009e00e202fcbc10086002443b805500a628cc01780af01a622fa02bc07d0a6a01f41c88043178221dc02a802f13d60d4c02b89511a2e1bbc736810713fa2da428883c90cf20e3c22485330102033410a81a680af0e2c03e4055805e010c6ca890e80a700bc0218293121e01a4021802f0526288443b80ef11c627f408a804780621852004c009005e010c6ca897a806703a4714402f805e010c5e0801c80630f5c008402f805e028451f8bc1001225ec43a8876805f00cc0128bc1005e014c5108031008e042c69388be80a700c4023810b1c7a00040048bc1005e01a4519803112f607d4023810b0066144458b89eb0dde25440db8081010622fc2e58e2f145e19fc167833b00fa0a1c30984c6808f2f04017890e80672f040198043121d00ce0a8803101762f0402180a51b4e27f2018cbc110ee00be0758e828043009445f40098d0e010c004890f10ee0dd44a88325004a023a004c3750012005445f8951070201f41078a2e801b2d244874009801228cc45f837512a2243c0068b49144100360708950801301fc45f85f9121e00245108a2f110200e2004c23d0bba0dd44a840038bea15642ad83eb01650006001802f00020034318861b0c5e00840188008804300bc00687910042199432e866300a500c6138859a8043000400686310c3618bc0018bd10012166c1388ba480070084000c02f06a600cc021802f001a0004332862f0c6609dc3b48057146200c41388917000500ce021802f001a000431786330cc603940bb8277174e01dc3b48019008e0b4400180991b120182001c66300020b4433286310cba18bc1268ac9159a2b540018565055e230a018c00d0c6605d4098402f801a00445d4802f1732011c5d98b9d08262e92017cba9002210645d240218002304a006c021005e00cc245800c80430084008802f083e0152017c021005e299c043811114ca05ac53f402f802204e40178a8300be2a42017c0210c6218cc30e811109a200c45324021951600bc00086310c6601e40108b8d176a0fb442083b5099610fc55d8aff1dba2bec56c8089169900860108010801b0044318863307da003203ccbbf0022105c5e8402f802201e401986310c66122c1f6802e81130abc0aa40798c3a133c03c8a8b010f000453d862f0c66198c0888a6501f23dbc69e8a6105a229c41578b2d002101e653f816b10da2a2a039c043132101c6021801c80cf01cc5904061800201845558aa305522a9a019c0330002082202ecac714290156332865d0cc6004402a8bb300a2014e088824c806701740298bb3006609a4317861b0b3a010c00a806708ee2cba033cb5f18390176008805d152200be02a802e80bb0174008805f883a1064545405d80222a0c02a8bb4806700cc53f8b9900a6017c5d48bb3173a01742be8581175a11dc17885f280bb2e640298bb3173a105c0008b8301b21994318865d0c66198c02e8c1b076e2e84226902b025e1c6474286ab02a201c202ec001170603645cc844b00ba378c5d0405f80020a0a019c05f00021994318865d0c5e18cc3318b8314fe2eb416c803305062ea411285fb083a1b2415387fb025e2e942578b930111017e02f83c914fe0034008405f80021094141405d97321164557400d80ce00340534055883e29b2017cbb5004310745e8400d801a046c542400d881e105c541400b92ce)) (q (ReplayFast.packedGroup 6 0xa1c2fe8601139e00aa053c5cd014e001a008c4d9002106ce20c80108013140400441b18a0600220d6c505001106762838008833310cc00441978a4e00220bec52b001105e6292800882e30664004415b894e0022067c50f0011030e2858008815b1424004409589420022028c0510129028631180ac810b0e2c003407f8ba60c545d88008800f05c4025806f02e2012c0b080cf0b8e003c0428015000e030c0044007819e17440b8804b00ca171c012815f092e001c03f80a1021621e40b940078c42001c2cd40cf82b6008c09380cf001205e40b0800f0ce23744308867509d60d9a0bcc17100de012a067c00f02e2012c0ad8023024e01bc0b08dd10ce2108433a86110a3a033c1b341718022049c0ad8023001e16c47a241658b6200420aec02502bd056e1bb812702b3003c0abcdc30029053e0258d6702c500de0b0800f024e00dc33840c981922c2209ec34f1f3e009c03841119dda0022080c3d5002103de0b9823d02e9033e0c28ae0815f0e5c0b74087866e1f92037c3890b8e024c0578307112901964e1807100bb0d3c0134041832e0022009c5cb0082004c0bc8064801f01bc01280f700ba05740b2800f001221d452a807080bb0174037c06f0161017604380b101ee057409e8a0100b9021e0078009065e03dc0ae80b10282021a063ccc1072d003e058800f00df03dc0ae80c7029e04441cc83971ace07c417a815900d2008c11e83390c222ca2021c3770029003e06380f702b605740588043027a1954088800f014a05640a08e4102e200541bb87f9004601bc038400f82b603dc0ae80c70222055c0b28101033a3a8c01f8e390c221c340848ea3092e39341cb8399196219c406d82d903e607d428f800f019e1c8c1e5817c808703dc0ae804302ca14541cc81f10d0a02c2021c18b1fce02c201cc0430071008e021802281f3010c07c400b8086002a07fc04301fd034602180d080db010c0364035808600d201dc043007502660218098810b010c042405980860162035c04300d5069e021893c834b010c1e94015808600520d1c043107506860218ce6833f010c430419d808621aa0cdc0431c8506460218552831f010c6044189808628c20c3c0430e11060e0218c228303010c7b6417f80861d720bec04309c905ee021893282ef010c4f24175808622ca0b9c04311f505c602189f482df010c4ba416d808627da0b5c04310cd05a6021889082cf010c41b4165808622320b1c04311c1058602188da82bf010c484415d808626320adc043142905660218a5882af010c3d24155808622da0a9c04311a5054602188a4829f010c467414d8086235a0a4c0431329051e0218a5e828b010c4fc41438086259a09fc043143904f602189608277010c4a241398086228209ac04312c904ce021894a825f010c3b54127808624ba092c043109d0476021884c8237010c449411380862262088c04314b9042e021884681f7010c43840f7808603ec50a804306ea258407b888d1cda02c207bc62301ed04060218a151c6e223207dc02501ef010c05888cf01ee008c11e8375020103de0218069018e297452c88811c820052079c0430a6e3c7401140ef8b4e0042063c38b008625841a380430162031c4468e6d1429031e0218381131a0e2c021896106c202c402e8043016228042ee88cf00d208f4011405d8086258452c8d670732233c0f880f70cce1a1200ec043063a00bc18780ed00ba031c011823d01de3e0400e40ef80860c74017830f01da031c011823d00ba0d6437f8e37006903b602188d3119e175446b40c780860c7402e80ed0e12155c063802e81db010c18e87090ba2155c017830f0636041c08a810f006a007410582a51c623c3433385c9120d00be021892f005e012a075c3711d1103a629c800881cf233400440e589360022070c08f057d03665708008810f28e404340a389fe0022046c753001100e649e8ac31b8e04545a5886a804700e401180ec807321fc48c8039140e045404680e080732464051887f011a2554011898101b200e400440d990fe0364461808d1dda0b5c1e4844b1c1a27b206cc023136a2602051c01d01d60236077802392320364011887f011a292a011c0e9072a145407280e700462b5c2a480a281cb03a406c8a4b01ca291c4618f59148503a64aa8a03131e21fa06cc0f3003a036443f80e910ea2602075c87f0216038206cc0eb01b103ce2a7887f068e03ca07cc6f51d4503ce07980d881d30e5407440f3923239b450340ef86ea2602076c9810c462604461891914860dd47bf895481d703a41ca891914062602074c3811301039e073898102822462073c185168600244f680e7004a281c7a38a4281cf039c2e780e59686002432a80a101d227b45218a4b0046061475c8d3f002a125c06e8a06804727b428a80e701ca291c5218b43001203a452585c71d72005419780dd06e635fc116801900463d447b240e98a5e0e3445140e581ca0e2c52540e59686039400440e79686002405b8a4b0126291c4f680e59e46290a070c6ef12a902361ca866b1486370c00a8875011a207206cc38b12a903560218a1881a70a647d64075865e195403a8de080c31734289806080bf017c778402d8bba1bbc11c802c81970c540044001800203ea064c00110bd030e00085b48177000459e40b780022d4205ac001078d) (ReplayFast.packedGroup 6 0x3d1a03ecb4900450016002801480f7012c08982f902ca180a036c06d02260d8401b406d8ac601ec0b180f500d901ee074811280af19fc0ae891c808b001c08980690046011428a801902c2003c0c08f831d760da42108060809b044c33986110186003a00fc515034a012c377838b0269006e08e81150265000e04980b7065e000c03b8655003200041ba801b1ace051c00f862700f9007e19780190caa023c044897d02b1006e0a480731c8200542ab80b5011e25f2002c00f030e3e82001c19300060e1c44e4003830a024c32a80a9001e0014001804d092e01dc69f816f1ace05b2001c019003608e400085750c52000a00dc65501520064330807716ca041c19e814e8033006401180010a6d006628a8001003e05c400280570b9e00643158009035a3d4c00d80df16f6372c742401982e214541b98d7f05d600645bd81c9040a225200fc07b02e601dc0008023003e01ec28a823d067a0fdc08384af0f1205da03dc00f0046000400f8077084e2c6c03d82ad0202111a03dc5510ad206cc6b940778002027c1c5814d001e044c6e180150ff20374038809902aa00460088da680af039404681ad16ee065c79640558cbe0004079404d8caa024c06a80a901c600046b38154800b05c400080050c4e18a403e4005800a05e403b4005809a195405480cf00aa02dc0008005001207bc2a281c907b6015c1b9808b101a02f40cc809c80af321c6c58774800b013406780010c56056c1b98d831afe10dc14d89cd1b161b1401181c9000a15e2026c0cf032e029a01ec49701a20552000c38b001e00f41b7862301d606540b881850caa02940128001009a05b47a380d4800314542e680970de60004403404d804a00f40b88185010e3c8c311803d06de03ac0b881950caa0294057804d05ea02d406b8a7711e9013605c800e807b195401e85cd00ae2b5a01ec04d007a19540528023065e0dcc00782870aa216f46f4818a807b14540538515007a072410880c0807b1454048803d032e01ea01ec0e70012056c01e40c1832e19da043c1451e8e04fa026c377010e0e2c026800f061a02e600a8187176236b40a2408b86e607bc5cb40878caa05c406780b90f6e05f40cb854507b6072404580cd052e021c1b987390c560cd40d688a90e4d02e6067817100ee039c00486270786172c01e8781184215e203bc171019e06c2006c34f002a0e042f8800d1a3d01b600a8023023e00ac4da8023007201b401589b5002a01dc089838106ea00da04fc9e1005501de01c8023005626d46938381107a0532036c1531a4e012a030c185036100ae343802b00c201141c0868700560194030807100720d3c013806d030e17c465680c1026101b61ba8039067a1bbc09c888101fd00ae015810c80cb1a1c1c0837500da019401c86ef0676050c005859280db188c01d4061869e14bc015868700e2009c036807700c207f40c640778d0e01c4013851d06ea01da036c21900d901de01c80b9006e044a036c02b018a1a1c038802700ee17bc12e8007013e01b40178c8480ef1a1c28e803900ee02e4296837881731bbc658814280ef14cc3bb402b86360c2417f802a80cf08e430a83c91e1a008c1ec80f6805700ac06086870172019c038830f063a00e41ba888100ee003c01b80230dde08f40998c2b027502e634685130172081c21140bb8062008a05cc3091139019e015831b073900ae1c0868700ce00aa03bc1550226288c09c4067802a0c74006c039001a012c3778190805700ac343831d00ce17c40c380770b921964288868d1a3e0e8c05d40778a2202e403b8d1e817318844418bae80cf0c7434381870be2005403380b9002a0c7401c86ef06ea04d44af814283230dd409a40b98a3a00e412b8131196d019e18e82f50d0e02e2015c687061e0c7417a8023002a00e40c880671a4e00aa0c8c0b9004606440a68d25028d064601187171eba054a05cc1271eba012a01cc191017200e410b8687031100e63438191017206241c180b9032206244da81a706b20dd40ce800f006e00e4034831d00463d5c75b8f76833b06741ba8191022a047419280b9031226d40d381b59b7e003a0d7c127022a046a0cec375017206440c489b502be03ec0ce82f5026606dc0d781b4836f064405c8189136a069c354800e836b069c01c82b2833b02e40c88a410311064612b8107042614540e381e9069e03142968302831705b42ea814481df15442b58e1f02ca0682061c0230aa215ac6df80fe814714740514059802a03bc01140458162058c02280b102c60e0401d8aad00da05cc058816301860644025810b024e11240db8e41020e00540c58b6500b1062e34682170b2e062a0c8c113021601a4245802302e60404706415d822619543288037805e00da061c19100d2008c01d815d0185064601d815d02e602c40b18381024e07c434681130216012c72080151c1a0f2451d818b879206440118ae31c2505760588163008b12342428044816300ec08980b101d3359c02540b1807601a401180b1018701b40b98101089102c601d81130916012c058802f1e2102c633f87991e21029e04a80088077042c00380a702e602c401d815d01d2030a0aec08502c2062c7a3815c81870214053817306ee008c04a819d0842110c1e48191018612f20cecdcf033900ee058800704be012c00a8f370076))) (q (q (ReplayFast.packedGroup 6 0x2401080250272002c018803b0046063c7af403b8b92155c71884c30136262c42882631e4a237c05940318006002c0a18dad002900961868023000600640a180090042003c0c7805a8033000c010801902c205ec0a08d670271006600480b70b9a1724007802500462d2400c8154804b017402b8022804300240108147003e012c0018135005a0092001c05500050096004804b064a06d40a940218012012c004807301aa145401089db02690086335805f00060154007816d004a01c40438dc3067a019c00a4019806203ba004c06304be00240af801902aa004c5008132803300240af8069004600ec01040098076002400c803d091605ca01ec25f000e049c03480450a3a013200cc25f000e0042004c069004600ec12f801900123a8c37785dd0236041c0878239047a01c40a68ba304062c0a004c06300320d8401d85f900d6045c7f3818500120454029803c801312d472d84950c1e02b47c4800880d701a401185f903521bbc2ee810f047a00f61928399072e3f9c1b280db03a20b54180813703f100660348023007601ac00c8075007a04e203ac0690046003c2a8856b04722b04050403d80d200f2035c03b04be3a8c1fb811d047a004c035406382c6038c01d811700e201a4011806302f6058c071803b1cda1bbc2ee8125020e08f4106815117220d4c05283ed173501be28e80e680c7097c0098010807b0084011403b8076058c12f806302a2004c0bd803d0076018c0a880e300f201ec0b740638076058c1e4806f0a2a018c0bd80750bb901be01d8163054e038c0928e6d002205ea01dc03b0a2a018c037813302be28040aa813300d201f203dc3c907b225740114079861a02ea03ac239047a3d2c0114053823a031c029403b80de00ec07d815f131e0044099403b84be004c01d806f0266263c07d406f80d202ea031c6550126006432f873680bf0dd400040538bba006c19e40478a6a007a021ce6d02d100f60c186ee803f097c01e800d003e13d201ec03d001e032c02180230efe014c28a804702e6014c377810700be1a3c00a8835182d017e1088c3480a705cc0298046808719fc023865101e2010c0b980538dde00340294043801e01fc021403d8702011c007805f00c605d4377800d020e032c213803d0132067c69f820d030a0714040844480c7017c0078f7f008d017e0b18d670225017612f807b02c501464758014808f011c00880470272097c09a83811ace05ea023c38b0276097c0078135008e005479b85d3182e0a1c300883505ea008c1248e2902320b22023c25f026a003c1bb8023008e01440b28e1e80a30f241ec81110265011e0808f2a8067172c3c14017835a3d4c004401380de000600680170026003c0118001002a39742c88dc30b9a068a000c017001e004c0118001010a00cc09f8051008d00ce04280010f3a184419d87f90311005e009802300020214006819b008e0352009c007006612ac00b801280670004007803300ba046a019c033001e04fc02ecdc30085005e007807502ad004e09f800102360524069857f0732144400981f500e100461ba80110006199c02e801700be0e2c093405f8032000c00785c900be3c8c0b9405f8032000c2e1804a802f004400c80030b8601dc006801701aa359c07140178022006400185c3002e19ac03b866700ba003c2e4865f004a01c4106854b0a3a2f5c0b6818b1e2205ba02ec09502f205c40044025821e003c00c8117067a0f2411c8dc31e1a005200bc01100ee006400185c30716051c6b3814880230cbc008800d002e06940c4825f02960d4c0288d4102b1005e006802500220dd400b815502ce054c034848b01f1005e1c58011004a0174034801680bb05a40a3807300ba2314038405d8ff20562008c38b06ea00442fc8025001e0174693802300be1744792818680bf0cf419d861113b20aa43ce8397029101760068d67030500461c5801080b308e411e8bdd004500462fc80ed0021014e0bb811502d501460d7813e8023003c012800d02aa067c008801502ce05fc1b08e390c2a0cf47d08327065200fc7048375075a054405f86fb020a0e5a008c00d004a067c0aa832f04c63d440088070809314740d8402586ea058c08980e9001a02c428e815f02160e6403481790046122c6c8849702e606ac74e4005850e001200bcd27004500365e08051002e0034324870708fe28ec6a98f25070201a42d0400d80a201c400b805d11020e040c3800c802f139c5b280510932009409180fd002e2b14130802580a60144096849f004a0144029812d0a2a28ec19f83e31196196432b8dab16f6020c024825080a7192402981ef0155014e028814b0c861264029833111c501462888bc10f1212640118051024604ac02f800f14760f241ef806310a2096c70f80590916166446f807880bf1b4401280890f1201440958d8f093228ec19f8b4f020602ac268805f0692269a044c0511e420f2402880250046003c09e80ee80a3258c01280510792003c077802280a302243c4825f011601444b1864902961c1c09483b506a62362045c08b00a31e240288a3a81171e244b1812102961c1c0948351076a26aa044c0190f12258c32a80c900a1021e0438107041a14540e3818502e204d47f3804a810f10fc0078087084e22ec79380811665021e00780d5020e05b410685151f0e) (ReplayFast.packedGroup 4 0x4cc071800301f6263c0af40078012003c00180070baa002c00b812f023a058471c801b1c6e3a8c084832713b200fc1e780bf0c021bec08240178012004e0008010801700240018007001e17543ce8f191e4619d430884210a3a0d9c0c280d8800f003c0a4811b0016050c5ac814d1cda001a005c1490002005a001c0210006007c0058149027e051400980179ace0532009c0130286049c2ee823900320bd400780170046172c1bb8051059500660098143024e1bbc08385dd0472052428a839b03e207340e38091030a003c7a38041002e008c39c873e802f05947b9400b801e002c01180210baa05942fe400b8042002c03b80030a2a00640b9813b02ea24a47f381850b9600cc00b8e67035900662ea851500323c643388f230cea1084308851d00c20d9a00cc077027209242e585d50e7e15ec01483c90cea3cac037400b854e0044005800302de008428a817b001e17541458d470b7a16fc5cf861308421474030836a8017003c7ac80208007002c00c8003005a001a001c00f001600640018021001200941458037006200ec0a480591a6500ee1318009007615342a880231e4a237c070403b801600842ea8dd68063003c1c98014804b003c00c800901da00840058019029a044c4948515012a3c6421080a30ce9002e001801902f6)) (q (ReplayFast.packedGroup 3 0x51c09a830d009617242ee82391c620054004800e800b05b406a800f000a008c61581a1000f01940004005801e007c00080070e660ddc0024007803e051c0048007002900260a9869f0516002a003c8810001000e00a81871b59000600480070096004c0018009000e066c377813507160002009c0090006001c025819b0dde002e0088134800f011c001800702c6060c00b86ef02f5001e0048003000e002c00b8013005e049c00186750a3a02c2009c00f0026006c2ea8018803739b40a140198ce2184471c4013801e046c08e803502d63f9c4948f190cea061402784210091002e004800a800f0024003800b8026) (q (ReplayFast.packedGroup 2 0x401c800b000a17e419e8011028604e407f88810005002e192833b00720002004c0010056290417a801d0c020016000834f000a000401384ad00e10016000800500120dec0a340098cd6001402f8010800b012c09a80d5008604d40028009005a012a004c009004604d402581a10bb9002600080050d02) (ReplayFast.packedGroup 1 0xc326800080070d54000c00d000e000400285f90012007c001801102c1000e02b806d004500060008065008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28925 : (runProg 6 (evenMask 217) (s28925,get4 s28925 0) p28925).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h84 h90 h91 h94 h95 h100 h104 h107 h108 h112 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s28925 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4848 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z784 u48 48),Z5774,(R Z784 u48 48),(R Z784 u48 48)⟩,⟨(R Z1789 u43 43),Z6753,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨Z247,Z5046,Z247,Z247⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5992 u28 28),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2022 71),(R Z6936 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u65 Z424 65),(R Z5376 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1205 u20 20),(R Z6226 u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2344,Z7587,Z2344,Z2344⟩,Z3546⟩,⟨⟨(R Z597 u108 108),Z5641,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u95 (R u91 Z1586 91) 95),Z6492,(R u95 (R u91 Z1586 91) 95),(R u95 (R u91 Z1586 91) 95)⟩,Z2619,Z4542⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4894 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),Z5826,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z6778,Z1871,Z1871⟩,(R u121 Z2958 121)⟩,⟨⟨(R Z298 u69 69),Z5233,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1073 u69 69) u117 117),Z6044,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7080 u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3351⟩,⟨⟨Z470,(R Z5410 u90 90),Z470,Z470⟩,⟨Z1228,Z6296,Z1228,Z1228⟩,⟨Z2417,(R Z7799 u108 108),Z2417,Z2417⟩,Z3725⟩,⟨⟨(R Z647 u69 69),(R Z5660 u100 100),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u95 Z1640 95),(R Z6546 u28 28),(R u95 Z1640 95),(R u95 Z1640 95)⟩,(R Z2665 u123 123),(R Z4709 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4947 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z891 84),(R Z5857 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1931,(R (R Z6844 u28 28) u108 108),Z1931,Z1931⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z327 71),Z5291,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1112,(R Z6096 u116 116),Z1112,Z1112⟩,⟨(R Z2186 u108 108),(R Z7198 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3390⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z5531 u100 100),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u95 (R u91 Z1372 91) 95),Z6354,(R u95 (R u91 Z1372 91) 95),(R u95 (R u91 Z1372 91) 95)⟩,(R u112 (R u104 Z2488 104) 112),Z3895⟩,⟨⟨Z689,(R Z5693 u100 100),Z689,Z689⟩,⟨(R u65 Z1701 65),Z6644,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4768 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5006,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z950 84),Z5954,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1975,Z6887,Z1975,Z1975⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z363 71),(R Z5350 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),Z6172,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2265 u43 43) u48 48),(R Z7333 u28 28),(R (R Z2265 u43 43) u48 48),(R (R Z2265 u43 43) u48 48)⟩,Z3471⟩,⟨⟨Z559,(R Z5582 u117 117),Z559,Z559⟩,⟨Z1447,Z6424,Z1447,Z1447⟩,(R Z2556 u117 117),(R Z4295 u90 90)⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z5712,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1744,(R Z6721 u28 28),Z1744,Z1744⟩,Z2851,Z4816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4862,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z795,Z5778,Z795,Z795⟩,⟨(R u107 Z1808 107),(R Z6760 u108 108),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u104 Z2924 104)⟩,⟨⟨Z270,Z5050,Z270,Z270⟩,⟨Z1025,Z6008,Z1025,Z1025⟩,⟨(R u112 (R u104 Z2064 104) 112),(R Z7020 u116 116),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,(R u126 (R u112 Z3304 112) 126)⟩,⟨⟨Z446,(R Z5380 u90 90),Z446,Z446⟩,⟨(R u84 Z1213 84),Z6236,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R (R Z7593 u28 28) u108 108),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3613⟩,⟨⟨Z605,Z5646,Z605,Z605⟩,⟨(R u95 (R u91 Z1591 91) 95),Z6508,(R u95 (R u91 Z1591 91) 95),(R u95 (R u91 Z1591 91) 95)⟩,Z2626,Z4631⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4898 u117 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z845 65),Z5830,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,(R Z6791 u116 116),Z1893,Z1893⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z306 7),(R Z5248 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,Z6056,Z1077,Z1077⟩,⟨(R u121 Z2128 121),Z7122,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3357⟩,⟨⟨Z481,(R (R Z5414 u90 90) u117 117),Z481,Z481⟩,⟨(R u57 Z1245 57),Z6308,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u112 Z2430 112),(R Z7827 u108 108),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3750⟩,⟨⟨Z652,(R Z5666 u100 100),Z652,Z652⟩,⟨Z1659,(R (R Z6562 u28 28) u116 116),Z1659,Z1659⟩,Z2671,(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4951 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z903 84),Z5861,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z6861 u116 116),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,(R (R Z3119 u116 116) u123 123)⟩,⟨⟨(R u71 Z331 71),Z5305,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1123 u94 94),Z6114,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u107 Z2230 107),(R Z7234 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3422⟩,⟨⟨(R u107 Z526 107),Z5548,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u91 Z1381 91),(R Z6364 u28 28),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u112 (R u104 Z2500 104) 112),(R Z4002 u100 100)⟩,⟨⟨(R Z702 u94 94),(R Z5697 u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1712,Z6652,Z1712,Z1712⟩,(R u126 Z2815 126),Z4782⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5013,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z998 84),Z5964,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1993 7),(R Z6891 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5357 u90 90) u100 100),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1167 71),Z6184,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,(R Z7379 u108 108),Z2295,Z2295⟩,Z3491⟩,⟨⟨Z574,(R Z5588 u100 100),Z574,Z574⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R Z6444 u116 116),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4410⟩,⟨⟨(R u71 Z746 71),Z5729,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1757,Z6732,Z1757,Z1757⟩,Z2859,Z4824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4866,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u112 Z799 112),Z5782,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1822,Z6765,Z1822,Z1822⟩,(R u57 Z2941 57)⟩,⟨⟨Z290,Z5054,Z290,Z290⟩,⟨Z1044,(R Z6022 u116 116),Z1044,Z1044⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z7049 u108 108),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,Z3319⟩,⟨⟨Z457,(R Z5396 u90 90),Z457,Z457⟩,⟨(R u84 Z1220 84),Z6252,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z7696 u28 28),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3644⟩,⟨⟨Z621,Z5650,Z621,Z621⟩,⟨(R u95 (R u91 Z1598 91) 95),Z6524,(R u95 (R u91 Z1598 91) 95),(R u95 (R u91 Z1598 91) 95)⟩,(R Z2634 u179 179),Z4639⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4903,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),(R Z5834 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1899,(R Z6808 u28 28),Z1899,Z1899⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z314 7),(R Z5257 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z6064 u28 28),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7156 u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3375⟩,⟨⟨(R Z489 u90 90),(R Z5509 u100 100),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6328,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u112 (R u107 Z2434 107) 112),(R (R Z7849 u108 108) u116 116),(R u112 (R u107 Z2434 107) 112),(R u112 (R u107 Z2434 107) 112)⟩,Z3800⟩,⟨⟨Z663,(R Z5670 u100 100),Z663,Z663⟩,⟨(R u1 Z1677 1),Z6602,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2678,Z4737⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4991 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,(R Z5865 u117 117),Z917,Z917⟩,⟨(R u104 Z1954 104),(R Z6867 u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨(R u7 Z335 7),(R Z5309 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1128 u94 94),(R Z6130 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z7275,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3428⟩,⟨⟨Z546,Z5564,Z546,Z546⟩,⟨(R u91 Z1426 91),(R Z6394 u116 116),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u57 Z2512 57),Z4011⟩,⟨⟨(R u7 Z707 7),(R Z5701 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1720,(R (R Z6694 u108 108) u116 116),Z1720,Z1720⟩,Z2825,(R Z4789 u90 90)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5019,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1004 84),Z5974,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6897 u108 108),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R (R (R (R Z3233 u31 31) u61 61) u64 64) u191 191)⟩,⟨⟨Z387,(R (R Z5361 u90 90) u100 100),Z387,Z387⟩,⟨(R u71 Z1174 71),Z6202,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7477 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3503⟩,⟨⟨Z583,(R Z5596 u100 100),Z583,Z583⟩,⟨(R u95 Z1487 95),Z6452,(R u95 Z1487 95),(R u95 Z1487 95)⟩,Z2605,(R Z4469 u100 100)⟩,⟨⟨Z758,Z5744,Z758,Z758⟩,⟨(R Z1761 u100 100),Z6742,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R Z2873 u117 117),Z4836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4890 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u112 Z804 112),Z5786,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1832,Z6772,Z1832,Z1832⟩,(R u121 Z2950 121)⟩,⟨⟨(R Z294 u69 69),(R Z5206 u90 90),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1054,Z6032,Z1054,Z1054⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7072 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3323⟩,⟨⟨Z461,(R Z5406 u90 90),Z461,Z461⟩,⟨Z1224,Z6272,Z1224,Z1224⟩,⟨(R u126 Z2393 126),(R (R Z7752 u28 28) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3651⟩,⟨⟨Z635,(R Z5655 u100 100),Z635,Z635⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z6538 u28 28),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,(R (R Z2660 u116 116) u123 123),(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4940 u90 90) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z864,(R Z5853 u117 117),Z864,Z864⟩,⟨(R (R Z1921 u69 69) u117 117),Z6832,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z319 71),Z5276,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,Z6080,Z1103,Z1103⟩,⟨Z2171,Z7176,Z2171,Z2171⟩,Z3384⟩,⟨⟨Z493,(R Z5526 u100 100),Z493,Z493⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6344 u116 116),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u107 Z2439 107),Z3825⟩,⟨⟨Z679,(R (R Z5683 u100 100) u117 117),Z679,Z679⟩,⟨(R u65 Z1694 65),(R Z6622 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2735,Z4746⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4999 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5869 u117 117),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u104 Z1963 104),(R Z6880 u108 108),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z340 7),(R Z5330 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R Z6154 u108 108),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2257,(R Z7305 u116 116),Z2257,Z2257⟩,Z3445⟩,⟨⟨Z551,Z5578,Z551,Z551⟩,⟨(R u84 Z1437 84),Z6408,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u121 Z2541 121),Z4103⟩,⟨⟨(R u7 Z720 7),(R Z5705 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,(R Z6710 u116 116),Z1729,Z1729⟩,Z2833,(R (R Z4795 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5042,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1013 84),Z5984,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2016 71),Z6920,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z3258 u123 123)⟩,⟨⟨(R u65 Z415 65),(R (R Z5369 u90 90) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1197,Z6212,Z1197,Z1197⟩,⟨Z2332,(R Z7553 u108 108),Z2332,Z2332⟩,Z3519⟩,⟨⟨Z593,(R Z5628 u117 117),Z593,Z593⟩,⟨(R u95 Z1582 95),Z6472,(R u95 Z1582 95),(R u95 Z1582 95)⟩,Z2611,(R Z4495 u100 100)⟩,⟨⟨(R Z780 u48 48),Z5752,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1765,Z6748,Z1765,Z1765⟩,Z2878,(R Z4844 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4849,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z785,(R Z5775 u117 117),Z785,Z785⟩,⟨(R Z1790 u43 43),(R Z6754 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨Z267,(R Z5047 u117 117),Z267,Z267⟩,⟨(R (R u84 Z1021 84) u116 116),Z5998,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2023 71),(R Z6961 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u65 Z431 65),(R Z5377 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1207 u20 20),(R Z6228 u116 116),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2345,(R Z7589 u28 28),Z2345,Z2345⟩,Z3547⟩,⟨⟨(R Z598 u108 108),(R Z5643 u117 117),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u95 Z1588 95),(R Z6494 u28 28),(R u95 Z1588 95),(R u95 Z1588 95)⟩,Z2620,Z4571⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4895,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),Z5827,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1874,(R Z6783 u28 28),Z1874,Z1874⟩,(R u121 Z2959 121)⟩,⟨⟨(R u7 Z302 7),(R Z5235 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1074 u69 69) u117 117),Z6046,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7089,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3352⟩,⟨⟨Z473,(R Z5411 u90 90),Z473,Z473⟩,⟨Z1232,Z6298,Z1232,Z1232⟩,⟨(R (R Z2423 u43 43) u48 48),(R Z7801 u116 116),(R (R Z2423 u43 43) u48 48),(R (R Z2423 u43 43) u48 48)⟩,Z3727⟩,⟨⟨(R Z649 u69 69),(R Z5661 u100 100),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1649,(R Z6548 u28 28),Z1649,Z1649⟩,Z2667,(R Z4710 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4948 u90 90) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z894 84),(R Z5858 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R Z6846 u28 28) u116 116),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z328 71),Z5301,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1114,Z6100,Z1114,Z1114⟩,⟨Z2187,(R Z7200 u116 116),Z2187,Z2187⟩,Z3412⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z5539,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u95 (R u91 Z1373 91) 95),Z6356,(R u95 (R u91 Z1373 91) 95),(R u95 (R u91 Z1373 91) 95)⟩,(R u112 (R u104 Z2489 104) 112),Z3955⟩,⟨⟨Z693,(R (R Z5694 u100 100) u117 117),Z693,Z693⟩,⟨(R u65 Z1703 65),(R Z6646 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2809 126),(R Z4772 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5008 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5956,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1977,Z6888,Z1977,Z1977⟩,(R u126 Z3204 126)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5352 u90 90) u100 100),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1161 71),Z6176,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2266 u43 43),(R (R Z7358 u28 28) u108 108),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3472⟩,⟨⟨Z561,(R Z5583 u117 117),Z561,Z561⟩,⟨Z1464,Z6428,Z1464,Z1464⟩,Z2560,(R (R Z4298 u90 90) u117 117)⟩,⟨⟨(R u71 Z740 71),Z5714,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1746,Z6724,Z1746,Z1746⟩,Z2856,Z4820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4863,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z796,(R Z5779 u117 117),Z796,Z796⟩,⟨(R Z1814 u100 100),(R Z6762 u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2926 u116 116)⟩,⟨⟨Z287,(R Z5051 u117 117),Z287,Z287⟩,⟨Z1032,(R Z6014 u108 108),Z1032,Z1032⟩,⟨(R u112 (R u104 Z2070 104) 112),(R Z7025 u116 116),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,(R u126 Z3305 126)⟩,⟨⟨Z452,(R Z5381 u90 90),Z452,Z452⟩,⟨(R u84 Z1215 84),Z6240,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u126 Z2380 126),(R Z7594 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3632⟩,⟨⟨Z609,(R Z5647 u117 117),Z609,Z609⟩,⟨(R u95 (R u91 Z1592 91) 95),Z6512,(R u95 (R u91 Z1592 91) 95),(R u95 (R u91 Z1592 91) 95)⟩,Z2630,(R Z4633 u117 117)⟩⟩,⟨⟨⟨Z35,(R Z4899 u117 117),Z35,Z35⟩,⟨(R u65 Z847 65),Z5831,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,Z6799,Z1894,Z1894⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z308 7),(R Z5250 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1079,Z6058,Z1079,Z1079⟩,⟨Z2136,(R (R Z7133 u28 28) u108 108),Z2136,Z2136⟩,Z3359⟩,⟨⟨Z484,(R Z5415 u90 90),Z484,Z484⟩,⟨(R u57 Z1253 57),(R Z6312 u28 28),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u112 Z2431 112),(R (R Z7828 u108 108) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3752⟩,⟨⟨Z653,(R Z5667 u100 100),Z653,Z653⟩,⟨(R u1 Z1663 1),(R (R Z6564 u28 28) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2672,(R Z4719 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4969,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z906 84),Z5862,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 Z1951 104),Z6863,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R (R Z3120 u108 108) u123 123)⟩,⟨⟨(R u71 Z332 71),Z5306,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1124 u94 94),Z6124,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u107 Z2233 107),(R Z7244 u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3424⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z5549,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R u95 (R u91 Z1384 91) 95),Z6380,(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,(R u112 (R Z2503 u108 108) 112),Z4006⟩,⟨⟨(R Z703 u94 94),(R (R Z5698 u100 100) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1714,Z6664,Z1714,Z1714⟩,(R u126 Z2816 126),(R Z4785 u90 90)⟩⟩,⟨⟨⟨Z163,Z5015,Z163,Z163⟩,⟨(R u84 Z999 84),Z5968,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1995 7),Z6893,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3211⟩,⟨⟨(R u71 Z368 71),(R (R Z5358 u90 90) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z6188,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2310,(R Z7413 u28 28),Z2310,Z2310⟩,Z3498⟩,⟨⟨Z575,(R Z5592 u100 100),Z575,Z575⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6446,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4413⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z5730,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1758,Z6733,Z1758,Z1758⟩,Z2860,Z4825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4867,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u112 Z800 112),(R Z5783 u117 117),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1826,Z6767,Z1826,Z1826⟩,(R u57 Z2946 57)⟩,⟨⟨Z291,Z5056,Z291,Z291⟩,⟨Z1046,(R Z6024 u116 116),Z1046,Z1046⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z7051 u116 116),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,Z3320⟩,⟨⟨Z458,(R Z5403 u90 90),Z458,Z458⟩,⟨(R u84 Z1221 84),(R Z6256 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z7732 u116 116),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3645⟩,⟨⟨Z628,Z5651,Z628,Z628⟩,⟨(R u95 Z1603 95),(R Z6526 u116 116),(R u95 Z1603 95),(R u95 Z1603 95)⟩,Z2651,Z4643⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4929,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),Z5835,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1902,(R Z6814 u108 108),Z1902,Z1902⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z315 7),Z5266,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6070,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7159 u108 108),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3376⟩,⟨⟨(R Z490 u90 90),Z5519,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6336 u108 108),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u112 Z2435 112),Z3821⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5671 u100 100),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1678 1),Z6606,(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2680,(R Z4739 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4992 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z938 u20 20) u27 27),Z5866,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1956,(R Z6870 u108 108),Z1956,Z1956⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u7 Z336 7),Z5310,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,(R Z6132 u28 28),Z1129,Z1129⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R Z7288 u108 108) u116 116),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3430⟩,⟨⟨Z547,Z5574,Z547,Z547⟩,⟨(R u91 (R u84 Z1428 84) 91),(R Z6396 u116 116),(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,(R u57 Z2515 57),Z4018⟩,⟨⟨(R u7 Z710 7),(R (R Z5702 u100 100) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1723,(R Z6700 u108 108),Z1723,Z1723⟩,Z2826,(R Z4791 u90 90)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5020,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1007 84),Z5976,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6898,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R (R (R (R Z3234 u31 31) u61 61) u64 64) u191 191)⟩,⟨⟨(R u1 Z389 1),(R (R Z5362 u90 90) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z6204,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7486 u116 116),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3505⟩,⟨⟨Z584,(R Z5597 u100 100),Z584,Z584⟩,⟨(R Z1498 u94 94),(R Z6456 u28 28),(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R Z2607 u116 116),(R Z4471 u100 100)⟩,⟨⟨Z761,Z5745,Z761,Z761⟩,⟨(R Z1762 u100 100),(R Z6744 u108 108),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2874 u117 117),(R Z4838 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4891,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z805,Z5787,Z805,Z805⟩,⟨Z1833,Z6773,Z1833,Z1833⟩,(R u121 Z2951 121)⟩,⟨⟨(R Z295 u69 69),(R Z5207 u90 90),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1060,Z6036,Z1060,Z1060⟩,⟨(R u121 Z2115 121),Z7076,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3324⟩,⟨⟨Z462,(R Z5407 u90 90),Z462,Z462⟩,⟨(R u84 Z1225 84),Z6284,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u126 Z2394 126),(R Z7753 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3661⟩,⟨⟨Z641,(R Z5657 u100 100),Z641,Z641⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6540 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R (R Z2661 u116 116) u123 123),Z4699⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4941 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z873,Z5854,Z873,Z873⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6835 u108 108),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z3071⟩,⟨⟨(R u71 Z320 71),Z5287,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1105,(R Z6086 u108 108),Z1105,Z1105⟩,⟨Z2180,(R Z7178 u28 28),Z2180,Z2180⟩,Z3385⟩,⟨⟨(R Z514 u27 27),(R (R Z5528 u100 100) u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6346,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u107 Z2440 107),Z3854⟩,⟨⟨Z680,(R Z5684 u100 100),Z680,Z680⟩,⟨(R u65 Z1695 65),Z6628,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4748⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5000 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z5870 u117 117),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R u104 Z1965 104),Z6884,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z342 7),(R Z5338 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),(R Z6162 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2258,Z7320,Z2258,Z2258⟩,Z3446⟩,⟨⟨Z553,Z5579,Z553,Z553⟩,⟨(R u84 Z1438 84),(R Z6410 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u121 Z2542 121),Z4115⟩,⟨⟨(R u7 Z723 7),(R Z5706 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1730,Z6713,Z1730,Z1730⟩,Z2836,(R Z4796 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5043 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1017 84),Z5986,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2018 71),(R Z6922 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u65 Z418 65),(R Z5371 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1198,(R Z6218 u108 108),Z1198,Z1198⟩,⟨Z2334,(R Z7563 u108 108),Z2334,Z2334⟩,Z3521⟩,⟨⟨(R Z594 u108 108),Z5630,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u95 Z1583 95),(R Z6480 u108 108),(R u95 Z1583 95),(R u95 Z1583 95)⟩,(R Z2612 u116 116),(R Z4502 u100 100)⟩,⟨⟨(R Z781 u48 48),Z5765,(R Z781 u48 48),(R Z781 u48 48)⟩,⟨Z1771,Z6749,Z1771,Z1771⟩,Z2885,(R (R Z4845 u100 100) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4857,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u112 Z788 112),Z5776,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R Z1791 u43 43),Z6757,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u104 Z2914 104)⟩,⟨⟨Z268,Z5048,Z268,Z268⟩,⟨(R (R u84 Z1022 84) u116 116),Z6002,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u112 (R u104 Z2058 104) 112),(R Z7000 u28 28),(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,(R u126 (R u112 Z3302 112) 126)⟩,⟨⟨Z436,(R (R Z5378 u90 90) u117 117),Z436,Z436⟩,⟨(R u84 Z1209 84),Z6230,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2346,(R Z7590 u28 28),Z2346,Z2346⟩,Z3548⟩,⟨⟨Z599,Z5644,Z599,Z599⟩,⟨(R u95 Z1589 95),(R Z6496 u28 28),(R u95 Z1589 95),(R u95 Z1589 95)⟩,Z2623,Z4583⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4896,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R Z5828 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1877,Z6786,Z1877,Z1877⟩,(R u121 Z2960 121)⟩,⟨⟨(R u7 Z304 7),Z5245,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1075 u69 69) u117 117),Z6052,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7097 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3353⟩,⟨⟨Z477,(R (R Z5412 u90 90) u117 117),Z477,Z477⟩,⟨(R u57 Z1242 57),Z6300,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 (R u107 Z2428 107) 112),(R Z7812 u108 108),(R u112 (R u107 Z2428 107) 112),(R u112 (R u107 Z2428 107) 112)⟩,Z3729⟩,⟨⟨(R Z650 u69 69),(R Z5662 u100 100),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1650,(R (R Z6554 u28 28) u108 108),Z1650,Z1650⟩,Z2668,(R Z4713 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4949 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z897,(R Z5859 u117 117),Z897,Z897⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6856,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z329 71),(R Z5303 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1118,Z6104,Z1118,Z1118⟩,⟨(R Z2188 u108 108),(R Z7211 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3413⟩,⟨⟨(R u91 Z522 91),Z5540,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u95 (R u91 Z1378 91) 95),Z6358,(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,(R u112 Z2490 112),Z3974⟩,⟨⟨(R Z699 u94 94),(R Z5695 u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1704 65),(R Z6648 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2812 126),Z4774⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5009,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z958 91),Z5958,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1990 7),Z6889,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z365 71),(R (R Z5353 u90 90) u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z6180,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R (R Z2267 u43 43) u48 48),(R Z7359 u28 28),(R (R Z2267 u43 43) u48 48),(R (R Z2267 u43 43) u48 48)⟩,Z3473⟩,⟨⟨Z564,Z5584,Z564,Z564⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z6440,(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,Z2576,(R Z4307 u90 90)⟩,⟨⟨(R u71 Z742 71),Z5715,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1755,(R Z6727 u108 108),Z1755,Z1755⟩,Z2857,Z4821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4864 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u112 Z797 112),Z5780,(R u112 Z797 112),(R u112 Z797 112)⟩,⟨Z1820,Z6763,Z1820,Z1820⟩,(R u57 Z2939 57)⟩,⟨⟨Z288,(R Z5052 u117 117),Z288,Z288⟩,⟨Z1038,(R Z6016 u108 108),Z1038,Z1038⟩,⟨(R u112 (R u104 Z2071 104) 112),Z7038,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,(R u126 (R u112 Z3306 112) 126)⟩,⟨⟨Z453,(R (R Z5393 u90 90) u117 117),Z453,Z453⟩,⟨Z1217,Z6244,Z1217,Z1217⟩,⟨(R u126 Z2382 126),(R (R Z7595 u28 28) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3641⟩,⟨⟨Z615,(R Z5648 u117 117),Z615,Z615⟩,⟨(R u95 Z1595 95),(R Z6518 u108 108),(R u95 Z1595 95),(R u95 Z1595 95)⟩,Z2631,Z4637⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4901,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),(R Z5832 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1895,(R Z6802 u108 108),Z1895,Z1895⟩,(R (R u121 Z2964 121) u123 123)⟩,⟨⟨(R u7 Z311 7),(R Z5255 u100 100),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1082,Z6060,Z1082,Z1082⟩,⟨Z2140,(R Z7136 u28 28),Z2140,Z2140⟩,Z3372⟩,⟨⟨(R Z487 u90 90),(R Z5416 u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u57 Z1254 57),Z6318,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u112 (R u107 Z2432 107) 112),(R Z7830 u116 116),(R u112 (R u107 Z2432 107) 112),(R u112 (R u107 Z2432 107) 112)⟩,Z3756⟩,⟨⟨Z654,(R (R Z5668 u100 100) u117 117),Z654,Z654⟩,⟨(R u1 Z1666 1),(R Z6566 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2674,Z4723⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4977,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z909,(R Z5863 u117 117),Z909,Z909⟩,⟨(R u104 Z1952 104),(R Z6865 u108 108),(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R (R (R Z3121 u108 108) u116 116) u123 123)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5307 u117 117),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1126 u94 94),Z6126,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R Z7253 u28 28) u108 108),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3425⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z5562 u117 117),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z6386 u108 108),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,Z2507,Z4009⟩,⟨⟨(R Z704 u94 94),(R Z5699 u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1715,(R Z6668 u116 116),Z1715,Z1715⟩,(R u126 Z2818 126),(R Z4786 u90 90)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5016,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1001 84),Z5970,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1996 7),Z6894,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3228⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z5359 u90 90) u100 100) u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1171 71),Z6192,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2313,(R Z7470 u108 108),Z2313,Z2313⟩,Z3500⟩,⟨⟨Z577,(R (R Z5594 u100 100) u117 117),Z577,Z577⟩,⟨(R u95 Z1484 95),Z6448,(R u95 Z1484 95),(R u95 Z1484 95)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4415⟩,⟨⟨(R u71 Z749 71),Z5741,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1759 u100 100),(R Z6738 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2868,(R Z4826 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u112 Z802 112),(R Z5784 u117 117),(R u112 Z802 112),(R u112 Z802 112)⟩,⟨Z1827,Z6768,Z1827,Z1827⟩,(R u57 Z2947 57)⟩,⟨⟨Z292,(R (R Z5196 u90 90) u100 100),Z292,Z292⟩,⟨Z1047,Z6026,Z1047,Z1047⟩,⟨Z2083,Z7053,Z2083,Z2083⟩,Z3321⟩,⟨⟨Z459,(R (R Z5404 u90 90) u117 117),Z459,Z459⟩,⟨Z1222,Z6264,Z1222,Z1222⟩,⟨(R u126 (R u112 Z2390 112) 126),(R (R Z7746 u28 28) u116 116),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3647⟩,⟨⟨Z631,Z5652,Z631,Z631⟩,⟨Z1606,(R Z6528 u116 116),Z1606,Z1606⟩,Z2655,Z4646⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4932,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),Z5836,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1919 u69 69),Z6818,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z316 7),Z5274,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6074,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z7168 u108 108) u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3380⟩,⟨⟨(R Z491 u90 90),(R Z5521 u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1279 121),Z6340,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u112 Z2437 112),Z3823⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5681 u100 100),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1689 65),(R Z6614 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2683,Z4741⟩⟩,⟨⟨⟨Z88,(R Z4996 u100 100),Z88,Z88⟩,⟨(R Z940 u20 20),Z5867,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1957,(R Z6872 u116 116),Z1957,Z1957⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u7 Z337 7),Z5311,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),Z6138,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R u107 Z2241 107) u123 123),Z7295,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3441⟩,⟨⟨Z548,Z5575,Z548,Z548⟩,⟨(R u91 (R u84 Z1429 84) 91),Z6400,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,(R u57 Z2518 57),Z4038⟩,⟨⟨(R u7 Z714 7),(R (R Z5703 u100 100) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1724,(R Z6704 u116 116),Z1724,Z1724⟩,Z2827,(R Z4793 u90 90)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z5033,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1008 84),Z5978,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6899 u116 116),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R (R (R (R Z3235 u31 31) u61 61) u64 64) u191 191)⟩,⟨⟨(R u1 Z392 1),(R Z5363 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,Z6206,Z1182,Z1182⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7491 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3506⟩,⟨⟨Z586,Z5606,Z586,Z586⟩,⟨(R u95 (R u91 Z1580 91) 95),Z6464,(R u95 (R u91 Z1580 91) 95),(R u95 (R u91 Z1580 91) 95)⟩,(R Z2608 u116 116),(R Z4474 u100 100)⟩,⟨⟨Z770,(R Z5748 u117 117),Z770,Z770⟩,⟨Z1763,Z6745,Z1763,Z1763⟩,(R Z2875 u117 117),(R Z4839 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4892,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,Z5788,Z811,Z811⟩,⟨Z1834,(R Z6775 u108 108),Z1834,Z1834⟩,(R u121 Z2952 121)⟩,⟨⟨(R Z296 u69 69),(R Z5223 u100 100),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1070 u69 69),Z6038,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u121 Z2117 121),(R Z7078 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3326⟩,⟨⟨Z464,(R (R Z5408 u90 90) u117 117),Z464,Z464⟩,⟨(R u84 Z1226 84),(R Z6288 u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2401,(R (R (R Z7764 u28 28) u108 108) u116 116),Z2401,Z2401⟩,Z3663⟩,⟨⟨Z644,(R Z5658 u100 100),Z644,Z644⟩,⟨(R u95 Z1637 95),(R Z6542 u28 28),(R u95 Z1637 95),(R u95 Z1637 95)⟩,(R (R Z2663 u116 116) u123 123),Z4703⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4944 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z882,Z5855,Z882,Z882⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6840 u28 28),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,Z3079⟩,⟨⟨(R u71 Z321 71),(R Z5288 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,Z6092,Z1108,Z1108⟩,⟨(R Z2183 u108 108),(R Z7184 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3386⟩,⟨⟨(R Z515 u43 43),(R Z5529 u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6348,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u107 Z2444 107),Z3866⟩,⟨⟨Z683,(R Z5685 u100 100),Z683,Z683⟩,⟨(R u65 Z1698 65),Z6632,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4749⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5001 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z947 84),(R Z5871 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 Z1966 104),Z6885,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z361 71),(R (R Z5340 u90 90) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R Z6164 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2262,(R Z7322 u28 28),Z2262,Z2262⟩,Z3469⟩,⟨⟨Z555,Z5580,Z555,Z555⟩,⟨Z1439,(R Z6412 u28 28),Z1439,Z1439⟩,(R u121 Z2547 121),Z4245⟩,⟨⟨(R u71 Z733 71),(R Z5707 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1734,Z6715,Z1734,Z1734⟩,Z2839,(R Z4797 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5044,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5988,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2019 71),Z6926,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3292 126)⟩,⟨⟨(R u65 Z421 65),(R Z5372 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1202,(R Z6220 u108 108),Z1202,Z1202⟩,⟨Z2336,(R Z7568 u28 28),Z2336,Z2336⟩,Z3524⟩,⟨⟨(R Z595 u108 108),Z5638,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u95 (R u91 Z1584 91) 95),Z6484,(R u95 (R u91 Z1584 91) 95),(R u95 (R u91 Z1584 91) 95)⟩,Z2613,(R Z4505 u100 100)⟩,⟨⟨(R Z782 u48 48),Z5766,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R Z1787 u43 43),Z6750,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z4846 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4860,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u112 Z794 112),Z5777,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u107 Z1805 107),Z6758,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u104 Z2920 104)⟩,⟨⟨Z269,Z5049,Z269,Z269⟩,⟨Z1023,Z6004,Z1023,Z1023⟩,⟨(R u104 Z2059 104),Z7009,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u126 Z3303 126)⟩,⟨⟨Z440,(R Z5379 u90 90),Z440,Z440⟩,⟨Z1212,Z6232,Z1212,Z1212⟩,⟨Z2347,(R Z7591 u28 28),Z2347,Z2347⟩,Z3550⟩,⟨⟨Z602,Z5645,Z602,Z602⟩,⟨(R u95 (R u91 Z1590 91) 95),Z6504,(R u95 (R u91 Z1590 91) 95),(R u95 (R u91 Z1590 91) 95)⟩,Z2625,Z4630⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4897,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),Z5829,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,(R Z6789 u108 108),Z1879,Z1879⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z305 7),(R Z5247 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,Z6054,Z1076,Z1076⟩,⟨(R u121 Z2126 121),Z7112,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3355⟩,⟨⟨Z479,(R (R Z5413 u90 90) u117 117),Z479,Z479⟩,⟨(R u57 Z1244 57),Z6304,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u112 Z2429 112),(R (R Z7813 u108 108) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3732⟩,⟨⟨(R Z651 u69 69),(R Z5664 u100 100),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1658 u94 94),(R Z6560 u28 28),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2669,(R Z4714 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4950 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z902 84),Z5860,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6859 u108 108),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R (R (R Z3118 u108 108) u116 116) u123 123)⟩,⟨⟨(R u71 Z330 71),Z5304,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1121,Z6112,Z1121,Z1121⟩,⟨(R u107 Z2226 107),(R Z7217 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3415⟩,⟨⟨(R u107 Z523 107),Z5546,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u95 (R u91 Z1379 91) 95),Z6360,(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,(R u112 (R u104 Z2495 104) 112),(R Z4001 u100 100)⟩,⟨⟨(R Z701 u94 94),(R Z5696 u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1706,Z6650,Z1706,Z1706⟩,(R u126 Z2813 126),(R Z4780 u117 117)⟩⟩,⟨⟨⟨Z141,Z5010,Z141,Z141⟩,⟨(R u84 Z997 84),Z5962,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1992 7),Z6890,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z366 71),(R (R Z5355 u90 90) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),Z6182,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2268 u48 48),Z7370,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3489⟩,⟨⟨Z573,Z5586,Z573,Z573⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R Z6442 u116 116),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4403⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z5716,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1756,Z6731,Z1756,Z1756⟩,Z2858,(R Z4822 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4865,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z798,Z5781,Z798,Z798⟩,⟨Z1821,Z6764,Z1821,Z1821⟩,(R u57 Z2940 57)⟩,⟨⟨Z289,(R Z5053 u117 117),Z289,Z289⟩,⟨Z1041,Z6020,Z1041,Z1041⟩,⟨(R u104 Z2072 104),(R Z7043 u28 28),(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3318⟩,⟨⟨Z456,(R Z5395 u90 90),Z456,Z456⟩,⟨(R u84 Z1219 84),Z6248,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u126 Z2384 126),(R Z7596 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3642⟩,⟨⟨Z620,(R Z5649 u117 117),Z620,Z620⟩,⟨(R u95 (R u91 Z1597 91) 95),(R Z6520 u108 108),(R u95 (R u91 Z1597 91) 95),(R u95 (R u91 Z1597 91) 95)⟩,Z2632,Z4638⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4902,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),(R Z5833 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,Z6806,Z1897,Z1897⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z312 7),(R Z5256 u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1088,(R Z6062 u28 28),Z1088,Z1088⟩,⟨Z2151,(R Z7154 u108 108),Z2151,Z2151⟩,Z3373⟩,⟨⟨Z488,(R Z5417 u90 90),Z488,Z488⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6324,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u112 (R u107 Z2433 107) 112),(R (R Z7838 u108 108) u116 116),(R u112 (R u107 Z2433 107) 112),(R u112 (R u107 Z2433 107) 112)⟩,Z3757⟩,⟨⟨Z657,(R Z5669 u100 100),Z657,Z657⟩,⟨(R u1 Z1672 1),(R Z6568 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2677,Z4731⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4989,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z915 u90 90),(R Z5864 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z1953 104),Z6866,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨Z334,(R Z5308 u117 117),Z334,Z334⟩,⟨(R Z1127 u94 94),Z6128,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z7254 u28 28),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3427⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z5563,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z6392,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,(R u57 Z2509 57),Z4010⟩,⟨⟨Z705,(R Z5700 u100 100),Z705,Z705⟩,⟨Z1717,Z6672,Z1717,Z1717⟩,(R Z2821 u117 117),(R (R Z4787 u90 90) u100 100)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5018,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1002 84),Z5972,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1997 7),Z6895,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5360 u90 90) u100 100),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z6196 u28 28),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7472 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3501⟩,⟨⟨Z580,(R Z5595 u100 100),Z580,Z580⟩,⟨(R u95 Z1485 95),Z6450,(R u95 Z1485 95),(R u95 Z1485 95)⟩,Z2596,Z4463⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z5743 u117 117),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R Z1760 u100 100),Z6741,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2869,Z4828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u112 Z803 112),(R Z5785 u117 117),(R u112 Z803 112),(R u112 Z803 112)⟩,⟨Z1828,(R Z6769 u28 28),Z1828,Z1828⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z293,(R (R Z5204 u90 90) u117 117),Z293,Z293⟩,⟨Z1051,Z6028,Z1051,Z1051⟩,⟨(R u57 Z2089 57),(R Z7058 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3322⟩,⟨⟨Z460,(R Z5405 u90 90),Z460,Z460⟩,⟨Z1223,Z6268,Z1223,Z1223⟩,⟨(R u126 Z2391 126),(R (R Z7750 u28 28) u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3649⟩,⟨⟨Z632,(R Z5653 u100 100),Z632,Z632⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z6532,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,Z2658,Z4687⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4935,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z859,Z5837,Z859,Z859⟩,⟨(R (R Z1920 u69 69) u117 117),Z6822,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z317 7),Z5275,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6076,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7172 u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3382⟩,⟨⟨(R Z492 u90 90),(R Z5524 u100 100),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u121 Z1280 121),(R Z6342 u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u107 Z2438 107),Z3824⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5682 u100 100),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1692 65),Z6620,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2689 u20 20),Z4745⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4997 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z941 u20 20) u27 27),Z5868,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u104 Z1962 104),(R (R Z6879 u108 108) u116 116),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u7 Z339 7),Z5312,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),Z6148,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2256,(R Z7297 u28 28),Z2256,Z2256⟩,Z3443⟩,⟨⟨Z550,(R Z5577 u117 117),Z550,Z550⟩,⟨(R u91 Z1430 91),Z6404,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u121 Z2535 121),Z4042⟩,⟨⟨(R u7 Z716 7),(R (R Z5704 u100 100) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,Z6708,Z1726,Z1726⟩,Z2830,(R Z4794 u90 90)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z5034,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1010 84),Z5980,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6900,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u95 Z3257 95)⟩,⟨⟨(R u1 Z398 1),(R Z5367 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1196,Z6208,Z1196,Z1196⟩,⟨Z2330,(R Z7508 u108 108),Z2330,Z2330⟩,Z3517⟩,⟨⟨Z589,Z5615,Z589,Z589⟩,⟨(R u95 Z1581 95),Z6468,(R u95 Z1581 95),(R u95 Z1581 95)⟩,(R Z2610 u116 116),(R Z4494 u100 100)⟩,⟨⟨Z779,Z5750,Z779,Z779⟩,⟨(R Z1764 u100 100),(R Z6746 u116 116),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R Z2877 u117 117),(R Z4843 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4893,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),Z5825,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1838,(R Z6777 u116 116),Z1838,Z1838⟩,(R u121 Z2953 121)⟩,⟨⟨(R Z297 u69 69),Z5230,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1072 u69 69) u117 117),Z6040,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u121 Z2119 121),Z7079,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3327⟩,⟨⟨Z467,(R Z5409 u90 90),Z467,Z467⟩,⟨(R u84 Z1227 84),Z6292,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2415,(R (R Z7768 u28 28) u116 116),Z2415,Z2415⟩,Z3666⟩,⟨⟨(R Z646 u69 69),(R (R Z5659 u100 100) u117 117),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u95 Z1638 95),(R Z6544 u28 28),(R u95 Z1638 95),(R u95 Z1638 95)⟩,(R (R Z2664 u116 116) u123 123),Z4707⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4946 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z887 u20 20),Z5856,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1924,(R Z6841 u28 28),Z1924,Z1924⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z322 71),Z5290,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1109,(R Z6094 u116 116),Z1109,Z1109⟩,⟨(R Z2185 u108 108),(R Z7186 u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3388⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z5530 u100 100),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u91 Z1370 91),Z6352,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u112 (R u104 Z2482 104) 112),Z3868⟩,⟨⟨Z687,(R Z5686 u100 100),Z687,Z687⟩,⟨(R u65 Z1700 65),(R Z6638 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4750⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5002,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5872,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1969,Z6886,Z1969,Z1969⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z362 71),(R (R Z5348 u90 90) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),Z6168,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2264 u43 43) u48 48),Z7332,(R (R Z2264 u43 43) u48 48),(R (R Z2264 u43 43) u48 48)⟩,Z3470⟩,⟨⟨Z557,(R Z5581 u117 117),Z557,Z557⟩,⟨(R u84 Z1440 84),Z6422,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u121 Z2548 121),Z4247⟩,⟨⟨(R u71 Z736 71),Z5711,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1743,Z6716,Z1743,Z1743⟩,Z2848,(R Z4798 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5045,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5990 u28 28),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2021 71),Z6931,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 (R u112 Z3293 112) 126)⟩,⟨⟨(R u65 Z422 65),(R Z5374 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u20 20),Z6224,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2342,(R Z7578 u28 28),Z2342,Z2342⟩,Z3545⟩,⟨⟨(R Z596 u108 108),Z5640,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u95 (R u91 Z1585 91) 95),(R Z6488 u116 116),(R u95 (R u91 Z1585 91) 95),(R u95 (R u91 Z1585 91) 95)⟩,Z2618,(R Z4506 u100 100)⟩,⟨⟨(R Z783 u48 48),Z5767,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1788,Z6752,Z1788,Z1788⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z4847 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28925 ok28925)
