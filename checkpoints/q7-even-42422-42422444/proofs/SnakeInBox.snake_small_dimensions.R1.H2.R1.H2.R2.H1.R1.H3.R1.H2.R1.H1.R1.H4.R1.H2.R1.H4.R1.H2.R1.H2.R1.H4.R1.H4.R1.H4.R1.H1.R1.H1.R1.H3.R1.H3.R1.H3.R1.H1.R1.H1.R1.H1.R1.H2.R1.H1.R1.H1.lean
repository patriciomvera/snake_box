import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s35739 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864785695783780396) (lf 57349) (lf 57349)) (node (lf 123705863938201) (lf 123156845821996) (lf 123705863938201) (lf 123705863938201)) (node (lf 7896134315035445444742) (lf 123153758896224) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056371) (lf 8781325796003048243212) (lf 2056371) (lf 2056371))) (node (node (lf 9740205143287027277830) (lf 1117002668079775816) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 96768164659336) (lf 1035933479625818166) (lf 96768164659336) (lf 96768164659336)) (node (lf 62128917192783) (lf 1130507970007253012) (lf 62128917192783) (lf 62128917192783)) (node (lf 3482023) (lf 6125039690877872898070) (lf 3482023) (lf 3482023))) (node (node (lf 792721505079361672) (lf 131950724382826) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132504104607889) (lf 1035947773948280896) (lf 132504104607889) (lf 132504104607889)) (node (lf 794715) (lf 1130525563401519142) (lf 794715) (lf 794715)) (node (lf 3375413) (lf 792723701350400036) (lf 3375413) (lf 3375413))) (node (node (lf 10268893321) (lf 100066027552796) (lf 10268893321) (lf 10268893321)) (node (lf 1581121) (lf 125352782102604) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846502) (lf 1130534363252768862) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457387) (lf 7305793463174249873470) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335429) (lf 12080734260) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 1035953270164324396) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 136354877915256) (lf 13490512069) (lf 13490512069)) (node (lf 16712130775) (lf 7010501415318493364236) (lf 16712130775) (lf 16712130775))) (node (node (lf 1400971) (lf 14362001419) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 100064014467126) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134419) (lf 137998776270870) (lf 14430134419) (lf 14430134419)) (node (lf 3162383) (lf 10067181590) (lf 3162383) (lf 3162383))) (node (node (lf 1220629) (lf 98966247473176) (lf 1220629) (lf 1220629)) (node (lf 169328347742228) (lf 119860189937736) (lf 169328347742228) (lf 169328347742228)) (node (lf 105785658223678075989245982) (lf 1130512369932877872) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3440961) (lf 11140923430) (lf 3440961) (lf 3440961))) (node (node (lf 981870491076804746) (lf 1026906483658948636) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 9445602264933595480224) (lf 131956025983066) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16175177957) (lf 7305604282303086018568) (lf 16175177957) (lf 16175177957)) (node (lf 3449251) (lf 1071964470836527172) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 963870384875814966) (lf 2483101701) (lf 2483101701)) (node (lf 11611185315) (lf 8265006135112823734324) (lf 11611185315) (lf 11611185315)) (node (lf 119860392116362) (lf 1130514566271811592) (lf 119860392116362) (lf 119860392116362)) (node (lf 2056381) (lf 891789699013197836) (lf 2056381) (lf 2056381))) (node (node (lf 774704907278172292) (lf 1106046) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707709976289488486540) (lf 1008906379203444790) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 118211661586583) (lf 1130534358689366042) (lf 118211661586583) (lf 118211661586583)) (node (lf 3490073) (lf 7010528444612839030810) (lf 3490073) (lf 3490073))) (node (node (lf 810731505810817156) (lf 117657945423896) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107989974220161190) (lf 1026930673317609544) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101321377) (lf 2007144) (lf 15101321377) (lf 15101321377)) (node (lf 3244363) (lf 891806191687614506) (lf 3244363) (lf 3244363))) (node (node (lf 88521223348365) (lf 8412724189696705167388) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 16644882552) (lf 15235375299) (lf 15235375299)) (node (lf 16040902862) (lf 107761266884616) (lf 16040902862) (lf 16040902862)) (lf 702645114081869848))) (node (node (node (lf 13221666949) (lf 1008911876090232843) (lf 13221666949) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 12080463924) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449747535) (lf 1103489670241091596) (lf 7449747535) (lf 7449747535)) (node (lf 17248952545) (lf 93468420816916) (lf 17248952545) (lf 17248952545))) (node (node (lf 1140957193) (lf 123154631311456) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605713) (lf 900825487046672448) (lf 35737416605713) (lf 35737416605713)) (node (lf 136353804779672) (lf 16443015204) (lf 136353804779672) (lf 136353804779672)) (node (lf 3211559) (lf 10738073632) (lf 3211559) (lf 3211559))) (node (node (lf 7896026202252887867526) (lf 1117019161626607640) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 864795044384964764) (lf 1884236) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1603338648727339076) (lf 1130514570432561222) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244383) (lf 108864805060676) (lf 3244383) (lf 3244383))) (node (node (lf 6375596055) (lf 7084369473998944649260) (lf 6375596055) (lf 6375596055)) (node (lf 125357748953220) (lf 9150593986731289870426) (lf 125357748953220) (lf 125357748953220)) (node (lf 140753663525040) (lf 909801896888844296) (lf 140753663525040) (lf 140753663525040)) (lf 810733704162213916)))) (node (node (node (node (lf 548869) (lf 981879286095626284) (lf 548869) (lf 548869)) (node (lf 106113677861009) (lf 136350985551916) (lf 106113677861009) (lf 106113677861009)) (node (lf 8486466157489704943750) (lf 1117019166726881380) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224480056518695862450) (lf 6272586616372495335436) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268844169) (lf 1138764) (lf 10268844169) (lf 10268844169)) (node (lf 1400875) (lf 900819986133090358) (lf 1400875) (lf 1400875)) (node (lf 62127843385361) (lf 1130534358286712852) (lf 62127843385361) (lf 62127843385361)) (node (lf 3178761) (lf 720658409120333846) (lf 3178761) (lf 3178761))) (node (node (lf 5570207763) (lf 1117024658312331376) (lf 5570207763) (lf 5570207763)) (node (lf 434227) (lf 8855464081656258527296) (lf 434227) (lf 434227)) (node (lf 794653) (lf 16845717546) (lf 794653) (lf 794653)) (node (lf 3522869) (lf 11006509092) (lf 3522869) (lf 3522869))) (node (node (lf 10805780617) (lf 864776895462899740) (lf 10805780617) (lf 10805780617)) (node (lf 1441187619047604256) (lf 131948912394316) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076870067985174806694) (lf 81372987424776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309935) (lf 891817186803892286) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335431) (lf 126455917928500) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 126455380787244) (lf 12013854883) (lf 12013854883)) (node (lf 110514207752328) (lf 1130484879457419272) (lf 110514207752328) (lf 110514207752328)) (node (lf 16577650871) (lf 7010528436916257636364) (lf 16577650871) (lf 16577650871))) (node (node (lf 42333143932933) (lf 15033171979) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318390292645) (lf 125356540198966) (lf 97318390292645) (lf 97318390292645)) (node (lf 1761367) (lf 1130493676758532122) (lf 1761367) (lf 1761367)) (node (lf 3293455) (lf 8191210135125922136086) (lf 3293455) (lf 3293455))) (node (node (lf 83417800140907063963435012) (lf 7379517368183718068248) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098977826827436180) (lf 13422641224) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610245099727) (lf 1130525564072607792) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178821) (lf 91266445082662) (lf 3178821) (lf 3178821))) (node (node (lf 18143888236557) (lf 85770363306012) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 15436873824) (lf 4765294659) (lf 4765294659)) (node (lf 1957999) (lf 87970057289736) (lf 1957999) (lf 1957999)) (node (lf 3187075) (lf 111057654382666) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 100064887128118) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436579) (lf 1035937877538177076) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535388921869) (lf 137997836943368) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007277) (lf 82473304375316) (lf 2007277) (lf 2007277))) (node (node (lf 647185) (lf 126458199195659) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 126456051875894) (lf 3288719399) (lf 3288719399)) (node (lf 16711950551) (lf 16442982432) (lf 16711950551) (lf 16711950551)) (node (lf 3293467) (lf 10335617050) (lf 3293467) (lf 3293467))) (node (node (lf 30238247673875) (lf 10201415704) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076653868811560468630) (lf 1117019164847833160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181475939) (lf 1130511271360757822) (lf 7181475939) (lf 7181475939)) (node (lf 3211601) (lf 11812012080) (lf 3211601) (lf 3211601))) (node (node (lf 846764701413228692) (lf 1035953269090582556) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 55530505183301) (lf 1032298) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129856716849) (lf 9127657480) (lf 62129856716849) (lf 62129856716849)) (lf 10201653272))) (node (node (node (lf 188423) (lf 105562445267008) (lf 188423) (lf 188423)) (node (lf 10846928735012479320070) (lf 8412697181293080428596) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6375989319) (lf 137998105182220) (lf 6375989319) (lf 6375989319)) (node (lf 3162371) (lf 108861583835156) (lf 3162371) (lf 3162371))) (node (node (lf 2214731785) (lf 1117018060974129252) (lf 2214731785) (lf 2214731785)) (node (lf 11216124826914795126800) (lf 117660629778496) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6376087579) (lf 1130514568150859812) (lf 6376087579) (lf 6376087579)) (node (lf 3326247) (lf 7453340377673756033056) (lf 3326247) (lf 3326247))) (node (node (lf 18143619768341) (lf 1116976278928293912) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356211743) (lf 1032268) (lf 35738356211743) (lf 35738356211743)) (node (lf 125909316706469) (lf 134703462809670) (lf 125909316706469) (lf 125909316706469)) (node (lf 3514795) (lf 13154189380) (lf 3514795) (lf 3514795))) (node (node (lf 35736342732825) (lf 819749698637578284) (lf 35736342732825) (lf 35736342732825)) (node (lf 12027664488512367419398) (lf 126458467795034) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1666396739890462770) (lf 74773770665992) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 10469212171)))) (node (node (node (node (lf 548875) (lf 1080958477897957420) (lf 548875) (lf 548875)) (node (lf 1008894837687255184) (lf 963864886713696300) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 40136939708425) (lf 125352782151780) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023543) (lf 6272613637970259607564) (lf 2023543) (lf 2023543))) (node (node (lf 7379382255801213173892) (lf 125353654517836) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7181033515) (lf 8855337975369133785142) (lf 7181033515) (lf 7181033515)) (node (lf 101553901350691461298454544) (lf 1130494776001740822) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3293449) (lf 93468555034646) (lf 3293449) (lf 3293449))) (node (node (lf 12013707411) (lf 7084252369413516525592) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 126456723128384) (lf 12148170915) (lf 12148170915)) (node (lf 53332690034775) (lf 1130514568553513002) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359035) (lf 93469628776486) (lf 3359035) (lf 3359035))) (node (node (lf 50029725442067) (lf 9150449837458353291292) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691421857) (lf 14362165334) (lf 106115691421857) (lf 106115691421857)) (node (lf 66528037642313) (lf 7010438362724686807048) (lf 66528037642313) (lf 66528037642313)) (node (lf 3482023) (lf 1071961172301643838) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 98964502642695) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 1116987274044571692) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 1130494775062216712) (lf 58829979639883) (lf 58829979639883)) (node (lf 206716307161192) (lf 104463000387596) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 81000834017446539126980612) (lf 1884295) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 12214845494) (lf 130303739125901) (lf 130303739125901)) (node (lf 14967038163) (lf 16845586458) (lf 14967038163) (lf 14967038163)) (node (lf 3227925) (lf 6272613645666841002010) (lf 3227925) (lf 3227925))) (node (node (lf 99516339626131) (lf 864774698452910104) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307581975) (lf 8412679177889687191624) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160269340878) (lf 16443277380) (lf 123160269340878) (lf 123160269340878)) (node (lf 3162439) (lf 104465013653546) (lf 3162439) (lf 3162439))) (node (node (lf 18143888187405) (lf 125354795368476) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 15033417824) (lf 13356277955) (lf 13356277955)) (node (lf 69826438324303) (lf 8191102041038283653128) (lf 69826438324303) (lf 69826438324303)) (lf 3383707))) (node (node (node (lf 9463472261) (lf 100064887291958) (lf 9463472261) (lf 9463472261)) (node (lf 12148056197) (lf 12080218164) (lf 12148056197) (lf 12148056197)) (node (lf 5436448837) (lf 1130488178260787212) (lf 5436448837) (lf 5436448837)) (node (lf 69826438225983) (lf 7010456383720266088468) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 81605370723245044590002182) (lf 126458468032602) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 1116992771602710582) (lf 4228243499) (lf 4228243499)) (node (lf 16711868569) (lf 1130514567882424352) (lf 16711868569) (lf 16711868569)) (node (lf 3244321) (lf 882790196339834906) (lf 3244321) (lf 3244321))) (node (node (lf 84023517438318590189256710) (lf 8043744270026546003992) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 172627486654490) (lf 109959619362888) (lf 172627486654490) (lf 172627486654490)) (node (lf 15369789635) (lf 1130525565012131902) (lf 15369789635) (lf 15369789635)) (node (lf 3342673) (lf 1071953475720249392) (lf 3342673) (lf 3342673))) (node (node (lf 2214846491) (lf 1080949679992946716) (lf 2214846491) (lf 2214846491)) (node (lf 11953940561512800755716) (lf 8265123247394833252438) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1657386792661942320) (lf 855758701360300040) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 126454038847512))) (node (node (node (lf 1237127) (lf 109960491532360) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 126455917822004) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966972619) (lf 1130485979774369812) (lf 14966972619) (lf 14966972619)) (node (lf 3227907) (lf 9932963860) (lf 3227907) (lf 3227907))) (node (node (lf 5436088337) (lf 131956831289355) (lf 5436088337) (lf 5436088337)) (node (lf 12953460909) (lf 15436611648) (lf 12953460909) (lf 12953460909)) (node (lf 122610245066955) (lf 1130496976098770982) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260715) (lf 8191264183819008819232) (lf 3260715) (lf 3260715))) (node (node (lf 10330320810210796666888) (lf 7084360458003596869660) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8523341855) (lf 1117012562409111628) (lf 8523341855) (lf 8523341855)) (node (lf 9003074083391570215076) (lf 134703731245130) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539301) (lf 130855172161606) (lf 3539301) (lf 3539301))) (node (node (lf 87045020344130017658339344) (lf 109962706092076) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 127007083520195) (lf 119855224012890) (lf 127007083520195) (lf 127007083520195)) (node (lf 2007251) (lf 81373255860236) (lf 2007251) (lf 2007251)) (lf 1008892087766876188)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900818886352863239) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 8855419034664868462636) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874309) (lf 136354877866090) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523800663) (lf 7453205258689818394636) (lf 8523800663) (lf 8523800663))) (node (node (lf 352267) (lf 136348770959436) (lf 352267) (lf 352267)) (node (lf 94569476931722) (lf 963870381587398710) (lf 94569476931722) (lf 94569476931722)) (node (lf 5839151123) (lf 16845553686) (lf 5839151123) (lf 5839151123)) (node (lf 3244301) (lf 108861718052886) (lf 3244301) (lf 3244301))) (node (node (lf 14161207443) (lf 94568200896536) (lf 14161207443) (lf 14161207443)) (node (lf 819754100241744018) (lf 963880277192048712) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 69825364418639) (lf 1130534359763107882) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522875) (lf 108862791794726) (lf 3522875) (lf 3522875))) (node (node (lf 85232590831888008332066826) (lf 8043681221830785957916) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197630113) (lf 123159932829786) (lf 141300197630113) (lf 141300197630113)) (node (lf 1630363545429098570) (lf 6125012661583527231496) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3252619) (lf 909834883848290372) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 100064886882358) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528357404677) (lf 7379562419573154644020) (lf 55528357404677) (lf 55528357404677)) (node (lf 99740291233317385788735498) (lf 16845438984) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140754200477940) (lf 122055186694156) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 6346382602072256233604) (lf 16107044875) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 1035947773277192246) (lf 130303739076749) (lf 130303739076749)) (node (lf 16577716439) (lf 1130514567479771162) (lf 16577716439) (lf 16577716439)) (node (lf 3277079) (lf 6272631660065350516762) (lf 3277079) (lf 3277079))) (node (node (lf 99516339626117) (lf 8043681219631762702360) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642841239) (lf 9150566955237920948296) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510338081) (lf 16845979722) (lf 6510338081) (lf 6510338081)) (node (lf 3293511) (lf 7305766430581369323562) (lf 3293511) (lf 3293511))) (node (node (lf 88521223397517) (lf 136349911810076) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 136354743648356) (lf 13624729795) (lf 13624729795)) (node (lf 16108085478) (lf 7453250292487068925960) (lf 16108085478) (lf 16108085478)) (lf 3506559))) (node (node (node (lf 10000375941) (lf 12886007872) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 119858847760436) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695823) (lf 1130496974353940492) (lf 1695823) (lf 1695823)) (node (lf 1720444884026638398) (lf 7010483405318030360596) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1695883) (lf 1080983766665396314) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 8043681241621995257920) (lf 7449600047) (lf 7449600047)) (node (lf 16711753881) (lf 1130534359092019232) (lf 16711753881) (lf 16711753881)) (node (lf 3195173) (lf 765699902952259616) (lf 3195173) (lf 3195173))) (node (node (lf 118209782161559) (lf 9150566928849641881624) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953559197) (lf 14362001484) (lf 12953559197) (lf 12953559197)) (node (lf 1035953273856082082) (lf 134703328395332) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490135) (lf 12751339582) (lf 3490135) (lf 3490135))) (node (node (lf 2080595991) (lf 8043591158634331406380) (lf 2080595991) (lf 2080595991)) (node (lf 109964384813188) (lf 1080981566769725526) (lf 109964384813188) (lf 109964384813188)) (node (lf 1153054011731837104) (lf 7453367386077380771848) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 83572212875288))) (node (node (node (lf 9739988966106397196292) (lf 963880277192015879) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879637129) (lf 105565330604086) (lf 11879637129) (lf 11879637129)) (node (lf 16040845519) (lf 1130496974890811412) (lf 16040845519) (lf 16040845519)) (node (lf 3318163) (lf 6272586621870053474326) (lf 3318163) (lf 3318163))) (node (node (lf 11879456909) (lf 15436144766) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833297) (lf 12885934144) (lf 132503030833297) (lf 132503030833297)) (node (lf 1126021967331868826) (lf 1130507971215212582) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211569) (lf 91270471270436) (lf 3211569) (lf 3211569))) (node (node (lf 84122774184073) (lf 8264952078723155656732) (lf 84122774184073) (lf 84122774184073)) (node (lf 12886466742) (lf 1117015860944044108) (lf 12886466742) (lf 12886466742)) (node (lf 135805726941383) (lf 16442523728) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342697) (lf 130855440597066) (lf 3342697) (lf 3342697))) (node (node (lf 87046201075363972919787536) (lf 981879282807177260) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 118211393151171) (lf 9150612004428334268512) (lf 118211393151171) (lf 118211393151171)) (node (lf 2023635) (lf 5903633720499123699724) (lf 2023635) (lf 2023635)) (lf 1116978478555529244))))) (node (node (node (node (node (lf 90117) (lf 11543085067) (lf 90117) (lf 90117)) (node (lf 106113677893777) (lf 125355869110316) (lf 106113677893777) (lf 106113677893777)) (node (lf 8486430125394151096454) (lf 1080987064327864416) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859795) (lf 5903651734897633214476) (lf 1859795) (lf 1859795))) (node (node (lf 9731907717) (lf 622599) (lf 9731907717) (lf 9731907717)) (node (lf 11141415048) (lf 864791191127326774) (lf 11141415048) (lf 11141415048)) (node (lf 53331750395977) (lf 1130512368053829652) (lf 53331750395977) (lf 53331750395977)) (node (lf 3514795) (lf 87970996813846) (lf 3514795) (lf 3514795))) (node (node (lf 1204243) (lf 136348770959466) (lf 1204243) (lf 1204243)) (node (lf 1080969475564863632) (lf 981890278997311552) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 745549) (lf 137999850209318) (lf 745549) (lf 745549)) (node (lf 3391797) (lf 104464611000356) (lf 3391797) (lf 3391797))) (node (node (lf 88520954912905) (lf 819740901202378780) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738356162593) (lf 131956831289420) (lf 35738356162593) (lf 35738356162593)) (node (lf 1071983720075411622) (lf 138004682096744) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3162479) (lf 882809985938522174) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1597573) (lf 981883684142137396) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 1026915280154820652) (lf 12013838499) (lf 12013838499)) (node (lf 110514274869385) (lf 1117024657037197418) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712130743) (lf 738667311682322444) (lf 16712130743) (lf 16712130743))) (node (node (lf 1663115) (lf 14362435670) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 117659958689846) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 1130525562327777302) (lf 14698569923) (lf 14698569923)) (node (lf 3211535) (lf 130851950936086) (lf 3211535) (lf 3211535))) (node (node (lf 29138736029715) (lf 9150395792063801491480) (lf 29138736029715) (lf 29138736029715)) (node (lf 99517816152213) (lf 123158724870216) (lf 99517816152213) (lf 99517816152213)) (node (lf 123710025195735) (lf 1130514568956166192) (lf 123710025195735) (lf 123710025195735)) (node (lf 3473729) (lf 130853024677926) (lf 3473729) (lf 3473729))) (node (node (lf 119857170497674) (lf 126454306799644) (lf 119857170497674) (lf 119857170497674)) (node (lf 1153027620231053472) (lf 136354072559706) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 16175177901) (lf 693629114774667272) (lf 16175177901) (lf 16175177901)) (node (lf 3473785) (lf 909835983359918150) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630585349) (lf 981884783653765174) (lf 4630585349) (lf 4630585349)) (node (lf 12148056227) (lf 8412580087702768582708) (lf 12148056227) (lf 12148056227)) (node (lf 981897982089117834) (lf 134699301863432) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2105589) (lf 909804097522712588) (lf 2105589) (lf 2105589))) (node (node (lf 139271) (lf 1032203) (lf 139271) (lf 139271)) (node (lf 8707709974640019669132) (lf 8855446061760190873654) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609976533143) (lf 1130494776672829472) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162395) (lf 104463939911706) (lf 3162395) (lf 3162395))) (node (node (lf 810733704834072708) (lf 119856968712216) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1107989974220161174) (lf 1026930674659786824) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 17248821409) (lf 2056296) (lf 17248821409) (lf 17248821409)) (node (lf 3342667) (lf 1071950177185366058) (lf 3342667) (lf 3342667))) (node (node (lf 103914654638229) (lf 1008892085552283676) (lf 103914654638229) (lf 103914654638229)) (node (lf 8338874188302428700867) (lf 1884286) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1974385) (lf 108860778528776) (lf 1974385) (lf 1974385)) (lf 810731504870522904))) (node (node (node (lf 13221798021) (lf 126456723202112) (lf 13221798021) (lf 13221798021)) (node (lf 1324083581831888902) (lf 131953475846196) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 5302214727) (lf 1130512367516958732) (lf 5302214727) (lf 5302214727)) (node (lf 17248952513) (lf 96766955749396) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214731789) (lf 1080987065200279648) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446957) (lf 12885524544) (lf 62126769446957) (lf 62126769446957)) (node (lf 136354475868312) (lf 16845668388) (lf 136354475868312) (lf 136354475868312)) (node (lf 3227943) (lf 10738270240) (lf 3227943) (lf 3227943))) (node (node (lf 963870386017198214) (lf 1116976278525526040) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1564735) (lf 868428) (lf 1564735) (lf 1564735)) (node (lf 1603338648727339044) (lf 134703462613062) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3277151) (lf 111063828348996) (lf 3277151) (lf 3277151))) (node (node (lf 6375858207) (lf 100067101294636) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 1008926171754922074) (lf 1630279) (lf 1630279)) (node (lf 974947) (lf 8191264170624869285896) (lf 974947) (lf 974947)) (lf 819740903416971292)))) (node (node (node (node (lf 286727) (lf 1008900883859898412) (lf 286727) (lf 286727)) (node (lf 123708011454617) (lf 11543756844) (lf 123708011454617) (lf 123708011454617)) (node (lf 1646665) (lf 126459139047524) (lf 1646665) (lf 1646665)) (node (lf 2040053) (lf 6493947545257412608012) (lf 2040053) (lf 2040053))) (node (node (lf 110511187435657) (lf 117657073008716) (lf 110511187435657) (lf 110511187435657)) (node (lf 3154485291) (lf 109963377180726) (lf 3154485291) (lf 3154485291)) (node (lf 101553310987325458780586000) (lf 1130488178931875862) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3211529) (lf 8191075027137100775446) (lf 3211529) (lf 3211529))) (node (node (lf 1812127763) (lf 131950724497520) (lf 1812127763) (lf 1812127763)) (node (lf 450611) (lf 1026926276613275712) (lf 450611) (lf 450611)) (node (lf 630813) (lf 1130507971483648042) (lf 630813) (lf 630813)) (node (lf 3359031) (lf 11006705700) (lf 3359031) (lf 3359031))) (node (node (lf 720660063086346376) (lf 105563585773596) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1441187619047604256) (lf 119861129461846) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 66528037642341) (lf 5682272789415183171592) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342703) (lf 909831585313407038) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597575) (lf 98965375500340) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 1080990365949755436) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 1130485978969063432) (lf 1663051) (lf 1663051)) (node (lf 1117028512710705334) (lf 765688909446594572) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 42334217805837) (lf 15033524320) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292621) (lf 15436529718) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641372183) (lf 1130494776270176282) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326223) (lf 855766399552307222) (lf 3326223) (lf 3326223))) (node (node (lf 10182728842672787832836) (lf 100065759117336) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9002857884217955877012) (lf 131954818023496) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008928926708973774) (lf 1130534360165761072) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195205) (lf 1071947978162110502) (lf 3195205) (lf 3195205))) (node (node (lf 2214830107) (lf 117658213859356) (lf 2214830107) (lf 2214830107)) (node (lf 5033730115) (lf 15033253984) (lf 5033730115) (lf 5033730115)) (node (lf 69826572574827) (lf 91268592222216) (lf 69826572574827) (lf 69826572574827)) (node (lf 3219847) (lf 122052770775120) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 1116992772206690358) (lf 2483200005) (lf 2483200005)) (node (lf 12148121765) (lf 8855337974269622157364) (lf 12148121765) (lf 12148121765)) (node (lf 5167996997) (lf 1130534357481406472) (lf 5167996997) (lf 5167996997)) (node (lf 2007229) (lf 6125012668180596998164) (lf 2007229) (lf 2007229))) (node (node (lf 385035) (lf 1117010364392734806) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 126456052039734) (lf 4228259887) (lf 4228259887)) (node (lf 15101255833) (lf 16845635616) (lf 15101255833) (lf 15101255833)) (node (lf 3326235) (lf 8191210137324945391642) (lf 3326235) (lf 3326235))) (node (node (lf 30238650343447) (lf 131951596797976) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228210715) (lf 126457259999304) (lf 4228210715) (lf 4228210715)) (node (lf 6778806339) (lf 1130512370872401982) (lf 6778806339) (lf 6778806339)) (node (lf 3244369) (lf 8191210149419573297200) (lf 3244369) (lf 3244369))) (node (node (lf 846764701413228684) (lf 8855464061865049227292) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11953832472922519257092) (lf 136355548954736) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454063665) (lf 7231979435594699227144) (lf 62129454063665) (lf 62129454063665)) (lf 10200743947))) (node (node (node (lf 319495) (lf 1080969473014235200) (lf 319495) (lf 319495)) (node (lf 12282290339) (lf 8855419039062914973748) (lf 12282290339) (lf 12282290339)) (node (lf 7449731143) (lf 1130525561656688652) (lf 7449731143) (lf 7449731143)) (node (lf 3187075) (lf 111060607123476) (lf 3187075) (lf 3187075))) (node (node (lf 3288473609) (lf 1117018061242564708) (lf 3288473609) (lf 3288473609)) (node (lf 91882494649641645491191824) (lf 119859653066816) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6107586587) (lf 137999715794980) (lf 6107586587) (lf 6107586587)) (node (lf 3162411) (lf 855771897110446112) (lf 3162411) (lf 3162411))) (node (node (lf 13745439023113) (lf 774704902915325980) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823350956087) (lf 981902372551442508) (lf 69823350956087) (lf 69823350956087)) (node (lf 1099008066820260036) (lf 1130534361642156102) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3391845) (lf 111063962566726) (lf 3391845) (lf 3391845))) (node (node (lf 53328528777241) (lf 105564659515436) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027664488512300269574) (lf 1080990369036763226) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2023669) (lf 999873891047030792) (lf 2023669) (lf 2023669)) (lf 10470121500)))) (node (node (node (node (lf 286739) (lf 1116987274648551468) (lf 286739) (lf 286739)) (node (lf 1008911880453062800) (lf 8265123224305089069100) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 57729796874311) (lf 9150666049822886068324) (lf 57729796874311) (lf 57729796874311)) (node (lf 8523817079) (lf 87970325725196) (lf 8523817079) (lf 8523817079))) (node (node (lf 1138699) (lf 9329000524) (lf 1138699) (lf 1138699)) (node (lf 7181000739) (lf 9150485880549023481910) (lf 7181000739) (lf 7181000739)) (node (lf 1728595) (lf 1130496975025029142) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 7010528442413815775254) (lf 3326217) (lf 3326217))) (node (node (lf 14161191059) (lf 7379400274593406222360) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 105561572851776) (lf 12148170899) (lf 12148170899)) (node (lf 69825498701915) (lf 138000118448170) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391803) (lf 96768163708966) (lf 3391803) (lf 3391803))) (node (node (lf 6107144219) (lf 864776898818342940) (lf 6107144219) (lf 6107144219)) (node (lf 106115691323553) (lf 131955757547606) (lf 106115691323553) (lf 106115691323553)) (node (lf 1621357445551784008) (lf 7231799291609604079624) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3359091) (lf 891820483728162884) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335443) (lf 98965375664180) (lf 1335443) (lf 1335443)) (node (lf 55528357404707) (lf 7084369478396991160372) (lf 55528357404707) (lf 55528357404707)) (node (lf 58829979607107) (lf 1130496974085505032) (lf 58829979607107) (lf 58829979607107)) (node (lf 25233924214) (lf 107761535320076) (lf 25233924214) (lf 25233924214))) (node (node (lf 81000834017453136398098442) (lf 1884171) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318390243469) (lf 8043744286519220420662) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134471) (lf 1130507970409906202) (lf 14430134471) (lf 14430134471)) (node (lf 3277077) (lf 87971265249306) (lf 3277077) (lf 3277077))) (node (node (lf 86321931657349) (lf 9150449835259330035736) (lf 86321931657349) (lf 86321931657349)) (node (lf 11437512784544503578662) (lf 963880279876485192) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610177982670) (lf 16443293766) (lf 122610177982670) (lf 122610177982670)) (node (lf 3211591) (lf 108863060230186) (lf 3211591) (lf 3211591))) (node (node (lf 2214830101) (lf 15436316700) (lf 2214830101) (lf 2214830101)) (node (lf 13624713411) (lf 15436906596) (lf 13624713411) (lf 13624713411)) (node (lf 13503521126143666798638) (lf 93467615510536) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3408255))) (node (node (node (lf 10000343173) (lf 900825483422728203) (lf 10000343173) (lf 10000343173)) (node (lf 15369412773) (lf 981883680853688372) (lf 15369412773) (lf 15369412773)) (node (lf 44535388872717) (lf 1130491476795719692) (lf 44535388872717) (lf 44535388872717)) (node (lf 1720444884563640414) (lf 6125039689778361270292) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1187979) (lf 126458468065370) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 900825483691229248) (lf 7449468971) (lf 7449468971)) (node (lf 16711950537) (lf 137999447359520) (lf 16711950537) (lf 16711950537)) (node (lf 3277089) (lf 84669375315994) (lf 3277089) (lf 3277089))) (node (node (lf 84023517546404981246148614) (lf 8265105198911463276568) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 172626681348122) (lf 9150666034429723279432) (lf 172626681348122) (lf 172626681348122)) (node (lf 15369789603) (lf 138001460822078) (lf 15369789603) (lf 15369789603)) (node (lf 3277139) (lf 107764890763326) (lf 3277139) (lf 3277139))) (node (node (lf 2214846487) (lf 85770363551772) (lf 2214846487) (lf 2214846487)) (node (lf 125907571876035) (lf 981902373625217110) (lf 125907571876035) (lf 125907571876035)) (node (lf 132507192107185) (lf 855758702970912776) (lf 132507192107185) (lf 132507192107185)) (lf 1116976279532273688))) (node (node (node (lf 1368199) (lf 13422878792) (lf 1368199) (lf 1368199)) (node (lf 1035927981061849222) (lf 9150666023434607001652) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 1130488178797658132) (lf 16040714443) (lf 16040714443)) (node (lf 3252619) (lf 130851816718356) (lf 3252619) (lf 3252619))) (node (node (lf 5436219409) (lf 131956831510640) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 12885770304) (lf 11879686289) (lf 11879686289)) (node (lf 122610245066907) (lf 1130500274633703462) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309867) (lf 909815092638990368) (lf 3309867) (lf 3309867))) (node (node (lf 1261025489527685140) (lf 7379508363183486566428) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 69823216672815) (lf 119855223881804) (lf 69823216672815) (lf 69823216672815)) (node (lf 1099008066820014244) (lf 138002266128458) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3178857) (lf 13556645962) (lf 3178857) (lf 3178857))) (node (node (lf 87046200935750735069642768) (lf 1035937877001306156) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 118211393167559) (lf 1080983765792981082) (lf 118211393167559) (lf 118211393167559)) (node (lf 2007219) (lf 7010429357724455305228) (lf 2007219) (lf 2007219)) (lf 1026906486276390940)))) (node (node (node (node (lf 1106053) (lf 900818890580885556) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 9150566939844758159404) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 15436071018) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523800631) (lf 720652911562194956) (lf 8523800631) (lf 8523800631))) (node (node (lf 614411) (lf 9329164364) (lf 614411) (lf 614411)) (node (lf 11476942986) (lf 981884780365316150) (lf 11476942986) (lf 11476942986)) (node (lf 12470404365078690807826) (lf 1130507970141470742) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3260685) (lf 111060741341206) (lf 3260685) (lf 3260685))) (node (node (lf 12013756563) (lf 774702705905336344) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 981894675969966152) (lf 1482805) (lf 1482805)) (node (lf 69825364418591) (lf 16443113520) (lf 69825364418591) (lf 69825364418591)) (node (lf 3350935) (lf 111061815083046) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 8412616103305648078876) (lf 120407060603027) (lf 120407060603027)) (node (lf 869299194305052832) (lf 125358956118106) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1630363545429098538) (lf 6272586614173472079880) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3375481) (lf 999906875724660804) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1089541) (lf 12214919222) (lf 1089541) (lf 1089541)) (node (lf 55528894275589) (lf 864790089602433076) (lf 55528894275589) (lf 55528894275589)) (node (lf 120410416439491) (lf 1130507969201946632) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056411) (lf 9396092940) (lf 2056411) (lf 2056411))) (node (node (lf 702640716170477700) (lf 16644104312) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 6936768500368374268044) (lf 981884781439172662) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14967038103) (lf 137999044706330) (lf 14967038103) (lf 14967038103)) (node (lf 3293463) (lf 6493992588950267789338) (lf 3293463) (lf 3293463))) (node (node (lf 6641530511650192507012) (lf 8412616101106624823320) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015642742935) (lf 981894678385999944) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332689952801) (lf 2007120) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342663) (lf 7453340383171314171946) (lf 3342663) (lf 3342663))) (node (node (lf 103914654638235) (lf 10470015004) (lf 103914654638235) (lf 103914654638235)) (node (lf 14161600707) (lf 15301853284) (lf 14161600707) (lf 14161600707)) (node (lf 131957436235982) (lf 8191120055436793167880) (lf 131957436235982) (lf 131957436235982)) (lf 3539327))) (node (node (node (lf 11074117765) (lf 12885426187) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 123157382692916) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436465227) (lf 1130500272888872972) (lf 5436465227) (lf 5436465227)) (node (lf 17249018097) (lf 7453205263087864905748) (lf 17249018097) (lf 17249018097))) (node (node (lf 1695879) (lf 1117012563684425818) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 8265042170506912530496) (lf 1450033) (lf 1450033)) (node (lf 136354475983048) (lf 1130494776941264932) (lf 136354475983048) (lf 136354475983048)) (node (lf 3227941) (lf 104464342564896) (lf 3227941) (lf 3227941))) (node (node (lf 118209782145171) (lf 981868290106933272) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058221) (lf 14630469708) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 138001863278660) (lf 1876069) (lf 1876069)) (node (lf 3178845) (lf 122058542137406) (lf 3178845) (lf 3178845))) (node (node (lf 4228112411) (lf 8412526040109193527340) (lf 4228112411) (lf 4228112411)) (node (lf 1026930679425286276) (lf 1035951074228043866) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132507124990128) (lf 8191237149027105013768) (lf 132507124990128) (lf 132507124990128)) (lf 774704907143184412))) (node (node (node (lf 79791760533807327459983364) (lf 126457260073032) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879620745) (lf 7896071254737473241142) (lf 11879620745) (lf 11879620745)) (node (lf 1071978770998051014) (lf 1130500273425743892) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3326211) (lf 84672461881366) (lf 3326211) (lf 3326211))) (node (node (lf 10805715081) (lf 15436070923) (lf 10805715081) (lf 10805715081)) (node (lf 12953460881) (lf 963875880487796800) (lf 12953460881) (lf 12953460881)) (node (lf 1126021967331803290) (lf 1130512369261789222) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244337) (lf 7010528450110397169700) (lf 3244337) (lf 3244337))) (node (node (lf 10268893333) (lf 8855247889082935050268) (lf 10268893333) (lf 10268893333)) (node (lf 1573055) (lf 123153758814284) (lf 1573055) (lf 1573055)) (node (lf 135805726941351) (lf 16845176912) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359083) (lf 852048) (lf 3359083) (lf 3359083))) (node (node (lf 87046201075363972785569808) (lf 1008900880974053420) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 127007486173379) (lf 1026943868799320160) (lf 127007486173379) (lf 127007486173379)) (node (lf 2023603) (lf 7010438364923710062604) (lf 2023603) (lf 2023603)) (lf 1116978478823964700))))) (node (node (node (node (node (lf 155653) (lf 11543863340) (lf 155653) (lf 155653)) (node (lf 123705863938193) (lf 15436447788) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486466154191170060422) (lf 126459138883684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859763) (lf 6051225687487578062860) (lf 1859763) (lf 1859763))) (node (node (lf 10268778629) (lf 1105996) (lf 10268778629) (lf 10268778629)) (node (lf 11812520072) (lf 9150449851752004452406) (lf 11812520072) (lf 11812520072)) (node (lf 62127843418185) (lf 1130514567077117972) (lf 62127843418185) (lf 62127843418185)) (node (lf 3547567) (lf 7010483406417541988374) (lf 3547567) (lf 3547567))) (node (node (lf 1543675923) (lf 9329164394) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 981890280339488832) (lf 1466419) (lf 1466419)) (node (lf 745501) (lf 1130534359494672422) (lf 745501) (lf 745501)) (node (lf 3424565) (lf 108862657576996) (lf 3424565) (lf 3424565))) (node (node (lf 10805780629) (lf 819740902544556060) (lf 10805780629) (lf 10805780629)) (node (lf 175926223028272) (lf 136354877866060) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108012517094375590) (lf 5534653800828964536328) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244399) (lf 882809987549134910) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1138823) (lf 1026919677798285319) (lf 1138823) (lf 1138823)) (node (lf 15235063971) (lf 8855464070661142249516) (lf 15235063971) (lf 15235063971)) (node (lf 13490512009) (lf 136347898544234) (lf 13490512009) (lf 13490512009)) (node (lf 16577781975) (lf 91268860657676) (lf 16577781975) (lf 16577781975))) (node (node (lf 1155085) (lf 14630871130) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 119858981978166) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 1130534358420930582) (lf 14698569875) (lf 14698569875)) (node (lf 3244303) (lf 7453340372176197894166) (lf 3244303) (lf 3244303))) (node (node (lf 29139004497941) (lf 810731504266543128) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098981675319574692) (lf 125357748158536) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123710025195727) (lf 134701986218032) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522881) (lf 882796793409601574) (lf 3522881) (lf 3522881))) (node (node (lf 1286173) (lf 85769021128732) (lf 1286173) (lf 1286173)) (node (lf 1153027620096835744) (lf 14630764634) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 15906676909) (lf 8191047997842755108872) (lf 15906676909) (lf 15906676909)) (node (lf 3506553) (lf 108858631127110) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1409392645) (lf 126456052113462) (lf 1409392645) (lf 1409392645)) (node (lf 15369281699) (lf 109963242962996) (lf 15369281699) (lf 15369281699)) (node (lf 44535388921925) (lf 137997836746760) (lf 44535388921925) (lf 44535388921925)) (node (lf 2105581) (lf 5682272796012252938260) (lf 2105581) (lf 2105581))) (node (node (lf 253969) (lf 1138814) (lf 253969) (lf 253969)) (node (lf 8707709976289488437388) (lf 8855464076158700388406) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9076798001593970114710) (lf 1130496975696117792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195163) (lf 111061009776666) (lf 3195163) (lf 3195163))) (node (node (lf 810733705035423876) (lf 125354526933016) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1107986125593821334) (lf 126457259835464) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 140752589668512) (lf 16443621486) (lf 140752589668512) (lf 140752589668512)) (node (lf 3391821) (lf 104465416306736) (lf 3391821) (lf 3391821))) (node (node (lf 103914654638221) (lf 9150593952646429409308) (lf 103914654638221) (lf 103914654638221)) (node (lf 1613893) (lf 16107044970) (lf 1613893) (lf 1613893)) (node (lf 62129856913489) (lf 111059801817096) (lf 62129856913489) (lf 62129856913489)) (lf 819738704125280280))) (node (node (node (lf 7231862348606289805445) (lf 126456723234880) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1324087979878400006) (lf 136351522422836) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 6375989323) (lf 1130514566540247052) (lf 6375989323) (lf 6375989323)) (node (lf 17248821441) (lf 104463537258516) (lf 17248821441) (lf 17248821441))) (node (node (lf 3288473613) (lf 123154631475296) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672337) (lf 981890277923455040) (lf 62125695672337) (lf 62125695672337)) (node (lf 1794139) (lf 1130507971080994852) (lf 1794139) (lf 1794139)) (node (lf 3260711) (lf 130852622024736) (lf 3260711) (lf 3260711))) (node (node (lf 963870385950048390) (lf 83571340296216) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592311) (lf 16107044940) (lf 4362592311) (lf 4362592311)) (node (lf 1603336999258325028) (lf 138001997496390) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3318163) (lf 13153992772) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 8412535047308448284716) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 1026940568922259546) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974899) (lf 909801898499457032) (lf 974899) (lf 974899)) (lf 10469212167)))) (node (node (node (node (lf 155659) (lf 126455381057580) (lf 155659) (lf 155659)) (node (lf 123708011454609) (lf 963864885371519020) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535120453701) (lf 1080989262411546724) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007269) (lf 84671790792716) (lf 2007269) (lf 2007269))) (node (node (lf 13490069641) (lf 119856096297036) (lf 13490069641) (lf 13490069641)) (node (lf 58827026571307) (lf 8412616117599299239990) (lf 58827026571307) (lf 58827026571307)) (node (lf 101553901283135817486237712) (lf 1130491477466808342) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3227913) (lf 7453223278585886048278) (lf 3227913) (lf 3227913))) (node (node (lf 10134659219) (lf 136348771008632) (lf 10134659219) (lf 10134659219)) (node (lf 417811) (lf 126456722964544) (lf 417811) (lf 417811)) (node (lf 1567305452923486236) (lf 1130511270018580522) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3424567) (lf 7305766427282834440228) (lf 3424567) (lf 3424567))) (node (node (lf 1269787) (lf 7896071240443822080028) (lf 1269787) (lf 1269787)) (node (lf 175926222913568) (lf 125358687682646) (lf 175926222913568) (lf 175926222913568)) (node (lf 62129454227529) (lf 6272568599774962565128) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408241) (lf 104460584615998) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1204363) (lf 1116991672695062580) (lf 1204363) (lf 1204363)) (node (lf 15235113123) (lf 126455380951084) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 1130488177992351752) (lf 50032947060803) (lf 50032947060803)) (node (lf 2039929) (lf 7010555458514021908492) (lf 2039929) (lf 2039929))) (node (node (lf 80999653353768227677749252) (lf 15301640199) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577771) (lf 12214681654) (lf 130304007577771) (lf 130304007577771)) (node (lf 12618104422856248672278) (lf 1130496975293464602) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178773) (lf 891795196571336726) (lf 3178773) (lf 3178773))) (node (node (lf 86321931657363) (lf 819738703521300504) (lf 86321931657363) (lf 86321931657363)) (node (lf 1098981675319459988) (lf 136352864600136) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 123160269373654) (lf 16443228222) (lf 123160269373654) (lf 123160269373654)) (node (lf 3227973) (lf 7010555475006696325162) (lf 3227973) (lf 3227973))) (node (node (lf 15944730714125) (lf 119857237147676) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570601027) (lf 131956428636256) (lf 5570601027) (lf 5570601027)) (node (lf 62129856929871) (lf 7231871349203642138632) (lf 62129856929871) (lf 62129856929871)) (node (lf 3416479) (lf 130849266532432) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630683653) (lf 1116992772475125814) (lf 4630683653) (lf 4630683653)) (node (lf 11611185285) (lf 9150485879449511854132) (lf 11611185285) (lf 11611185285)) (node (lf 42336231399437) (lf 1130484879725854732) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941693) (lf 6272586620770541846548) (lf 1941693) (lf 1941693))) (node (node (lf 385055) (lf 1117010364661170262) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 100064014712886) (lf 7449485359) (lf 7449485359)) (node (lf 16711868617) (lf 1130507970812559392) (lf 16711868617) (lf 16711868617)) (node (lf 3178785) (lf 8781505947684724785178) (lf 3178785) (lf 3178785))) (node (node (lf 47832447000599) (lf 136349643374616) (lf 47832447000599) (lf 47832447000599)) (node (lf 172627486720042) (lf 1080973869248757832) (lf 172627486720042) (lf 172627486720042)) (node (lf 7181459523) (lf 1130514569895690302) (lf 7181459523) (lf 7181459523)) (node (lf 3260753) (lf 855780693203468336) (lf 3260753) (lf 3260753))) (node (node (lf 846763051944411276) (lf 126454307045404) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97926681079912863791333380) (lf 16107159664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1657386792662138960) (lf 7305766411889671651336) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 10201686040))) (node (node (node (lf 581639) (lf 1116998270033264704) (lf 581639) (lf 581639)) (node (lf 15503515811) (lf 9150566944242804670516) (lf 15503515811) (lf 15503515811)) (node (lf 7449862223) (lf 134699570495500) (lf 7449862223) (lf 7449862223)) (node (lf 3195139) (lf 9932767252) (lf 3195139) (lf 3195139))) (node (node (lf 5435957257) (lf 15436177514) (lf 5435957257) (lf 5435957257)) (node (lf 11216124835161333678096) (lf 123158187999296) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107521051) (lf 1130525563267301412) (lf 6107521051) (lf 6107521051)) (node (lf 3195179) (lf 891800694129475616) (lf 3195179) (lf 3195179))) (node (node (lf 18143619768329) (lf 94568469331996) (lf 18143619768329) (lf 18143619768329)) (node (lf 8523341879) (lf 1008926169741606988) (lf 8523341879) (lf 8523341879)) (node (lf 1099008066820260004) (lf 138002265931850) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424613) (lf 13288210502) (lf 3424613) (lf 3424613))) (node (node (lf 35736342700049) (lf 8043645201829859950636) (lf 35736342700049) (lf 35736342700049)) (node (lf 113812943986883) (lf 126458467958874) (lf 113812943986883) (lf 113812943986883)) (node (lf 2056437) (lf 6124985642184786214924) (lf 2056437) (lf 2056437)) (lf 963856091493089308)))) (node (node (node (node (lf 548883) (lf 1116987274916986924) (lf 548883) (lf 548883)) (node (lf 1008911880453030032) (lf 1035947772606103596) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 44535120453641) (lf 1080989263351119972) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121147479) (lf 7010483400919983849484) (lf 8121147479) (lf 8121147479))) (node (node (lf 106507) (lf 131950724382796) (lf 106507) (lf 106507)) (node (lf 90068884478223274941366282) (lf 900819989488533558) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 1130500273559961622) (lf 6107619411) (lf 6107619411)) (node (lf 3178765) (lf 8191120063133374562326) (lf 3178765) (lf 3178765))) (node (node (lf 10403111059) (lf 85772107743256) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 1116998269160849472) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701911) (lf 1130525563669954602) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440955) (lf 104464745218086) (lf 3440955) (lf 3440955))) (node (node (lf 6107160603) (lf 900805692481929244) (lf 6107160603) (lf 6107160603)) (node (lf 141300197744801) (lf 136353804124246) (lf 141300197744801) (lf 141300197744801)) (node (lf 1621361844068098120) (lf 7453160220494521352200) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3391859) (lf 891820485338775620) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597587) (lf 864791193341919286) (lf 1597587) (lf 1597587)) (node (lf 55528894275619) (lf 100067638165556) (lf 55528894275619) (lf 55528894275619)) (node (lf 99739700883462732043010058) (lf 1130500272620437512) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 25233924200) (lf 111060070252556) (lf 25233924200) (lf 25233924200))) (node (node (lf 95118293082253) (lf 868363) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577741) (lf 1035945574253903926) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134423) (lf 1130511268944838682) (lf 14430134423) (lf 14430134423)) (node (lf 3162391) (lf 7010483408616565243930) (lf 3162391) (lf 3162391))) (node (node (lf 99516339658901) (lf 864774699795087384) (lf 99516339658901) (lf 99516339658901)) (node (lf 11437512784544503578646) (lf 8412697192288196706376) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843297) (lf 16845946950) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 111062083518506) (lf 3227975) (lf 3227975))) (node (node (lf 2214830093) (lf 10469851164) (lf 2214830093) (lf 2214830093)) (node (lf 14161584323) (lf 15301689444) (lf 14161584323) (lf 14161584323)) (node (lf 13503584177088541343790) (lf 7010528434717234380808) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3441023))) (node (node (node (lf 11074084997) (lf 105558217064455) (lf 11074084997) (lf 11074084997)) (node (lf 15369281669) (lf 1008905279020564532) (lf 15369281669) (lf 15369281669)) (node (lf 5436448781) (lf 1130493675819008012) (lf 5436448781) (lf 5436448781)) (node (lf 1720444884563640382) (lf 6272613642368306118676) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1187975) (lf 119853881704455) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 109964048269376) (lf 4228243495) (lf 4228243495)) (node (lf 15101141145) (lf 1130525562998865952) (lf 15101141145) (lf 15101141145)) (node (lf 3326241) (lf 91270202834976) (lf 3326241) (lf 3326241))) (node (node (lf 84023517546408279781031942) (lf 963853891597418520) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559221) (lf 1080973870188331080) (lf 12953559221) (lf 12953559221)) (node (lf 15504007363) (lf 1130534361105285182) (lf 15504007363) (lf 15504007363)) (node (lf 3342675) (lf 108864402407486) (lf 3342675) (lf 3342675))) (node (node (lf 4228128799) (lf 7379508371979579588652) (lf 4228128799) (lf 4228128799)) (node (lf 125907571875973) (lf 981902374967394390) (lf 125907571875973) (lf 125907571875973)) (node (lf 141303419363505) (lf 8781505937789120135176) (lf 141303419363505) (lf 141303419363505)) (lf 1116976279800709144))) (node (node (node (lf 1630343) (lf 13422362635) (lf 1630343) (lf 1630343)) (node (lf 11879637157) (lf 7379562420672666271798) (lf 11879637157) (lf 11879637157)) (node (lf 14966972615) (lf 1130491477332590612) (lf 14966972615) (lf 14966972615)) (node (lf 3260675) (lf 5903651740395191353366) (lf 3260675) (lf 3260675))) (node (node (lf 9731940489) (lf 136354877988984) (lf 9731940489) (lf 9731940489)) (node (lf 16174686381) (lf 131954281152576) (lf 16174686381) (lf 16174686381)) (node (lf 122610245001371) (lf 16443031590) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375405) (lf 8781559994178788212768) (lf 3375405) (lf 3375405))) (node (node (lf 1261025489527668744) (lf 810733699934355484) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 69823216672799) (lf 1026943867054456908) (lf 69823216672799) (lf 69823216672799)) (node (lf 131407143526599) (lf 1130534361910591562) (lf 131407143526599) (lf 131407143526599)) (node (lf 3228009) (lf 122059347443786) (lf 3228009) (lf 3228009))) (node (node (lf 87046201075363972919820312) (lf 8855337969871575646252) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 127007486189767) (lf 1026943867457142880) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056439) (lf 7453151215494289850380) (lf 2056439) (lf 2056439)) (lf 126454307315740)))) (node (node (node (node (lf 1138821) (lf 12080701492) (lf 1138821) (lf 1138821)) (node (lf 2886000675) (lf 8412724198492798189612) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 1117024664419238000) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986667575) (lf 720652913172807692) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155211) (lf 14362001415) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 126456051630134) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 1130512368188047382) (lf 14698602707) (lf 14698602707)) (node (lf 3293453) (lf 10066984982) (lf 3293453) (lf 3293453))) (node (node (lf 14161240211) (lf 9150359763266782461976) (lf 14161240211) (lf 14161240211)) (node (lf 169328347856932) (lf 109959619117128) (lf 169328347856932) (lf 169328347856932)) (node (lf 105784551419033653416149022) (lf 16845766704) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375425) (lf 11140726822) (lf 3375425) (lf 3375425))) (node (node (lf 85772310036618) (lf 8855337961075482624028) (lf 85772310036618) (lf 85772310036618)) (node (lf 1153027620231151792) (lf 15436824666) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1630363545428901930) (lf 7010456377123196321800) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3408249) (lf 107759119499332) (lf 3408249) (lf 3408249)))) (node (node (node (lf 872488965) (lf 12214255627) (lf 872488965) (lf 872488965)) (node (lf 10773132750418740527108) (lf 105565196386356) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 113263322349706) (lf 1103489669972656136) (lf 113263322349706) (lf 113263322349706)) (node (lf 2105595) (lf 7231979437793722482700) (lf 2105595) (lf 2105595))) (node (node (lf 774698310208405636) (lf 16643981323) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488486564) (lf 981884782781349942) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430036119) (lf 1130525562596212762) (lf 14430036119) (lf 14430036119)) (node (lf 3326231) (lf 91269800181786) (lf 3326231) (lf 3326231))) (node (node (lf 702645114753925252) (lf 900803496814116888) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 135802505322647) (lf 8412724213885960978504) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510223393) (lf 2056272) (lf 6510223393) (lf 6510223393)) (node (lf 3162443) (lf 855777394668585002) (lf 3162443) (lf 3162443))) (node (node (lf 86322065875085) (lf 1035947771532361756) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 1884266) (lf 15235342531) (lf 15235342531)) (node (lf 16108085454) (lf 7010555456314998652936) (lf 16108085454) (lf 16108085454)) (lf 1105931))) (node (node (node (lf 13221601413) (lf 12886040640) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 125356405981236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436465223) (lf 16845471756) (lf 5436465223) (lf 5436465223)) (node (lf 17249018081) (lf 90169885884436) (lf 17249018081) (lf 17249018081))) (node (node (lf 113259362467974) (lf 119856096591962) (lf 113259362467974) (lf 113259362467974)) (node (lf 35737416622125) (lf 8412616123096857378880) (lf 35737416622125) (lf 35737416622125)) (node (lf 123159665246360) (lf 1130496975964553252) (lf 123159665246360) (lf 123159665246360)) (node (lf 3260709) (lf 108862389141536) (lf 3260709) (lf 3260709))) (node (node (lf 819738705199775878) (lf 1008889887871205400) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12685058205) (lf 15033172044) (lf 12685058205) (lf 12685058205)) (node (lf 57731139264549) (lf 134703328591940) (lf 57731139264549) (lf 57731139264549)) (node (lf 3162463) (lf 12751536190) (lf 3162463) (lf 3162463))) (node (node (lf 6375596059) (lf 1035926881884864556) (lf 6375596059) (lf 6375596059)) (node (lf 1026930679425286276) (lf 1008926170412744794) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1153054011731837104) (lf 882780300735184904) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 810733698323546119))) (node (node (node (lf 9740205138888510980100) (lf 1080973870792310856) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96768164659336) (lf 8043645207327418089526) (lf 96768164659336) (lf 96768164659336)) (node (lf 62127843434573) (lf 16442884116) (lf 62127843434573) (lf 62127843434573)) (node (lf 3350935) (lf 7010456384819777716246) (lf 3350935) (lf 3350935))) (node (node (lf 11879456905) (lf 15436177534) (lf 11879456905) (lf 11879456905)) (node (lf 16174817457) (lf 963875881829974080) (lf 16174817457) (lf 16174817457)) (node (lf 1126020317460381850) (lf 1130514568285077542) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3309873) (lf 765702103586127908) (lf 3309873) (lf 3309873))) (node (node (lf 88520954929289) (lf 810733703289798684) (lf 88520954929289) (lf 88520954929289)) (node (lf 12886466742) (lf 126459138834508) (lf 12886466742) (lf 12886466742)) (node (lf 131407143297191) (lf 138004682096720) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391851) (lf 15972810832) (lf 3391851) (lf 3391851))) (node (node (lf 88521223381137) (lf 1026915279751970860) (lf 88521223381137) (lf 88521223381137)) (node (lf 127008023044291) (lf 1080990369439416416) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056419) (lf 7305586270103599759372) (lf 2056419) (lf 2056419)) (lf 85771236130844))))) (node (node (node (node (node (lf 286725) (lf 981879282806915079) (lf 286725) (lf 286725)) (node (lf 123708011454621) (lf 131952938975276) (lf 123708011454621) (lf 123708011454621)) (node (lf 8486466157489772093574) (lf 1080990369707851876) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1728691) (lf 6125012663782550487052) (lf 1728691) (lf 1728691))) (node (node (lf 13490004101) (lf 622603) (lf 13490004101) (lf 13490004101)) (node (lf 11812503688) (lf 864791192469504054) (lf 11812503688) (lf 11812503688)) (node (lf 62128917192781) (lf 137998642053140) (lf 62128917192781) (lf 62128917192781)) (node (lf 3383707) (lf 7453205264187376533526) (lf 3383707) (lf 3383707))) (node (node (lf 1812111379) (lf 1117024658043895920) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 1035953271506501696) (lf 3691421747) (lf 3691421747)) (node (lf 794701) (lf 1130500274902138922) (lf 794701) (lf 794701)) (node (lf 3473717) (lf 111061680865316) (lf 3473717) (lf 3473717))) (node (node (lf 10268876937) (lf 7379562406379015110684) (lf 10268876937) (lf 10268876937)) (node (lf 175926223028256) (lf 15436070988) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108016365720617126) (lf 7010393326728413020168) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3285391) (lf 891817185193279550) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204359) (lf 1026919677798285323) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 1026915281496997932) (lf 11476983971) (lf 11476983971)) (node (lf 13490495625) (lf 1130480481410842632) (lf 13490495625) (lf 13490495625)) (node (lf 16577781943) (lf 93467883945996) (lf 16577781943) (lf 16577781943))) (node (node (lf 42333143965709) (lf 15033491552) (lf 42333143965709) (lf 42333143965709)) (node (lf 1351106279510458404) (lf 123157516910646) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 981902380672499858) (lf 1130491477735243802) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3260687) (lf 855766397941694486) (lf 3260687) (lf 3260687))) (node (node (lf 29138736029701) (lf 7084369463003828371480) (lf 29138736029701) (lf 29138736029701)) (node (lf 1098981675319574676) (lf 15436677192) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 123710025162959) (lf 138000521101360) (lf 123710025162959) (lf 123710025162959)) (node (lf 3547567) (lf 891803992664358950) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236565) (lf 1116978477548535836) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 125359358771296) (lf 1597507) (lf 1597507)) (node (lf 131957302001836) (lf 693629116385280008) (lf 131957302001836) (lf 131957302001836)) (node (lf 3539321) (lf 1071965570348154950) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483134469) (lf 126456052146230) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565667) (lf 8412616116499787612212) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436448843) (lf 134699302060040) (lf 5436448843) (lf 5436448843)) (node (lf 2105533) (lf 6051207677487115059220) (lf 2105533) (lf 2105533))) (node (node (lf 385041) (lf 126458199597142) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 1026920779055136822) (lf 3288719403) (lf 3288719403)) (node (lf 15101255881) (lf 1130500274231050272) (lf 15101255881) (lf 15101255881)) (node (lf 3277083) (lf 122056126218266) (lf 3277083) (lf 3277083))) (node (node (lf 1237015) (lf 15436283928) (lf 1237015) (lf 1237015)) (node (lf 1107989974220062870) (lf 1080990367828803656) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1859683) (lf 16846274670) (lf 1859683) (lf 1859683)) (node (lf 3178833) (lf 111062486171696) (lf 3178833) (lf 3178833))) (node (node (lf 720662262378037388) (lf 1008892086894460956) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55530236715075) (lf 16643981418) (lf 55530236715075) (lf 55530236715075)) (node (lf 62129856913457) (lf 9127460872) (lf 62129856913457) (lf 62129856913457)) (lf 83572212465688))) (node (node (node (lf 73735) (lf 105560230330375) (lf 73735) (lf 73735)) (node (lf 1324087980348203014) (lf 12080627764) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 7449731147) (lf 134699570298892) (lf 7449731147) (lf 7449731147)) (node (lf 1157561459784024256) (lf 107762072190996) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 5435957261) (lf 126459139121252) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132681342992) (lf 1008911876090331200) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376087627) (lf 1130512369127571492) (lf 6376087627) (lf 6376087627)) (node (lf 3309863) (lf 7305766425083811184672) (lf 3309863) (lf 3309863))) (node (node (lf 1253401) (lf 9150666008041444212760) (lf 1253401) (lf 1253401)) (node (lf 8523358271) (lf 16643981388) (lf 8523358271) (lf 8523358271)) (node (lf 1603338648727093284) (lf 1130525565549002822) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3342687) (lf 122058944790596) (lf 3342687) (lf 3342687))) (node (node (lf 35736342749209) (lf 819749697295401004) (lf 35736342749209) (lf 35736342749209)) (node (lf 12027628456416746422278) (lf 8855464095949909688410) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 811059) (lf 999873890375827464) (lf 811059) (lf 811059)) (lf 10470088732)))) (node (node (node (node (lf 286731) (lf 94567328989228) (lf 286731) (lf 286731)) (node (lf 864779649611399312) (lf 9150548925446248644652) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 57729259987013) (lf 1117018059967381604) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007221) (lf 7010456379322219577356) (lf 2007221) (lf 2007221))) (node (node (lf 13490135177) (lf 123154631229516) (lf 13490135177) (lf 13490135177)) (node (lf 7181017131) (lf 1035937877672394806) (lf 7181017131) (lf 7181017131)) (node (lf 101553901350691461298487312) (lf 1130493676490096662) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3260681) (lf 91269531746326) (lf 3260681) (lf 3260681))) (node (node (lf 10403094675) (lf 6641530511643681980440) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 1080990367291932736) (lf 12282405043) (lf 12282405043)) (node (lf 1826911) (lf 1130512369530224682) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 7453340379872779288612) (lf 3522871) (lf 3522871))) (node (node (lf 2080612379) (lf 8265006121918684200988) (lf 2080612379) (lf 2080612379)) (node (lf 106115691421873) (lf 15436791894) (lf 106115691421873) (lf 106115691421873)) (node (lf 66527500738633) (lf 82472499068936) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457393) (lf 999903577860980798) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1335435) (lf 1116991672963498036) (lf 1335435) (lf 1335435)) (node (lf 8338730055520019054755) (lf 94566456573996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 1130493675550572552) (lf 58829979623499) (lf 58829979623499)) (node (lf 206716307161192) (lf 792710507210866700) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 81000833945388945089052676) (lf 15301640203) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 131953610063926) (lf 95119232770189) (lf 95119232770189)) (node (lf 12618104419007622332438) (lf 1130500273828397082) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195157) (lf 6125039693076896153626) (lf 3195157) (lf 3195157))) (node (node (lf 99516071190675) (lf 105563317338136) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 13422805064) (lf 1499191) (lf 1499191)) (node (lf 123160269373646) (lf 16845881406) (lf 123160269373646) (lf 123160269373646)) (node (lf 3342661) (lf 792726999885283370) (lf 3342661) (lf 3342661))) (node (node (lf 1946378261) (lf 123155772080156) (lf 1946378261) (lf 1946378261)) (node (lf 5033746499) (lf 136354475212896) (lf 5033746499) (lf 5033746499)) (node (lf 69826572574767) (lf 7453232278088559411208) (lf 69826572574767) (lf 69826572574767)) (lf 3359103))) (node (node (node (lf 4630814725) (lf 100064618856502) (lf 4630814725) (lf 4630814725)) (node (lf 15369347237) (lf 900818889976905780) (lf 15369347237) (lf 15369347237)) (node (lf 5167996941) (lf 1130485979237498892) (lf 5167996941) (lf 5167996941)) (node (lf 1153058959936815292) (lf 84672327663636) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 647199) (lf 1008926172627337306) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 1080963974583681078) (lf 3154468903) (lf 3154468903)) (node (lf 14430052505) (lf 1130512368859136032) (lf 14430052505) (lf 14430052505)) (node (lf 3211553) (lf 882790194729222170) (lf 3211553) (lf 3211553))) (node (node (lf 84022336846697872777953286) (lf 10201579544) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 172627486720026) (lf 1117002666804592712) (lf 172627486720026) (lf 172627486720026)) (node (lf 15504023779) (lf 138001460625470) (lf 15504023779) (lf 15504023779)) (node (lf 3293521) (lf 891809490222497840) (lf 3293521) (lf 3293521))) (node (node (lf 846764701413179532) (lf 1080990364876013596) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 11953940559313576148996) (lf 16644030584) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1657386792662138928) (lf 7453340364479616499720) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 963853892201398296))) (node (node (node (lf 1122439) (lf 105562445430848) (lf 1122439) (lf 1122439)) (node (lf 15503646887) (lf 126455917658164) (lf 15503646887) (lf 15503646887)) (node (lf 13893198023) (lf 1130534357749841932) (lf 13893198023) (lf 13893198023)) (node (lf 3219847) (lf 122055723565076) (lf 3219847) (lf 3219847))) (node (node (lf 3288604689) (lf 131956831477872) (lf 3288604689) (lf 3288604689)) (node (lf 11216124835161333661712) (lf 125357211287616) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 52232909840411) (lf 1130534359360454692) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244331) (lf 909815091028377632) (lf 3244331) (lf 3244331))) (node (node (lf 18143619751945) (lf 8043555121041219354652) (lf 18143619751945) (lf 18143619751945)) (node (lf 8523341871) (lf 119853881704524) (lf 8523341871) (lf 8523341871)) (node (lf 1099004218327990436) (lf 1130525565817438282) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457381) (lf 13288407110) (lf 3457381) (lf 3457381))) (node (node (lf 53330676293657) (lf 864785694911365164) (lf 53330676293657) (lf 53330676293657)) (node (lf 118210990497987) (lf 1080983764853407834) (lf 118210990497987) (lf 118210990497987)) (node (lf 2007267) (lf 6272559594774731063308) (lf 2007267) (lf 2007267)) (lf 981870490002604060)))) (node (node (node (node (lf 548899) (lf 94567329153068) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 981879283881033772) (lf 1335331) (lf 1335331)) (node (lf 57729259986953) (lf 131956831289450) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121147447) (lf 7305631306099873546252) (lf 8121147447) (lf 8121147447))) (node (node (lf 221195) (lf 136348502523980) (lf 221195) (lf 221195)) (node (lf 11544125578) (lf 12214435894) (lf 11544125578) (lf 11544125578)) (node (lf 5839151171) (lf 16442900502) (lf 5839151171) (lf 5839151171)) (node (lf 3195149) (lf 104463671476246) (lf 3195149) (lf 3195149))) (node (node (lf 12013723795) (lf 702645113209454616) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 13422395464) (lf 12282388627) (lf 12282388627)) (node (lf 69825364451415) (lf 138000118644778) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473723) (lf 107763280150566) (lf 3473723) (lf 3473723))) (node (node (lf 6107127827) (lf 109961632350236) (lf 6107127827) (lf 6107127827)) (node (lf 106115557105825) (lf 14362329174) (lf 106115557105825) (lf 106115557105825)) (node (lf 61030076604459) (lf 8191029983444245594120) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424627) (lf 909834882237677636) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597603) (lf 900819990092513334) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 8412535051706494795828) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385855918090) (lf 16442785800) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17249018103) (lf 9395896332) (lf 17249018103) (lf 17249018103))) (node (node (lf 95118293049477) (lf 16107044871) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460010125) (lf 963870384271835190) (lf 103915460010125) (lf 103915460010125)) (node (lf 14967038151) (lf 1130512368456482842) (lf 14967038151) (lf 14967038151)) (node (lf 3227927) (lf 720660608143589402) (lf 3227927) (lf 3227927))) (node (node (lf 99516071190661) (lf 109961363914776) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512780695877238806) (lf 8855419050058031251528) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510338129) (lf 16443326538) (lf 6510338129) (lf 6510338129)) (node (lf 3260743) (lf 11409358890) (lf 3260743) (lf 3260743))) (node (node (lf 88521223397525) (lf 131951865233436) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 131956697071716) (lf 15235326147) (lf 15235326147)) (node (lf 132507192058063) (lf 7305676339897124077576) (lf 132507192058063) (lf 132507192058063)) (lf 3473791))) (node (node (node (lf 13221568645) (lf 12885426183) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 117659824472116) (lf 125906229502117) (lf 125906229502117)) (node (lf 12248998395249496195084) (lf 1130494775330652172) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1720444884563509310) (lf 87970862596116) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1695889) (lf 119856096428122) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 7896107289032050409536) (lf 7449468967) (lf 7449468967)) (node (lf 16711950489) (lf 137999447556128) (lf 16711950489) (lf 16711950489)) (node (lf 3178789) (lf 747685504442744864) (lf 3178789) (lf 3178789))) (node (node (lf 100615582834835) (lf 8265123213309972791320) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953559213) (lf 1117002667207360584) (lf 12953559213) (lf 12953559213)) (node (lf 15504007331) (lf 1103490773510832196) (lf 15504007331) (lf 15504007331)) (node (lf 3359063) (lf 111063425695806) (lf 3359063) (lf 3359063))) (node (node (lf 6375612447) (lf 98967589650476) (lf 6375612447) (lf 6375612447)) (node (lf 125357748953282) (lf 126458199523414) (lf 125357748953282) (lf 125357748953282)) (node (lf 140753663541484) (lf 7305793433487435923464) (lf 140753663541484) (lf 140753663541484)) (lf 83571944439832))) (node (node (node (lf 1122313) (lf 13422911560) (lf 1122313) (lf 1122313)) (node (lf 11208532105) (lf 864791189114060854) (lf 11208532105) (lf 11208532105)) (node (lf 16040714439) (lf 1130494775867523092) (lf 16040714439) (lf 16040714439)) (node (lf 3293443) (lf 6125012669280108625942) (lf 3293443) (lf 3293443))) (node (node (lf 10805715085) (lf 136354878021752) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607917) (lf 136352327729216) (lf 132504104607917) (lf 132504104607917)) (node (lf 1126021967331868874) (lf 16845684774) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178801) (lf 1071944679627030560) (lf 3178801) (lf 3178801))) (node (node (lf 88520954929301) (lf 98966515908636) (lf 88520954929301) (lf 88520954929301)) (node (lf 12886466742) (lf 123152416637004) (lf 12886466742) (lf 12886466742)) (node (lf 131407143526567) (lf 138003608223824) (lf 131407143526567) (lf 131407143526567)) (node (lf 3309929) (lf 13556842570) (lf 3309929) (lf 3309929))) (node (node (lf 87046201075363972919820304) (lf 11543347244) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127008023060679) (lf 8855464099248444571744) (lf 127008023060679) (lf 127008023060679)) (node (lf 2023651) (lf 5682272791614206427148) (lf 2023651) (lf 2023651)) (lf 85771235967004)))) (node (node (node (node (lf 1204357) (lf 12080021515) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 8855446056262632734764) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874249) (lf 131956831404144) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712130791) (lf 8781370831999322030092) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269899) (lf 14362402902) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 100062672289846) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134467) (lf 1130514567211335702) (lf 14430134467) (lf 14430134467)) (node (lf 3326221) (lf 122055857782806) (lf 3326221) (lf 3326221))) (node (node (lf 7748434236364146507923) (lf 774702707247513624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347856916) (lf 117661166649416) (lf 169328347856916) (lf 169328347856916)) (node (lf 105785658228184424664121374) (lf 1130507971886301232) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3408193) (lf 122056931524646) (lf 3408193) (lf 3408193))) (node (node (lf 119857237680266) (lf 10469605404) (lf 119857237680266) (lf 119857237680266)) (node (lf 1153027620231151776) (lf 14630600794) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1630361895557480490) (lf 7231817306008113594376) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3424633) (lf 999906876395864132) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1409359877) (lf 12214951990) (lf 1409359877) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 8043645206227906461748) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119860593516682) (lf 1103490769484300296) (lf 119860593516682) (lf 119860593516682)) (node (lf 2056429) (lf 855760901994168332) (lf 2056429) (lf 2056429))) (node (node (lf 774704907479523466) (lf 16644137080) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8707655931444491223180) (lf 8412724203990356328502) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16577650839) (lf 137999044902938) (lf 16577650839) (lf 16577650839)) (node (lf 3424537) (lf 93468823470106) (lf 3424537) (lf 3424537))) (node (node (lf 810733705035423890) (lf 10201169944) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 855784546461073558) (lf 1035953272043372616) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 17248821471) (lf 16846143582) (lf 17248821471) (lf 17248821471)) (node (lf 3195211) (lf 8781505956480817807402) (lf 3195211) (lf 3195211))) (node (node (lf 103914386186389) (lf 981870489130188828) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161633475) (lf 16108011632) (lf 14161633475) (lf 14161633475)) (node (lf 131957436235982) (lf 104462731952136) (lf 131957436235982) (lf 131957436235982)) (lf 136348770959367))) (node (node (node (lf 11074183301) (lf 963875882702389312) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 15436513332) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 1130507969470382092) (lf 6376005711) (lf 6376005711)) (node (lf 17249018049) (lf 91269397528596) (lf 17249018049) (lf 17249018049))) (node (node (lf 1187857) (lf 126458870718560) (lf 1187857) (lf 1187857)) (node (lf 62126769446959) (lf 1035937878343483456) (lf 62126769446959) (lf 62126769446959)) (node (lf 136354475983000) (lf 1130500274499485732) (lf 136354475983000) (lf 136354475983000)) (node (lf 3162407) (lf 111061412429856) (lf 3162407) (lf 3162407))) (node (node (lf 963853893275631750) (lf 1026904286380720152) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12684992669) (lf 15301640268) (lf 12684992669) (lf 12684992669)) (node (lf 57731139018789) (lf 1130534361507938372) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211615) (lf 130854635290686) (lf 3211615) (lf 3211615))) (node (node (lf 4228112407) (lf 810742499382820908) (lf 4228112407) (lf 4228112407)) (node (lf 125357547602052) (lf 8855446081551400173658) (lf 125357547602052) (lf 125357547602052)) (node (lf 140753663541424) (lf 891787499989942280) (lf 140753663541424) (lf 140753663541424)) (lf 810733698323546123))) (node (node (node (lf 9740205143286557491204) (lf 1117002667811340360) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11812520100) (lf 8412580088802280210486) (lf 11812520100) (lf 11812520100)) (node (lf 62127843434569) (lf 16845537300) (lf 62127843434569) (lf 62127843434569)) (node (lf 3449251) (lf 8191048005539336503318) (lf 3449251) (lf 3449251))) (node (node (lf 11879587985) (lf 131948912394247) (lf 11879587985) (lf 11879587985)) (node (lf 16174686353) (lf 8412697187890150195264) (lf 16174686353) (lf 16174686353)) (node (lf 9224371956382669815962) (lf 137999850012710) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326257) (lf 7010555471708161441828) (lf 3326257) (lf 3326257))) (node (node (lf 10805780631) (lf 7084369465202851627036) (lf 10805780631) (lf 10805780631)) (node (lf 1564854) (lf 1080989262411497548) (lf 1564854) (lf 1564854)) (node (lf 1108016365720846534) (lf 138003608305758) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3441003) (lf 15972810856) (lf 3441003) (lf 3441003))) (node (node (lf 106113677893785) (lf 119858310889516) (lf 106113677893785) (lf 106113677893785)) (node (lf 127008023109831) (lf 1080987063388291168) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056403) (lf 675616916899020812) (lf 2056403) (lf 2056403)) (lf 819749699241558060))))))
set_option maxRecDepth 524288 in
private def p35739 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ac51550df8192437607980e518d1030e205800b205e34746a380c321aa426406450db88ce11ac6b048f18ce6065486b467d81a219f435546798dbe1b9c33586790d121ce447850d58016434c86385f50bfa16248178d4721aa347286cc6e303ba19cc86bc6a501a1435631f863d0bba4342869c09d052e0abc13e50d1a1320b3431d909b195a343c6898c3308d617245f58195213b034435086a50cd619cc344873511e3427403e40c38016431c2fa85fd0b12351c68e82cd0c7e18f431d80c30bba42cc4788c1717d6307c2d890c0a19f1e6439a50c1a05e0dec1bf8381065e0bb437b866b0d421b7c0688267218143361578296a1931b9c3b287388193026486385f50bfa1624166863f0c7a177406490c91ab61b7c371866b0ce61bdc35290cb0b92359465d8d7708d6077406850cb982e0a3c17450c981320b3467f8cab1a0211842e481dd182e034414786a90dfa0ba2863c06b00da33ea064c099059a18ec06484610b92305c5f5828f05d21bdc33586a10dbe03446ad90c1832a32aa064c63b19fe35946ad846b0191030e0058d4701863472064c6e70cf21ce41f383e9075e12a46b684710a65030e07980c300a2027416690c10192344c67f90c584c6430e10b829aa183030c16680c919ee356e10e8262819303cc07780c901861b9c33c87391a6a102c1f383a919a63f2c6ad40bd853a02f285fc3af09560faa85ec63b216d42ee019829aa17301ac1309031042e0a6c6834cc7a0ea331a85bc4c30a6542d66918fed1a4140be04f902ea15f1504297400b9a8e002c83690af06fe09bc68e8c5d054218fc31e85dd145642ce2e485c71af542c67f68d66a15f002c83690ada0863422855c1030216406465650a980f200140a750a78b2e34e2852c7ab0df1423e84780d0a1471e6435b509789563262849c6b721231e64352508f8d4e1e0e7ed814e80174074847809d210601cc6a386410c7a0dec1bf80dd07020e9419d9075212e0a7400546fd8cf21bf2005c4590c7e18f431d800b018a0334848909305ce1bdc3358783214211c42ee90a303b2328464f85c90b2e06545f750a3997632e42e485970b65428684f8cbd03c2322a84fc1d903ba328a005c00b1a39427600483e68017426c22c800b04ee4262005c2cd0c760b9c81686f7001601a4036866b192632743758fed052a165c64f509b812e0264656509981e603ac622509780b6425604e80bca11f027484180731a8e190431f863d057a0dec1bf8381067640741d280dd20ea423c6848c991a3a32c416981d9012e116404e8069205a03ac81f8c38a12732bc0ec8c94a12332b40ec8c92a11f3474846d08d19c5409e04e81c1204d423614f8d08a1171ea435a504f80d2413a844c07901a240a68148688a10f12ac0aa50858f0e1b1a80ec6410c7a03dc80e5083844e0a6a7f4cfe905cd4206178837aa0ff0b2403580d1205a1a941c0867306f21b8c1978260a0fb40c41c0907b865e0de283cc09d017541de0ec814ea0eb06e482c507385ce3fa413050718f521b7a837c7ab0d8941b6320863f20d70b0416290698142088414d50678f521cc2832c7ab0d45418e1c9837aa0c31b340f9501f8c8218f480f505f8c82027404f81cb051e1fda82ec37b01ba0e0422c905b83e2034481486cca0b318ec82bc09f033d415630085f500e201cc829c34506fd4146335868900f1413e08580d10d421a8c352866b0cde19cc36686c50d6e07cc0cc851102a14136086815ca0971ae43c386e4a093053c03c86b50f521a22823c6cf208b1eac357504381420a5a820c09d207f014405e503d8d760874130903b8cf21b9a81cc2070a891df63d6877ca06f03c40f850358dce034433c86a8a05f18ec8175033813e40ba818c21d04c140be08a81a2a05b0b9c815c0d10dee40a63d486a0a04f016405c50258c7611a423290239ad63fb46ba478f8c7a17d42f686388d031a043c750218a1e151280fc0fd203b0e941bd4fb99f7218ba80dc2531fd5406631d9017813e068a7dec6131f791c3e31f863d05fa1782342c6850e1d3fe67fc8710a02b3ffc343c6870f5d404e0ac8344a023184c32b4ff59fea1c42807c309201b18cc805c31f20131e74381c7ad0e05401e30790068cff1e7c33f872107091a1e343879b0c65401e1878326a00b182c32d8638a007184c3195001844a00e238ec6870e393ffe30d86569ffb0e1c19a871d0e171ec43854ffb8f5e3fe63d887009fef0c1c18f49fd829a0cd23cbca1d0a0e27f2360c7970bd11a0e34186c09feb1ec43cd47578f621d5a382c7a10e090c0618080dc9fe718740a684ac9fe3186c1b583329fdf007c01a83d89fdb028c23783b908853fae307835506492e160bb810d02752df65be8b830b162e127f4c6df1fcf1ea437b4fe586ae193a7f1c0d704213f8603a84030c4a10027efc06f01f6060c0484fdd8e6e3f6e3c386b89fb3036406d8038844b088c11286089faf01d423784009fab03ec0be820e9fa7175c7e8c47901b93f3e22d848e9f9b03ec0be82109f9703ec0378189084e02423aec7a90eb93f2607f83029f8f122c7e2c7310be31ea43a34249893e128430385f1064a096c12480389f870d643274fc18c62158c7dfc79d0ed71eb43b54fbd8c623eee32a8fb98f363ede3d887ae9f6b18543194fb38c2e18ca7d8c30b06ca0d327d7c22704e5) (ReplayFast.packedGroup 6 0xa2c1b3902f013e190431d86010bea18f41a18abb15060e7c0cf82070a022b02875c31d0e121c9c3d38632851718042fa8343159904a61a78351061a0c2c184828b02511ab681383a4825344b4893829d196630ec8178c9b225e317c07a90eb225206e46408ccd02d240bc64d80f521d606e466681d322523204034814f0d6a1ae43d487870d5a1b940949031009633e413b8ce4a25f0a8c1508ce504f6347a896c63b224e32cc04f902f193644bc66681a320ea043c62f8c8101c205ac896512fa05e326c074816d225b44ac03380790d121a2c3d487ab0dbe1abc8188cf90252317c15182a119ca09d468f4129813e18ec8948c81025206940cf5129813e18ec894512b813e18ec01e803f18be3204894c10f037a0682893ccb114df40bc88a86410bda18042fa837f064e0d141378a6ea15740bc30085f505b6030c1bf837b21560d12892c30b06da0d3a813c0f7204d31360b6816b18ea41d462647af8f621ebc808512386120d3c38887b10f3618c280fccad0b2e32e250dc0fb203d283e50d8517141d447608590f8a07f0dfc821911b05b6030c31e863f065e0dec1c0903f08ee42662f085bca07f447c88e80df01ca03cc89080d9213240fc63451218bfa17d42c285c0a23f0b1c1648cf0a23b431c17386fb0f321b8c88e903119ed4476863826719e1446e16d80c306f60dfc855c26f0e1f1c3c2dc508780d2345468790ab03c2421a88cc66f1ac1445e07a90eaa22b043c80c4c73a22a31cc62681a718a131ce0d881a918e5445663a8ca7035a314a889ccd103a6327a879c30921e5434e8698c8b03a23232888ccc503a2074c656902f19251e0e3c1806b0dca09a2376c29501a2419437650ff8f521baa870d0ff21c23162887c63b1a223fb4687507f81420a5c14d829d042e41fa886c38105d9442e068910991fe40c2883c7990dc544166498c791866440e0b5814ea20303ac0728c26a1ff0a941508cdca1fb1b44346c7990d19437e03590dea1f705b40f850f980d203448498154a1ef18ec25484ab0a66340287ac0f301a143ce18e8ff9069d41f63d887108cdf18ec86e466b843a01ac14a86eb0dda19ac33786f70dc241f417350eda01218c2869c1d303b2329a852c6ed214a0ba2061c00b0186434a874c1a50331438614f8c549fbf014c7ef50df807e01e286cc3092017402c31850d38c0217d482950cb8f561a5a815d02b05d11e160ca80d08ce735940648d7685cb016c05c40c3a05e351c68e82cd001618ec0618fed01920b943c28cf11a2a32b4688846d019234540ee809b00d619cc06880f31a2519ce03586a50ce61b8c13388d5865e0dfa3c2c0a1052e0a6c120827e85cb030c064902f1a8e3474166800b05ca1e142cb90c11956235468050c1813201ac10e8d5b052a42ce37088f18f561bb246acd470016347406182e50f0a165c31d85fd0bea13bc2c08be88f0b0264064863b1fda40bc65c8cfd1ade077410e846d11e241fa172c099019218ec7f6902f059a1e142e485c705ca235465c8cfd1ade0774848c06b1ab611b481a48ffa1221b8a46ac63b0b2e35dc47f806b2166235247fc4671aee026447f86730dc6356c6814a15840e0e9247fc6a501a2077465d4785819240bc1668a1508ce165c2d987850ce61b8c47f8d01217b01ac6ad48ff8c7e18f42ec863b11fe2fbc6ad90b389de32aa50ac099019218ec7f6902f059a32e467e8d6f00d6356c23681dd0dc619cc35280d111e303cc6b640c988ea42f2061d02f1a8e3474005863f0c7a17f42fa858921a6030c47885dd019123c6166863b0b920b941478be90132431c67f8d651976356c23588f10dc503261478c168187434c00590c70bea17f42c4902f1a8e3474166863f0c7a030c6558d5b0dbe19ac37b85dd197603cc2e490ca818718fc8698a1501920264061800b218e17d42fe85891a8e347431e85dd2166430286ac5ab17d9430681782cd0c7643a460b8beb183e02d487385b12132430250ac00b0bea17f42c48d470c7e18f42ee90d88193434c04c800b218e17d42fe8589205e351c68e82cd20da032486a90df0542039450a50df8132315c6288c531ab603bc0e89034a1bb028c21f40c99a3a351c86e80c921ab11842358d64819341b486980990016431c2fa85fd0b1240bc6a38d1d059a18ec06480d706f6285410682a10a5e4352064d06d21a6030c00585f50bfa16248178d1d1a8e18fc31e85dd019243641508c6318a231a42e4841521d2439c61350d9a1c228a286ac09918ae314463590d91ab52856166863b142a28a451685ab2181434e00590c71a8e347416690df21a633c46878c3308d603ac86a8c5921da438a878c1d10352034405790ef8d421ea434a50d5a1be002c8698c331a1e4354876c4151a25434e050829721a641b286fc0c300e2190431e90df01420a5c14d837b20da008407a809102fa0e92875c09d00a202e2874c63b17d6064c4e750e780e21904873809102fa05e40e450e78c82439602880530399437e6a38d0f08d640bc84d800b218e17d42fe85891a3a0b3431f863d0c76177468980f321c9030e00590c70bea17f42c4902f1a8e3474166863f0c7a18ec061906d2086426c86f8c591a1e039423585dd1a2643962e490c117d5438e01e867900fa098c34480170cd61cc41f350dfa05e030c205800b1a8e437c68e50e1945a)) (q (ReplayFast.packedGroup 6 0x1046748cfd18ae0ebc0c84ce980ce40d262ac6a30f5619b435087a90d2a025c0338ce918aa0ebc01e8191832202b28f9c2d9012e076c03380d10d4a1e6439a863b1a2233c48f88d0f019211d48668c92a3e3471c68951e7a3be47946ba91e723df116c6be51e79a3202848418d0506c645840ed809700ce18ec06886a10f521a246778d6b019211d465290cd8a66042c19884a921f133be67784151af933be050806700fa00f40208c6f219a33ba8b4c6a50f321b8c35087a90d12346405090831a0a0d8c8b0806722d208648b5829b04c2059c0148033065e0cc40ae8ca4a3cb076c04b863b08f214bc29a91e52296458c2de8d0f23da170c8f38d170e62105c3d487470922344a8f6d1ed1ac2116c6b251ed88c611746b651eb85960b5467951e988f2426631e863f2131479e31d84790a6612a403391bb075e0faa8f2c63b08f214cc2fe85f50b82478e25b8584a3c3042c19890f8a3bf13a469f442da3aa02b42168191832200628ecc0a30c7647648e451dda0c6334a8edc3e523b30e9c22051d78b56064c4e651d5807a02c28e9c0670142420c14d8cfd042e0b5c81a51d180ce40c28e7c4730cdd47360758463230d472e27484ed1add471e22d8067075e471a8e4c067238f10541f351c58cf240c28e1c06721060a6c680822105aa467c67651c181d6038462d51bfa0aa0c02885c45f01da019c20a84910a220fa283fcd77012e116c83f8d15059e442a83fcd7708b6025c050829720fe0bc469451bd81420a6c01b863b08e6110a8ddc0671a2235b4050908301da0a6c20a8cfd04420b54674919f81a201048cf51b9a2c635928dbcd81095632928dac34b193546ce8a58d08a3631aac06851af994613bc64f51ad9b0213bc8114d55a35a0b441698d4b22c635528d6d14b1a16343c8b19048a3571e6433851a5a0924692811c63b204546a631d8d4b1aa23fb42778d4ca34f443c2778d14a34b342c1698d54a31f110c8c783b31a91468e8ad834b1926345432884ab0a414686068919f8d421ea4344807ca33b33140d38c78a33710540b5807aa33305ac0a8519780ce05b40a851958956327a8c9c129203e33028c8c597087126fe31d865109de26fa824c2d12091463e35087a90d12019c021841100f9463631d874b0ea21e6438d87350d560f9c06883a7075e0b442218d10a31714ec2f851898d1a1d2a8c3c417213b019c84e51858ca2042c27781990a12147a8c1cfed1add460625590f8a27305b489c50dba1b635ac2318d74a2ff1a84068517da2ca0b2c685517ba13632b48bcc21d206945868b082d705b233e28b0cd0505aa3552858d0b11add40d681a82628f2b1eb43ca85e8960b0d948b04a7d8c7629f41b68b04a2ef0ec41ec516b80ce45aa8bac68d0df545ce25b8d4aa2e303a48b7c067010145b625485350a5945ae0208078a2d334641548ceea2cf019c844516585a20b1c68f505180ce41428b1c57d0b8144a601e803f18ae44a463b50a980ce010c20e807aa0930b6468c46bb8a761242009c0670d761d9437382610026001c82446bb80ce1a4435d90a8a04b11b481248ff91fe099a8b0c63b06ce2af2828d0510d41457e68f83311929419600c80d120ca19b2379c7650de5337e66f90691a0d45760869158a2b7455c66042a984420aa28acc0710976057a8abc34b1a311cb63cc872ca2ab1c6c39d5153813a0aac14b5151a1de03428a7c6a301a117c606884910be21a828a6cd070696347a8a5c0a121054526898838c855302841548298a28f17f42fa8a6ea287019c0709142a28b05ac63f5143815a01ec8a0c68d0d3144fe085814ea27b0d9c1c2513b8f661c4e3d68712a273019c07481d303e2053c638d0a30da11bc63c386f0833f190404f863b033e406408781cf014a40bc6268c7102de323289bc751226b1c6c34f51338de61d9434e42e5813a03e415982e4a2631e7c390467d8cfa1d4288dc949024a26d233bc7650ced40a6068902900f5430e30986308f3f1e843cf501d8d5203427f3ccb3205e326a3dccc990ed340bc65847598eb21da43dc471d82d20c7a375c309063d04a68988129196234bc81786410c7a1bac30085f506851bae1ce871c8cd71bac7f382e6851701ac8188261218632b2094c37b226204a41458caf223632ac164806b207e41b404e80c30702415480e837f01ba0cbc2398cb91976026c079866b05ce32b437d829b0f32085c3718260a26304a430085f5226232c4817837f06f60d141789132a26318042fa9131196644d4178871d226e0d9c1a0826f183544de8988cb3226a0bc438e86010bea2c341378340a26b44c465986010bea28bc1b689e7068244ce1378a288e3b1c741b2836d16251c76566836715051c461c2871d0e2144c681786010bea0d0c89882f1145e44cc4f351318c0217d41a1913115062c4c899c36d1a5d44c630085f5068634bc1b38365159929be2c085850e1f11dc2de45eda0120c72145d0ab1a3904a630085f502521c443d88701051632c4817837f068a0dec13785ed0e1e030a2f6c37f04de17b42fe863f04ea15b4537912d046e3012897c6190a2a195a145c28b1a5d44b6184831ca24f19bc6a64c019a9a119c6aa4ac1813e0a6401990189577085c14c412982520a2e658836305160db41b28b130c762fc404f86410c7a0e7c0cf82070a023002145d02f06c6) (ReplayFast.packedGroup 6 0x1a8435187a90f561a5439f91a3086a00241a58c639a1e454c14b8c63053a02c28d1c44918c6454c39dc34b1a1d07ae0c8809700ce18ec2fe85f507c6117420a873b224245842c481eb1aa2351c0ee91a283d70f8c39d912122c2117404b80670c76076c06881eb01fe46ec0518443005603728ddc6a50f321cd42fa83e30bfa162422e8191239218ec1d78d6f1aea44763288bec83d70f8c89086a50f321cd435187ab0d8a1a843d4868903b617d42fe85890c76437431e8545082a11740f591c897b70d2c8b441eb8322025c033863b001200541d7807b033233440f58bda8e77105422e83e30322025c033863b0bfa17d439d8d5119f2077488e8d4722c216248d1c0d117da2fa435086a50b561ea43cc87470e6a124428a83e8a23b11740c8809700ce11cc6a683af238e1ccc39a87ab0f321cfc352843501a211241678b6d98be454c685473b882a11741f1809700ce076c39d916108f6034435086a50f521e64344873516da12a488e91a302ce01ec00491c8a347036c06c863b02be467601a8440a23b025c0ed806701a21a9c3c3876301b206440c691a323860a6c255821719d232425b6c6a50f321cd406c841508ba019c31d91da8e77076c06d80d908ba025c0338b6d0e7612a488e80d105a20b546808cf109560a6c648803302fe057a89ac17f01b6315e30085f50682058a39dc47303b6036420a845d012e019c8ce80d105a20b548dd8cf1075e454c14b83e518ae0a7439d8449226a47528cec0670d4a1e6439a878507c92db623981db08ba064404b80670c7618f42a2911d01a20b4416a91bb1a0233c466191530a76315c2248b6ca23b11cc22e86a50f321cd43c291c8a18b036c30085f5218a0d040b250c583b6036404b80330206043414d8199069646723c2c1db012e0ebc1a591ba832343140c880e901d603b46a791dd1a4d064688e87850c76477c0c88533096e359288ec785032248b4917911d0016484a88ed0c50322477c31d85330f0a48b49178d4708c2452c254809724260dfc831832f0676489425b8d0f193a0b4c88e522fa2c634d2916d1df0322484c915c63b0a6618042fa837f09760d1290cc0d121260542909c78523be18ec0c88533218a45ca3c2c191218a48643c292132132002c6a752138f0a486486292130186353a914c43f1a99484e1f1819122411e1690c863b23be064429785350a6612a4862809700ce117420a92132296487c6a3800b1a16347c16985c909221d4438d86ab0f09489e3b286e704c5486690c8d3ca44b06340e890d3199a488e19d837ea443452c6895219a43218ec8ef81910a5e19bc8a585350a6612a4862809700ce117420a921f1a8e48846a68d1120c60dfc1698cd1065e0cec0e8911d193d4886033819123be18ec29984a90a5e14d490c8415243e351c22e8097075e0f9439887350f521e643a386a50922122c224842f0f0a452c16985af18b2241407c920ea43f11742de85c31f8948661f18191218a477c04b80672242351c23592132432485c39a87990d4a03440e8921f23ba333290fd0631a9d485e235863b0a6612a40339217074e0ebc90e91ff07d1487631d921b8146110a90cc2d719fd485e235863b0a6612a403383eaa427019c0c891df0c7614cc25483e32242351c20a921708d6025c9094fc587d23f14248521788d61a943cc873507d1484e0ca80d105ae33da0c8d1df08ea34d469e90c523be11e423892130322002c2768d4ca42b1a943cc8735238d484e0c891df08e243140c9819709da35341bf837b20c60cbc19d838119a244e464f4191a18a477c23c8d4703220b4c2388459012e019c0ca80d10d4a1e6439a86e319ee08748e3826911aa35320c8d1df08f243140c892132296002c6855213a3be11e431e863f0322177420a8d4708e211d422c80d9031a17f42fa858921a20a5c14e819523f3484404b806723f2348c2e4902aa4230b3416b8cf2a1a3019c03b90d11a0d06468d991df08b2025c0ca8193242245b40c891531a1106468ef84791a8e11c422c8c590322315a908d1df08f2351c23884591a2233f40c8c2d7032145b601e83af089202bc34c86970f321eac39a874922d9431686280eb01c203b4693834b2419483e03980dca41b31a48a98d12a41734648a98c6ea413106c24552078bfa17d42e091f50b09481631d92010a6612dc6b552038ce632828f0c1db012e4782900c47508f235aa8ffc4151ad947f6033800900f943161a590c4a3e311e46be516d80ce18ec20a83e522da122a862d1df0c7643148f3c0a323cb11c421f49878706261a862d1df23ca43148fa90daa18b479c16c81db23be025c033863b01a21a943cc8735218a452c68890cd19ce343a866d14b23e143168f382d9012e076c8ef863b23e643148fd84ed1ac2032423a90cd193d47ee31d8ce719f5431605082d9012e076c03380d10d4a1e6437191f9218a33f28fcc09700ce03441d791f701421a8c3d5866d0d421ea436b8689012e019c14b829b053a008401982170442336c020801900f208f408381670636050463b51f7814210b6033829b042e40d20c8c0a1012e019c06891df0552454c14b829b053a085c0c891f5085a35828fac63b19cf11d462ac4b70a6510b635187ab0cda1a843d48695012e019c6738c63008210b20c8c09700ce034435187ab0cda1a843d4869518aa))) (q (q (ReplayFast.packedGroup 6 0x31c623b8d3497e331c40fc4bd18f0a07ac1bf833b065e0dec1c0836320c648948a58191012e019c31d841517e2351c5e88d3f08e22f6c16980d10d421a8c35287a90f561e64366873f0e6a1adc84b84a90a5a14d489a8cd1193e05b40fc5135875e464284bc3e5002a0ebc0aa8c9e97a310540c8809700ce143c5e882d301a21a943cc8735212e0fa25f8c4791a7e17fc3c281eb06fe0cec2fa83e308f21314831863d0a8a0d8c912914b0322025c033863b17a244d4068829117e22f7428a8bd2a26b11cc3c281eb06fe0cec1b19063244a019c35287990d6e48546688c9f02da042c255815097a317fc2fa83e3098a18f42a2863b198a324c29d84ab17a143a66858d4b1a8e3fb48e18d4c8a43452c03980970ca2148428f84a9069614d429d910f230a3314649817f02be084408190e8a19b1a943cc8735229643346884ceb86961a9c3c38763032245a432885370a3d33a639d8d4a97bf076c0ee8d5097b746cc0f546738c7a079429d85450ce51e160f5914b1a121b5e1a58d2e8ce718ec5f18bdd05220dbc68544378d4a1e6439a91c723921e146a641eb8c0217d40f5837f068a10dc22c8bdb0ce6448406486d68ce7351c812846b0ce52f6e22c845d2456477221bcd3d086e07ac1bd9063032218ec31e922b0a8a2f6c6618d010a762f8c5ee88cf237e16f45ef85ab1a8d2f6e8318b0106f62f6c5f6cd4705fa16f221bc1eb20c610dc0e88cca886f10dc6a38cf703d62f6e1bf832f012e019c16b88fe886f10dc69e48ff91fe034221bc1eb20c611e45808477086e34d2580c1dd03a2335221bc43719ed23461679030886f07ac2398097086e0b3c69c83af238e064404b87330f561cfc21a84491a12454c62e443786fe0cbc03380d10d4a1e6439a86e32392005c13441eb83d6353c0f581910c7610dc22c88d10a66481c25b89bf8c76116486e90da91a318ec36b90251b0211ac233918323b51b5e22c863b22423fb46bb84651ad910de0ed81eb012e019c21b86d7240e458406886a50f321cd46be921723f610dc0f586d703b6025c033920722c2034435287990e6a35f490b863b0a6612a428791e124051b5e0c8863b0bfa17d406c847508f211c48f88d6d0b122fa45f6859706ce16ac8f98b0117d60bdc14b443783b6025c0f584370dae23446be834b0c763fb41f181db012e35dc4df91d3221d26fe03a81910c76194446e80dd031a190407c80ff241a334c0e581a9137d23460f581910c7617f42fa85891afa23445f48bed069619442d58d1505f22faa36bd1210b7a01d417c8cff1a260b5410e8ce8886f076c0f5809700ce036421b916101a21a843d486950d121b5c1a58d13241a0aa414d8297007a33ac0108033042e0a748b5823d015a059c18d8125034a04ec643443783b607ac04b806708e611dc6b68cff1aca0ebc16a80d10d4a1e6439a83e7082e35ea0f5c1eb17b610dc0f581910c7644d4299852f240e12a429a8d4722e618ec2fe85f507c6105424185890e622fb45f487a90b561d1c24851358322025c23a847908e2352c6a38d4d075e471c89a909d8e66318e3d5873e886f07ac21b8bdb88b21174230845b240e408a21bc1eb0c7610dc299920722c212dc31d85330952025c0ed806701a21a943cc8735090633ec8f084bb1939120e033841507d110de0f5847922c2025c0ed806701a21a8c3d5873f0d421ea434a847108ea03640c88483082a48046b091a3086e10d42cb800918c5120e04b81db00ce034435187ab0e7e1a843d4868908ea11c40c884831ac2468c8fe84348907025c0ed909c83d7064404b80670c7607ac5ed91dd0906354467c8d4b03ba01d47f68d4d242645846a380d10d461eac39f91df2269484e2de82f91aa6342c20f82cf2375477631d845f08b642c2241c1db17b607ac0c8809700ce18ec8ee916101a21a9c3c3876323b601d42418d011a0a194446e851f0a76330c686c0ff01b9120e31d8fed012e076c03380d11a1a484c1a58482a45b12f40af44838d4e1e1c3b186a30f561cfc0ed8191012e120c8b45213812e076c03391df802e40d2686d1df069618ec7f680750d4e1e1c3b186a30f561cfc0ed8191012e45a490986510a3e2cec68691d305f210d42438bf29a1b443c21a8421088a34328eed1210b7a01d417c91dd069633c28eec1db012e0b548dd841f0696345a8ddc06701a21a843d4868900fa001c81a42f981420a5c17c80dc97b707ac0c8809700ce18ec06c845917b635446a581dd1fda11dc6a691611a8e034435086a30f521eac34a873f226a00248dd8d0b2387165c2238436a377454c14b8c5f053a11240585135a32210d4685844922a6317a5edc45903d6064404b80670c76076c8dd916101a21a8c35387ab0f0e1cfc3b191dd1fda470c5ed91350696120e31d92130ca2147c2418b72a42735bc68a843522a61124635513583d6019c0c891bb08b2025c0ed916101a2477435187ab0d8a1a9c3c387630c763fb489a86a50f321b8c00b8262a26b076c22c80971a0233f468286510a42147c254853b230a330c89a8c90a38718ec7f686a30f561cfc0c891df17b6470c3288b3b07ea2fb28e1c1db08b203640c88097238635bc8c88d148a43194429051df8d421ea434491fca3bb06448edc63b0bfa17d46b38d6b0b1244728ddc1db08b2036404b847308ee358467d82d501a2) (ReplayFast.packedGroup 6 0x34435187ab0d8a064401d8005000e00f40cc8cef18de069414e80c097a3120c8b0863b032202040c7863d0c7e1774216866f1fda148466f853323f648148f984c3095247848da4521885a063c31e863f09061774040819117de452c8d2873b03b6148239dc63b1a8e352c68585c91fda2f4a290c09700ce034435387870ec61a8c3d586c52296035c24180810322063439d847517a214848ad4bef885a063c31e863f0906177404081910cde11d45ef863b03220204241818f0c7a18fc2ee842d0cde3fb48b080d9012e019c6908d471a9a17245f7902b0b2e0a7414b8d0a9a4306440408483031e18f431f85dd0cde11d406c8cdf05360a5c10b829d19de34146388d0099df025c03380d10d4a1e643718191205a09841978b0499bf063c31e863f090617740c8818d17a2456c638c63b0b9219445f9466f8bfa17d46b5858919bd10b60c784831a3e34ac8a6818f0142420c67982d903b6025c21644838102063c6389098886f42dc64d41eb9a4211dc84c4081831e064431d85fd0bea18f431f83e3086e1774040800b1a8e16245f590d517d102060c7843703d61054033863b0102452c8a6848317be351c299852f0b9212a429a8fc4890710dc040914b234a06440c7863d0c7e17748a681eb012e019c31d80d10d461eac39f84831a8e342c2e4913511b248a2241c4370102452c8d2809700ce034435087a90e8e06440c7863d0c7e17748a681eb082a0d2c31d8d190b922fcc24886510a6a14bc68a4081831e18f431f84370bba07ac1f18191012e019c2fe85f522c2162404080d103b6351c66f8d1e81030f8c2fa85fd0b12458431e863f0bba105431d86a10d4a1ea43cc86890e6a1b8c24184a90a6619bc66f91b700e2020266fc5c917d5020625480671a0a46dc03e8081000e059c130832f02c519be1f185f50bfa162431d8d1f1a5644746944437831e42640f5c18f032218ec31e863f03d6452c21b800b0bba453433781db17be351c68584710b922f4e6a6859717dd19be0c781eb229610dc005914d234a105404b806701a21a843d487471a8e17242488507091910de0f58479086e2f7c911909e886f11cc23c81eb229610541f1818f0322019c31d85f50bfe10dc1bf832f067613143378cdf058e1cc41488bd299bf105404b806701a21a943cc87350d6e425c69f8cdf23291cc669484ab192919be1f18d151a22324c1d7908709561af48aa83e4886f11cc0c7809700ce19bc23981eb2296063c04b80671a16341c165843683d710541f1818f032217f42fa863d0c7e07ac2ee858919de1cc40ed8d4717d6172485c8d1e97d718ec5f550b980ce19e485c4731831e07ac061818f03d633bc3988415219a0d2c67c50cd812e46ea677d2111a8d1cc60c780d9031a10540f58731052e0a6c14e8037012e019c06886a10f521a2486691f919dd433631d84408e630f8c2fa85fd0b1218f431f85dd21a234620f5c415031e019c23c81eb019a07745ef8d011a520dec1bf8381065e1cc48e28d148e63036414d8297042e0a7483941eb88f2063c04b806703d60dfc19787311a0234a416480d1221243a2398c18f0e620a24866911f059e33ca866c73103d60dfc1978473012e019c06886a50f321b8c66f91d119f9337e04b806719b74854068473183d611cc06c8415031e025c03390cd053600cc10b822121d2337c1648cfd19b6010403e86890f521cc48e34cdf81b6063c04b80671a46337c1d7804100fa1a243d487310cd20f9400c84a90956041c64a8c7b02f6057a874c0d9082a0dec1c090cd052e0a7403380d10d4a1e64371902d21730dfc19780d9217233ca866cd0719e20b248dd41eb88e6036420a818f012e019c86681eb053608848748cf91a3e3394164919ea1d3063c04b806723d610da866c473031e025c033866fa2ca10de21b80d083d7063c04b8d071a1633c416591ba831f07ac0c784591aaa43348dc8d4708ce19ba866cd5508b2118c337c66f1ad9355622c845d08c2116c8119163223134d66898ce98696353a5edcd7d0f0b11dc6b2418f831e34f2339c4791aed063e0f58073012e18ec3c2867303b60764912906301fe2f7c64d80dd0a66130c04e80a31a96317c6a6818f22d919ce3398bdb03d60dfc19d832f06f6418c3c2914b032218ec69a8d470b7a46fc17b88d7051e2022339c78503d619cc6748d551aa247d46a54d55a29618ec675cbd10a660d2c25b8d0e99d3025c033878503d619cc6aa80d10d461eac39f914b032218ec6748ceb21d133a63c281eb2296458c67446738f0a07ac8a58191012e019c3399183234a034435187ab0e7e43346858d47226a449a866c1eb0cde0d2c866518383d6452c8b4917397a235428b4c41500ce18ec299852f095214d490f4bd186963452339c78503d6452c0c8809700ce18ec33991a501a21a8c3d5873f19d6342c6a391351a9a028c8c74673882a1e140f5914b00e6064404b80670c7616f42e18bd10ce6333407f80dd013a028c62f8d4d227f112444646738a1e19cc8c54bd183d61e142de85c3229601cc0c8809700ce18ec5e880ff01ba028c46e843706de03425e8c50f082a064404b80670c7a15145e8834b19892f4631d853b0d76233c8c6478583d6452c3c2836320c60dfc912832f06762f446388d471a6b025c0338d0905a6034435287990d6e326489f816d1995)) (q (ReplayFast.packedGroup 6 0x1e0e06c863b034600cc14d810f020640bc040812917de11c43c18cd783be329464f8c6f8b2e324a3c1d0490f052fce19891028f0703b422c80d900ce1cec67e8a7d193e1e0c6424bef87c6036431d81a3006a110423d4bd599b241d46374783843a0cc40b58782957734646788c930ca20cc4565443381da1164040812900ce330416c8abb2296426c80f84710f0a10ca55dc08119820b6420a80ed08b204a46558abb203e11c421f4abb8102019c8a990e318a110fe0408cc107c617d42fe858905b203b422c80670f0a11ec65e865111f610ce06886a50f321cd48ec436f8102190431d852106de32cc6a7809f20b2068c013810f157602047f38cb30c76027c0d1810f190205ac895806708b211cc23c84771a9a35446a583af17e50dbe04086410c760dbc66b836f086602043398bd5087e44845f791f523b910fe21f85bc97df0dbc2de84330a42020403386010bea448403a91f505f20c043c2818f069240bc65582d522f52f562de83e3087e4482339c63b013e02740518c51227e32e221fc2ff241d0dbe2198521010218ec2fa85ff01b21164239847908ee1e14675843f197619cc6b6902f0346026c65084c5020612ac5ea836f17dd33ae04084790f0a11dc22c80d90a42019c5e8809905a2034435087a90d1233aa21fc08108f21e1423b847308b2036421985210c7617d42ff843f14fa32e46b7809905a240bc0d18c9f098a040c2558bd517df0db487c443f887e452c04084790f0a116406c852100ce18ec5f7902f0346040c08791c70e761cdc16887871a2a324c63c86b919df12ac8cc4c718c0217d41a1827297df10fc8a5808108f21e1422c8521195a0b4439d443f810211e43c2847308b20364290863b087e33f453e8cb91ade0b5404c8bee887f020423c878508b2036431d843f034600cc14d8c7105a2336e16a8cf098e3148439d443f810211e43c284590a4232ac16a873a8867148404086410c7610fc6598d4f013e41640d18027021e2aec0408fe7196618ec04f81a3021e32040b5912b0252019c22c847308f211dc6a68d510866352a21fc5210102190431d8c71087e335e65d8c87813e41640d18027021e2aee66d80dc887f148463880810c8218ec21f8abb22c632dc04f90590346483c0878cda957714846388abb05a20a24040812900ce18ec8908fed190e027c6558cb908b610bc44d837122f5321e31d852118e244847f68075087e16f455d82d101320204033920701ba1e148ee80ff01a21a843d48747190e33f46b9841f2375321e2e18521010204a42178fcf091a107c6bf853b19ad10fe2908c710b7a170c55d82d101320204033863b08ba45a43c280d10e761a8435287a90f321d1c39a910b197a35bc04f843e98e3020423c878508ee11cc22c80d915760b4404c80670c76034435086a50f521e6434486b719d631c465d8673205e068c6508103021e12ac8cc8c8699d70204033863b196e40bc0d18c9d021e320c674c03f19bf05ac03c4c718102019c31d873b197235bc81781a3193e040c08784ab233232125f7d02f0346327c081833123012aee04086410c762fbc55d914b1a2632b46aa809f20b2068c0878c71241e336e07c80ff039d31c60408cad205e324c31d809f0346043c63c816b007e04a4033847308f211dc53e8d1517a210ce2198bf3882a12ac03d83e517a7419c34449bf810218ec6598d0b013e26fa55dcbef01022aec89085bd00ea0f8c17c910f1a2633c468b809b08b60b5420f91f50f0a46ea55dcbef01020364239847908ee2aec5e88a7d0f0a0b545e94bef81c203b49064bd381361164040806701a21a943cc87350e7632ec339902f217e32825e8c0810c7632dc4df8d0e9577020431d8cab137e33c253ec0810c7632e468889bfa176068a3c2c1df03c6328c8178cbc8e77019c04d8cda8cdf18ec2fe85f50b122fa2040c0810a4303b469e44378c8218f421b86010bea0d0221bc39d031f2c1453e4081831e0202216c63b2161020621680810c7635f423389bf1fda35b20c7c42d031e116484c442d831e10dc0618437085a02040c7837f0a420b1c337832f012e33fc19d909919421e14339810b03b24602337c42d0a420b1c21b837f065e0dec1c08081012e019c81886e70dbe1d943d486a90dee034417681dd0b8619cc2de4521886e10b4040837f065e0dec1c080671a2602848419043053633fc14e8217059241ca21bc081086e33a491044838bfa17d42c04437886e063c8b28081012e019c67f8d4f043a076c81a4437885a020467f8d131a9e0b54050829b052e076c10b829d19dd10b60c78d1c8103063c040845908ba118422d90992045064631d90b48103063c24180c3031e18f431f84830bba02040c8863b085a148421b914b0e7619bc6388cea8cdf120c21b914b032202040c7863d0c7e177421691570e7510de290842d031e18f431f84830bba02040c8863b0cde2aec0ed81d9086e2f7a55dc48322c210b40c7863d0c7e17740408191012e019c5e88d4719f21cec2e480a1205640d414e8aba97a3120c8b0809700ce034435087a90dee10b40c7863d0c7e17740c8863b17a217245f9836705d92f465e880a10906458404b806701a21a843d48689032202040c7863d0c7e1774216866f00ea14846828bd300fa102c20d8d5f0762100425484bd23c232925e9c09700ce) (q (ReplayFast.packedGroup 6 0x68c087810318e240bc03380d10d421a943d487990d121adc2ee86f72252324466f8c768def026c03380d10d4a1e6437186a10f521a5414e8081025240b4582903504ce10bc0038219066202c464782af189d17760338c9518f62fcc67945b58c76027c0d1810f020640bc49e8bd08077020466086a9195e32e465b8cab0136119c01d81df0f0a0324645403b81d6020403380d10d421ea434486f70076322c19888fe807703ac0508081007600cc14c829d05d2172465d403b80ea028404080670b6a45ac03c8ca90076010c1108039076232d22dac07502ce48b21b8c8fb06de0204094837122961aa48178c710b6a335c354863b013e068c087902f20920f8c86d80670bba1cec6888c9f190a026401f816b01a21a843d4868923fe01ea39dc63b013e068c081902f20920204094806701361cc406886a50f321adc39d85330a5e12a42a0819f02a11cee82480670136034435087a90d9a1a240408129205e1cc431d809f0346043c82c81a515761cec8b68597189a2f541c181f08bbb1aa431d809f0346043c081902f07c6436c040812900ce177404d80d10d4a1e6435b87311192165c8db9199191123260338c7919de3452398cc6f194917760338d11193e32146b7809902d612ac90c45b59a46341c2cb8d2a86e323ec1b7808122c20dc481785b50f0a321c3c18aba8b6b0dbc47d916106e218ec04f81a3021e040c01986010bea40bc1a48c7107c6436c2ee85b50a6614bc2a084c70996067c494841523fe35f467f809b23ee24f22dac8fb22c20dbc1b8809f205e31c431d81a30066040c08785dd07c6436c03388c901a21a943cc86b717de23ec1b7916106e240bc464863b013e068c08186010bea0d2463883e321b616d43988ac1053a320a464c5ff0bea0f8c26285fd0b12026c64f8d6f09562322641c067205a0d9447f47319a46457c64a8731013643e22dac371205e31c41f190db00ce16d404c91788bbb0a6c675437187c617d42fe858921b6020431e863f198232bc65c8c830bba32ec2e48371183d320e04d8081195e03ac8c38cbe802732740098c82998f33f464f8c8500270cc40b58012990f020431d81df03aa1e148578c8c98e303a40758cc723812fbe6488c7721ee466247dc8fb06de426247dc36f0102019c31d80d908b211e423b85210f0a10cc81781a30066043c14d89bf11f6358464e8c83013600fc0b5908891f70dbc06c863b0866068c019829b137e043c817808108f21e1447d49bfa2ca45f468348fb97de35ec6898d6d1a4e02648e6473b8a42019c63c8c931a2600fc8cd4433810232c21b7c0810252019c31d836f086632cc7f38d47013e068c8958035021e32040b5873b01320b4c2cb8d4d1fda110c6a5845908e214846a78d51082a0784814473b937e10ce1b7863b08661cec8a58bdb21ba1aa239dc433010218ec39d88fb01463fb42218cb7006a068a47dc73b06de10cc5ed88fa97a3019c6528d191a0a077c198903d1a4124f631d809f0346043c081902f010204a4033809b08ce165c6788c79192605ac198814f0d721e1c35380d101d20384662907518b123ee0408cb70d5201d4050829705e6037239dc36f22c210cc04080670c761cec29984a911f6028c2218037006a0e9c80c8cc1195611ac1f587390eca1b9c14d808100ce356c65648fb886618ec39d853309520dbc8b08bdb11f524a6494836d127923ee1f190db0102019c6558cb90d520ebc15483eb19521ce410c92268e7717d41b785fd07c616248b084330102019c31d87850e76028c2218035074e0ecc80c8cb5198232f4208846b0ca20f9c47d87350f321a9429080d08e7710cc39d8bdb17a11cee1b780810f0a45842198bdb01da0f8c86d80810e7632e25edc6410c76321a354c081232510ce04081290c7610cc354914b18e22f6c689859719b235b2638c0db06de2f44817863b01b2068c0198c710bfa17d41f1857e9a2f324c89c8cc497a3020465d46a9810210cc55d878501b20dbc31d91610d5232ec81781a30066040c087829b17a233667f68d6497a314846754abb81b20204094863b23e211c465d8d6d0346165c019829b1a251aa62fa836f0bfa0f8c2c48433010217fc6be8cbb1aee40bc3288ca1098a12ac5eb45b58bea17f41f1858915763452219c0db01b20dbc040863b0bfa17d42198bd10f0a34f48a5904919b240bc0d18033021e31c42da8fed0afd16d68a5904901021e1407684590252019c23d83f51a2e026406886a10d521ea43b286890f1235542cb842d1ae619442e285b49aab03b40338ca51912360c01f816b083e01ea68bc63d0c7e175c68c8d151a2e19442e2841f16a934f6040843317a21e141b791611a792f4606c8081025248048fa847117a2165c6b04d3d81da116406c80670c76336481781a30066040c087829b19d610ac7f6910f19f632746418099066205ac8474ceb88b20204094806719d6026406886a50f321adc690859719fa327c5f98c849a43019c6528c8917e63412675c45901b2019c03b8a7d19e2324c04d833101a2424c8824cd981da116406c80810252019c31d8cb719823fb480f8cb90552454c14b809b1952314414e80d10082112487780b097df1054076845901b2019c39d8a7d193e321404c803f02d640a2219c5f506de10cc817878301b618ec06c81a3006617f41f1857f18e1) (ReplayFast.packedGroup 6 0x3544666863b0c7a15146a7853b17b90b461a59192851717d42fe8589051a03f4038834b1a9a351c2cb88ed01b9032e0078d09051a032c1b884bd051a0dc40be80d708f6149c10a82fd1a7217d42fe85890696353c6a38d530b2e171460b40cb9a12003c22c808121360b4406490c7019633f41459178819717d400785fd2136342414682d101921624863845901ae02041a58d4b0196351c1d780d10b2e1a94337879903261cd44e683e70816439a168c2d106963532168c63d0a8a45cc31d84ef1a6a0d2c6668d470a76165c5ee400f9a1201c4005800f01fe0b4489085c101ba007421f828d185910fe07f807102fa0dc41fb809085a3003c07f800b0bfa17d423b82d1185a0dc421f844285a311e469c82d11a7d110e0be82151faa131c87342d188ee116400780ff1a12426c2fe85f509de0b443d5875f051a05f41b884a90a3a14d410a843f85fa10ce2c285b886e305f40388c5685a313bc23b84590e7e0a341a58d4f1a960ebc21a8449088a317c6a480511f950a36005834b1875003e0388081001618f41468129197230b465d8ca701fa03c4007912101ba03243398545197a10bc29d888e851b3424040909b051a448406482d11a0235bc66a8d7700d6087422d80f120690b4606483e305a20d2c8d442d18c7a03242a28071001618ec1a58c3b1a9e333407e853b119e0372146cd090102003c1a580ca851735b40788cd08197353c0788ccc8103020416882cf19f1020666d8d0a801f11dc863847908b2426c068800f0102032c658845908ee431c06886a50f321b8c23c81eb1ab633e20f5c32f2396063a065c45908ee431c06886a50f321b8c06c80cb051632aa065c45908ee431c06886a50f321b8c23c86010bea0d048188cf919fa3404277818e81030bf4009d1470b71003e35387870ec61a8c3d586c508b2342c6888cad1a26345466284ef0a76147425490c48017003c065801306f60dfc1c0832f0676002c040906321a60a342388bda8103002c00981eb001d002e00783712156004c007808100160dc404f807320b20dec31e864106fe0e9410180dd08f20cec0658c9503c234a2040c371001e004c1bf833b065e0dec1c0914b20c62f6c040828d08f2351a1b8c00f00260dfc19d914b0196434c85086a920c647a21b7c7870d6502060658081025244442cb9112851b18ec04f81a3020641640d2902f01960a3489c81e119a90a3664681d71945067e23c91208197003c0658013033e07ae8e7800a833f003c065852100260dfc19d832f06f60e048a580a30c76418c21990590346067c5ed81a5020611cc68b82d31a8d032e290800f00260dfc19d837b2296190431e836f06e2416488a81a5087e002c1d29075088642ac0658081025231ec6838c5b03d6349c01f816b051a10548a14443992a0b1c649443f8c760dc404f81a3020641640d2800f06fe0cbc1bd8381010204a483182911a2d0dc60408129052232b21b7c00f00260dec03980670c8218ec31e8433013e41640d191150206067c1d2820301ba11641b780d10132026c53e436f801e0dfc19780670d4a1e6435b836f228a053a1b7c0810f71067e31d809f0346040c82c81a5001e44541bf833b065e0dec1c0914b00e6019c8318bdb033e345c06b8459013241740688c75007e414201dd02f20a5004e00780810c0217d41bf87690689003e040863b001e32cc04f81a3006a004c2208d4c802702040078fe7196618ec04f81a3021e32040b5836f18e244ac094809b002633e48a58d0b137e165c6a3803b22ce07848f48d508077116423191631a95004e04d8081001e3f9c659863b013e068c0878c8102d641640d2836f18e244ac86f868b0f561a5c00981d3199a353c83a8c5f089202ba009c36f001e347c0408fe7196618ec04f81a3021e32040b58c7121be1a243d486b50d420b2404d810300ce03440a8845908ca12a42998d50801f0dbc040863b0076028c007914b137e473c00991e50f09004e31d8fed014602040098371196d004e31d80a300260dc68ce81a28323172424640138102019c657909b198203ac23580d10d4a1e6439a8081198211ac8ec8cba801f18ec01d8081001e1e1423885330976321a007c36f23d618ec01d8fed014610ac040800f032232dc67d80eb205e068c0878012801f0dbc01d91eb06e218ec7f680a30c0217d42ff800f205e068c1a4803508861e0c2388ca119fe35f46bb84c5066219442558ab6801f47ac1b8808100ce33046578cab08d603ac21f921d076632d420891bb0cf2003c131443f810211c421f8cba86e318ec7f6808100ce11cc8de921d006a0ecc80c8cb5195e32dc6558cad00861044075807d0d121ea436f8d5a8077020409488fb0076452c354902f19ae23ec01d914b0d5218ec04f81a3021e0dbc638902f20920dc403385b51ac2327c6428d11007e05ac04c905101a211648128c551add16d647d803b22961aa431d809f0346043c1b78c71205e4124033809b0b6a034422c90db08ca119c62a8d808b6b0204094914b0e62019c35087a90d1216d42cb8ce918f116d635087a90d12019c6748c8880770dc447d836f010218ec8b0803b205e16d40ef878519ce32722dac36f11f60dc48b0803b0c76027c0d1810f18e240bc66388fb22c20dbc1b8803b205e18042fa83490b6a177423391ee8bbb2b0404d863b013e))))) (q (q (q (ReplayFast.packedGroup 6 0x18ec2fe85f505fa09ec0098581051a13bc5f4428d9a0234546358ced059e0a8c860426181fa4104840800e81a3003c2fa8601068a418c320863b0bfa072c06880c9033e16246a391930b2e331462c81a9137a10bc4d140d1801e418c1bd863d01a2329c65e8cad18a232ec2a2853b08920a3c17889fa81a3003c831837b01a203641308cc50b2e2fb2130c641039618ec13084ef0fde06a462c828f05e22022130c0d91a2a0a341308c6a81a3003c8318b01086e03f482a809b01ba11641688cc319aa3314629806b059e13bc2cb8d4708ee10b46698ccf01a211241d786ab086a0be638d874285a3003c2fa837b065e18ec2fe82d105fa004c2c08d4721aa2faa168d06316020dec2778d0118d601ac071907e84c316f40d482f720be1f6a0c7c7a90d85003e0078d38810340c41478fe8801f34bc168800f20b206dc83a809b031a18042fa902f068604a431e80810c820e74130818f086210bc21f914b137e326403481df05f209dc8708ce318fe317402580e503290be60408d1c85a334bc0078081086e026c0c686010bea40bc1a181290c7a19041ce818f086210fc8a58277137e0b444df8d1d1996077c03480ef0706423481642d1813640bc6468c9505f20e0c168443f801e063430085f5205e0d0c094863d010219041ce848286e3006433b86e685f340bc6468c95191e07540778383205a0a7414f8ac11925098604d9059036e069483a902f001630d46159101184e30a4165806903be011417c80ad0d2e1eac351826118890be6005829d05422b0461942d1a29601b44338c9d05f21cc2040c00b010209e461c428d851a34520d1c03507bd0206007902f013e18ec30085f5069216d40d1803305360204697809f0c76068c019829b01fe41d40c68129205e10fc1b8844305a10dc6817843f05fa451c1b88d38888718ec04f81a30206009c0c68129205e037422c847908ee1e142218d11193e35b46328d6f1ac2026429044438886063a21fc43f193116d62da8d2e8907120c0c742d19a72063c398842f05a20cc467885971a0916d6320863d073e003c81786010bea0d2469c818f205e06340948483885e326421f82d0888710bc168443f866233da168c2d114ed003e6588d2f069646cc0074437801630e2216c42d19a6039c629442d81e2038c63442f988ee458a007ccb11a5e34e400784ed086d0b461b38aa0852f11d42c4428d8b2e3602131c06b04c507ae03781ea85171a9c068426188b643d20f5c4cb098e0242065c29d0053014407a9094801f32c4130863d0c7e00a46a3800f07c647d424191a91a9e175c6a985c517d5003e007828900522db41548ce5008e33e403582611802353404b916101420a6c10b8d4b075e032c64d810b03b2006433687ab0d4603440738d4e8197002c61d800f01420b4414d4029812e098400780a1052e0a748a982a9051218042fa863d0c7e076c14683e323ea07ac01483490906175c0658d731aea35b421685c50ca2307a065c63d0c7e175c21f828b06e2032c1988beb19fe1714681428b9a0a0cc431d8d7d241646b42248a9a83d7002c1458c408053003c050829b00520a348fa803322a6190430085f50c7a0d040ae817902fa07341cf8c7303d60be2145c00b1896119c618806b05150a360ed809704c2003c31d86010bfa17d42c4828d0692110c67e8c9f06622ae42818a9c8887454c2fa85fd0b120dc467b83311942313c224836d170d0dc631d8ab9159210bc54e428d8bea098486d90c7001e028414d803300520a5c14e915305521804146837085f326141b3897e84c3003c050829b22a6002c30085f50bfe0be423c847704c232f465b8cb3197230b46558cbb18a20b4422483491916131419884ab1531098600782f908ee11e4050829b0512002c31d85f50bfe098461d8d4d1a9e2db46a88d4b05a211242778c9b098a12ac5b542f981420a6c01482f90b79098604b8261001e028414b829d0536454c15490c7033e47b41b882d1088633f464f8d611ada31946b782d50662042c290c4ab01ce43e2221c19f0bea18041a490c7012e454c050829b042e0a5c14e82a9087e042c22184ef05e2063a221cd771ace33b463583af008e112407380b1003246ac34c443f8c7646bc6508c4f08922dcc1b68a9a86e3002c1458c4085a300cc01486010bea0a361a0818102b90a2e0058c31188a30bc61382d5008e11240738195a2a202c2007c00f04c2464c0ed81d917be35346858d47193603242cb81950cdd09861458cb303be1e141308c8a8517076c0ec8bdf19360986064819e819713bc8d783311a01003e69780cb05a2032c8c986010bea003c1a48081001618ec6198d0b1a2233c46498d1900d6042c198828b07c60a3423a85330952055435c87870dca09ec66e821904c10a3631d8d15234e194455e428b8c7617f42fa858909da2ae2065c6010bea003c1a4800b019604a46598cb9185a32ac6458cbb00de03f4198828d08ee03741458672851b32ac64583310c7617d42ff819f196e131465e84ab09ce2aca065c00f0dae18042fa8349001618ec6198d0b1a2233c4649806f01fa0cc4065847701ba2124421828b885e20e2065cc930c7617d42ff819f1a1e131468a84ab09de2aca007cd09001e464c14680cb051610fc25e8370887f3424007919301960a2c06483e305a235348d48d470b2e) (ReplayFast.packedGroup 6 0xb3c37681d103ba3bc47e88ef51dde42f437486df0b66171477946ed80de0274167821d00d61bb40d28edf059e026403580dd08b21e141c0905a8f0b0b3c10e809900d6435c88387848d570e4c1bb832f0d551bb60378099013a445c06e829d08b21bb253ec76d04f63c1a53bc27b1d19274e1a58f5693a30bc488b49cd80e203724dfc2d321ad26f607c805b056642524c2c35f0b460b0a36dc21b052a1b6c11f493d827a0514088832492530ea41f240bd817a3d1a47fc10d02c91d8e03183d88df3057c01a84008d9f07cc05790cb0d9d02f605e8f3488fb1da41ee443f84c6005c1f3419fa1920fa205ecec51e36087416480bd05420a54379869d01ca0264035843f03a206a480e80b31ee611f43c540bd9d8a38d421f81d101de026478d82c900d6067c37c8dc5017a059c0b7816d1cd63a6c086815d02be456419784bd1eea1a4635787631ed517fe87e81f2817b02f47b986911eed02f62ff8059017923ee23a84008bff17fc7354779843a02642128f6b0ef23dca37cc0f5087e1be478d476d85461db2478c0af0a0e07ca468c309069923268968ff90699223e22980ae90cf01848bb42b9863a1c0c38f8384856f0ae415b864e8f631e4c344469181be0b1c20f85cb22de1a243d88690817b02f439848398e4a418237cc21d00a202f437c47b98262090c01c46f981de1be23d8c6fd221a1e4a3d5c4bb02c5120e095836f0ce910fe241843f0f563c6a3d6c7930d121ea23d5c0eb043a0b1c7b98e35054200f414a878b0dde1bcc346869d00fa121439a47a980f200f471a4793843a41c43c2d07b04d11d8e81d878489073b7c21f8f1b0906059c07b80eb0016087469b87931e0e016c3c087a90ec608523d4c05b01ee02641c080bd0cd51e86112825c8f331a3403e47638a861d8c3274483858e02ec73584830d1241c485e4793853e1cc23bdc3ad0ac11de622e8752887f10fc3bc877a8f230ea41f3477b81ca38d23bcc43f1b8a014406f80bd0e623c6a21fcf1b0ef610fc3bc42bf88ee037215dc2bf0c9a0aea3bdc77b1dbd1e2e16390a505291dee3bd8dc48f131d1c245478180b603dc15b81c501711dee3c0877a8f0f03dc84a478588d240723c1c033022e0c9c12e46ab8d5e412c355478180a203dc05e477b9e361de610e86f9858e0a5447886f905d23ddc2e58f728eef1a348b747758d1a01e23b7c3b107b90e8e03c86890d1e063c35b83a303311db6023821b015a44cc14a4769876e0ed4304476783ba1c923b2c05b0ec70ae484a475f8e161c0236dc6db0ddd02ee02c80ba868f057c3148340867f0cfc2fd83468eb7099c86483e6885b10b47ab408180d602023aac1dd209d19ae163866a832b02540ca475380d640d23a8c61722451d1607190f08cf301b433c474381da482235dc45f0d751cfe23290be8e7b074c8cb473b88ba472239ac09523a91cc616790c080fb019c03e407980ce01e203fc06700fd01ee033807a81630254058429581320a520ccc09703310f9e03683e6815b025405643e580da0f921f5c06d07d50fa603683e884cb01ac132426980d609a2133c06b04cd0556034815482a301a40a8415380d2054a0a7c069029d10d604d8434815f025405740b3812a02ca21cc09b08711b063d086c08e1b1e8438646bf8f421afa397c7a10ed91cae3d687448ce31e6433847278f321dd236dc7990db51ac63cc86b08e4b1ea48bf46698f5219a238dc7a90e791c6639387248e131c9c38c46f78e4e1c22378c7910f011b9e3c8876e8bd31ec42f446e38f621dea24dc71b09351b7e38d878a8db31c6c3bc46d78e361d9a369c71b0ea11b1e38d872e8d8b1d943c446c38eca1dda33dc7870cf51ae63c387628d6f1e1c369466d8f5619b235ac7ab0e551ace3d586d88bd31e4c2f4450d8eb6143224dc755093519ee3a9849a803319ec00c46758cea0062338c671003119b633680188cd319a400c46af80d62342355c10b00d241da060c09d018115b6306856c8653183c194432b8c1e0caa21ec0a308791106051844084e701cc139429b81420a6a14cc0a1053113e631d84f889f718ec27d44fd8c7613f227bc63b09ed100e03a840282c701c40b1416580e20592048c06f012102e604e80b8817f027405f416180e205820afc07102bd15ae306856a8ae718342b9456f8c1a15ba2b8c60d0ae10c9e3078326865b183c19643258c1e0c9231cc60b0c71067604f819c8343027c0d044ff8c7613fa202c0750809101e03a8406880301d4200403b885600ea354c3b91fad1a9e02b8fca8d4b01cc7d746a380163102350c00b18691a5e0058c328cef002c6134673801630ea337c00b189102ee0e080ba8cd719ac14a45ff81de041c0b781a7007e437c34587ab0d5e04aa2eec07102ee41322dac10d02bb01c40ae452180b241e2241c0eb21bd110e1ab82bc887f0a8471a4431886206a40d38df4886338640d68e5a885b0d2c762440980a203d483c40bb813a03dc05d43a38a0207ca05ec09d01790e6e2a0821085a301d4204428d8a5e14c424e84fc84c31bc4363419f9d8a3d5c1a58f3481a30e8c323839a81933c6c1988e9a8077003c30085f50076003c1bf800f06f603241789042819310dc00785f50c020d141bd90630c8217f413081cb01a204a414680c9033e16246a382fd0c762fa40c989d323ae2742146c12906f6)) (q (ReplayFast.packedGroup 6 0x14c427f4d1784160e92689cd131a2e34763f5850b111134661b68c769a2f33e44554d158b42193a689c5091a251fbe28087ee9a2720fc051809f0fd6335428087cd114a3ecc67184fb09fa1e6c451850f09261d5c7f94cd5813a027c66d488d8a1614144464cd399de334c1a58cd49a23093c15d4cfb86ae027405082f719f5343e1838125063d342e04e809f039933e61ac809d013e33e2684c36d1f79335604e809f19aa334a683c2a3053e38b2682c79d0e0644b2681ce2105423bfa680c5490ac533be0508cef1a0206a40d68e549a0333bc04e80a11bde069c7084cff81460dfc0074cf1813a028404f8193015633c4705829f1c1133e610381ca99e71fac3e68125104127f630e89fc99e30274050809f1c0a3ae41508eba99ab33541988e451cea06c46fb4cd5813a027c7578e4b0362381a421c02d02ca05744218cf319e233542828cf899fb1a042e64cfb8b460b0238bc6f10e2d33e626887fa99e700b4671816499e3134446d4cef813a028404f8e091d6206c47264cdd99ba21441b3883499bb0d941b6886e9603118c5804cd3813a027c668ccd119a5210e016815d108605fc0bd8cd519de1faa421c02d02ca338c0a3884306163374675c61719d533466688e59035a3852669ccd31d691a16342833499df064c676c09d013e3acc70681b11c9d33ae19a8ce98c661a1634287a699cf09ec1d24c418c1e3102672c5ab1d99338e051809f19bf127427e4cdd86da237266ac02d19aa057266dc35903fe072a66cc09d013e08040e54cd7813a027c0e54cd5813a027c0bd817f038d334e72881b11c1d33460d381a91be5333e115822d0c1110e623183af07d6427421c4ccd8a8214c2233c467075e0faa665c1370659331e07c82ab2129331623b840699870e4c1bb4cc180aa024265fc58f0b162d1a3d7c7af0f3532f62a48fc099773efc31845658a92159265bc50316c532d62e786810f4532ce5f98fb295672acc1f24cb188ba105455e83e8995f00f4655c449015d32a62778434994f017c0a04ca58afa09ca651d18909191dd63ba86989943046c80b4c9f8cda1a2a64ec0692431326e0318038993303ec0c48090992b1554313860899270b1c10d829f0529324623583e6991f12f4646c11502c9322e25b8c8988ea101a632c46f18c9321e187835d064d321626383d899070ad4640c0f9212931ee2a084f898f31c143904c77851e16ac79f4c7586da4052639c135064d31c6125832498df188c8024c6b893a13e20a2c10f033904fe0a2801f027d31a62d5865498cb0ee42014c5f8ac21cbc3bf4c5d8cb6193a1f0c5a10bc10f5e1eb802307c1316e02e8c5987660f6262bc6f70639315612b832a98a70564628c6290989313e3148342989b0d54129832c989719843274c49860e0dac19a4c458c0615b42b58063076a0f62620c3550c9d30ee187832898730d541934c358b561672619c207073d30c632686470bad30be33182fd074930b63ce86329857198c32745e58bca0c7a614c5530aa200e22f2c5e50c65309e04d80990b39307e5f78544980318cc5f9d131070d2fbe10280dc97db0c241a94beb84420a625f4c09b0132167a5efc2f107392f6e3cf86328b3f15242cf4bd58136119c3924bd1813a03dc06e4b87876210842004b6d80ba41e25b5cb6d03b22daa5b6cb6d1cfa07847654b6d83be076c0f18e7e96d707740ed8ea8960b432c3994b01875e105c564c3e7157b2f4c03e415580d212ac39f8fdd02a92aee021841115730f9c559cbd300f514a62948aa1893a13da54ec11503392a6e06b85bc9533046c0ce4a778c12089401c855104b9274e24e852309ed235625d81648f0b043c0db819c89870ec426188fa8ef3039c024845301611a460ce9057023a13da05ec0bd1e6910c602e9094817b02f476240c78726085205ec0bd0f0a235476f40bd93a602f478d82cf00d602640638167086229dc3bc810d02ba057c7ba8edf065e12f40eb869094ef059c8ae87799dbe05b474d476d8aea15e430444319cd605bc76f40bd93a6371476280bd018e3c6c07e843102ce014c04882cf0ef110c6762827b01fa0b3c53b84310ed929de167816700a202443bccedf03a21de23b6ce350eda3c1a4e9cec511ab02f483189d287770ef41dd86088f6304f43d6c35d0649031e0638f34819303247ab479380ba0e8e3b483d8818f0e8c06380ed1ee50e5e1cc83970c9d031e76283a31e3602f44e980c720c638d40718ede818f371406f80c7043a410414e82950dde441c357832f05e20dda3c2c0f11ee509962fb8638833f067c13246ab861e0c92216c42501210e8e79a8f1b017a1aac2168ec5074607443c287931c3200f403c868920e2235435747a988ea0b423c9c7ad0f0b0e8c3c281d1059e45ac344879307263b7a1d1c3a30f621ea2478c45f0e491ea63d4868f0d6e1a2c8658e351dbe00f40d488f08f630e8c3d6c2cf07261eb21d1c7b1059e29dc344821d21fe0a5414e8edf15320e8c7354a9981f229f602c90948f630b3c1c987b114ef45ac3c2c9bd1e0d1bb601e841b08a601ec36fd141015d0e8e083803f034e0e8a355cf1b017a10b476286ab01fa3712355cdc50dbe1aac1678a7d03523b7a355c2cf07261aac7ea81a514f91aae1c982cf0dda1db43558a768ddb06940d6820f030639aa36fd0631c6a01bc04e80dd08b2) (q (ReplayFast.packedGroup 6 0x153c82e505f8efa1e342e6503d85e240f282ec61f0afd416e2d58b46a0b316ac5df432186421e72250c4a10c1141561b18ea898bb182c62e50538cc21512828cbed1ff244b23d7c7af0c65413e2d5858b1f713fa67f48b4ca09b16ac7de4e799cf23eca3dbcc350b561bc43db8654a097399473986511cdd41261b390f29037393440d5041849e15ca81ec24f058921ce7268872a06b043c0a14d738b5634226b2c0ed1ac91bbe04a86ee98eb186c63a47b984a21ee23c1c10d0f0519ae04c866a8d9f038c3674d0781da35ca681cd071a0532c60768cb082ab07840aa4fd7813a3f5a063c0ff018d3b360238ecc9d1701ac7454e7f882e39fa447c0e7111d409633085e08ddb039c37646bb81e21aea39fc06d0e7d3efe22d8fbe9cb7011472d4d6b822a35aa639c35d18e532e61b58ffe8e6b038439a4cad812e18ec04d8cb91fda0264656914b237a17f42fa902491170d6c4455031826a321a817c05b04b940a604b809917d940962c488b2a04711d425b8b86a03f0b6c1d0501d8c0a161233cc0070cf1405630a8619184140464a1850512293ff6314862708093fce2c6859118112d2e5a58fe98b562d127f3c54f0afd3f962c6858b169113ce08e84f29faf01bc07a8fd084d3086416a82689f9718243b48fc58aae00e27dcc6131f72194a7dfc3ab088a10d2113c22705313ebe02784190abe0f327c9c47109ea14ba74fc35f0cc23a7a10fc21f04e53d867318d8904f639722f8c2cb01e6172c2f84d39842234e410746878d0e194a367c0450d9d3d1e37082629e7f06cc0f94f3589ea0682783c1e10956054277fc4e903313bce0f0814e9de30b8c1c64ec79d8e106c20e8fa49ddf10746ab4eed83a603a47764e5b8362396a745c099043a19b272dc0e3015d1b3e0d886ce9c9b393472d807500de3a2c6e14eed82da17fc03c4ecd854a02c2763cf93083e3e5275dc5a11a553ae63d186349c9b396c03a8e4c8cfb19f42474eb3837241e2758c28f1f613abe10e87529d5b0b3c85e4ea98f5e430a74fc5a30c9d3a568768ff69d2300ec3514e8d89521382745cdc91cff103c6e04e798f3a1c0c7fb4e5b881600ac00d83d89cb313d46ad400d8e6e433c7ed90d7001a05423a2c54f0ad9161e04b874486431c0c19045838b0e17dc2c14e5583a63aba728c03d21113936726841d08223dba726cf61082e3da2724c4111ec9391630986529c5b427421a4e0786ce40426f9c3af086935fe0a1818a95931c0c18e48c781aa059c10a8d7a90c738546e140179be6231c4318017099a21cc06a8167042a38b403a806f1b86104c6e44017802e218c44f814d1be603540b38215004e006c703883a802f37cc06a886302ce08546bf80db00e23912003c017000e2b22722c5311d15381e70381411af538b603a8071083e1054756816d1dd9389e2d0856a9af701c40378d7a8297052c0a490649c2b105420d8f609c1f1a2483383e49c1b2c140574e0b8c463482704c5a50c9d381e3118d7c85730c1c15c4abb87522aea702d17505d137de2de85869af723e46bd8d8900e201bc6fac1691b1d35ee03888f900de36a247cc8f902da05bc72448f99cae05ac74148c7918e218c0b384dd0c42059c06a8d21042a35ea463c863099a37bc6fa80db0a6201c44228d23118d218e3e48def107637d46f780db09a214c46f9837d1eb6218c1b588f89beb036c03a80730c3e18e42c3865b0b7937ce690861f116137be0398071067e188c690837a9b070e146c0c7190f7534fe69f87c89aff1f2445381ef10b135f60398071061e0d126bdc07100de3a746e3816d1dc135de03a80731aeb153c2c24d738d1e1cdc20a83e5001201ea33cc67904c535be0ec81db1ff935b63018607045d35ae25e818102bd359e10c82d704c5359624587998f321d2a6b0c05101ea02426afcfd90805356e1d9921a8ddf011c169821b054619c4377829489e713cc80b4d55893e0f04304417782ee057a6a9c4f51fd9177e03083de8bb7176c32285de9aa311cc1e0843c9a9f2e842818b649a9b063421584fa9a9706341a74d4994ba26c409289449a7f1f9c092881c9a7b18a43044d398cca3f9269ac5490ac1319624e84f718ca1312697c3c90b1e158253ec64d039629f40e44d2b8a9e15aa693c56d0ad6018c62c4c5f8a92317c2cc4d1387a60f5401c41a3803e068a669c05d0181315e6d58f1708223c62455c61f1a411dc62a4856318ae1dc2449c83f0f8d222e04e80a10b4a095c161483f813a0284178880584960aea3fbc24b06591f6679b8e3b05423d223e3c83f0fb222ac40284c919f2210c3e387ed0fee0a3c05084d70f82053474847c78992210c6698193013e027470680ab0142135c449888b0f8e0a3c0a68e7899a719946938cf9005a007426b813d114a210c051809f09f60dfc2a08cd291571f6467c8d13102a1fec44c80ab11560a3c48148ab813a028471347d99a2622fc45587d919c6140445247d98fb2228a694c4850b991f663ec850f119e347e051809f09f51f6668f883f06b212a432f884301b20dfc298839f03fe1f62693c02f04e6239630f86388fb3028404f8ec71eb60db41a587d9029a3a52467c8e5119e145446e48e58a22145c4724d23829a3a7a68fc4a901b2347c295809f0fd622ac45281930a223b1a68fc4a91a3e348632f86389a3f0364051809f0bf2) (ReplayFast.packedGroup 6 0x18a425052318ada1814192522f8ada18142a88553065648b60988038a4570c441898038a44b0c5491251fd80e647f2914c4bf096a1822913c0d70b81255e1ec83b112ad489618b8038a44317042ed4fbb8c263eea90fc53108f2176a343c6130d0d2a161b68a84a4330dec1a0521786f6003a90ad12d14cd314e0ac833e92b704d4196495789c6314c26d495386ce0d324a8c95112ae145c4a9495592b614444aa52139eae13bc761521186da29e232cc367069a44ec32c520d8c46481a905c11102261822904c0d70429481e18b834083fb07f406e5205839a46f46535203a02e071a7fcd12d06ce3fe2900c36d1eb547fe68290c2a3fb01c48fdc37b067d47e625284f8a3ef16ac1b58fbca3eb1dac69a51d5805a4752697c5491a5d2f66309861517b147ce3098617159d47c664681c8a3df172433e51ed8b4e424a539c3b108092936539858d149947ae2a48598a3d30a14660827ea3cb456c31751e18cca169c620501fa09a2f841b1901ea04307948104ac9846e2b228efc23720eb41d42f38eb8a3bb189c2c051dba39a0c928ecc36b0709475e24f8d550785475600e81411a1532de65b8b9e9b03360432a51d398c61d228e8c0d70a6544268848ba2a18f143c8635139a3ce44e28e7c66306020e928c1c507152d44be31286091f8b15547e247598aae460a256c75909593f2e3128fca8f5f184c3d74eb99d72158a878c2cb01e640b25edc66321e11ed68978bdb0f69473612182510071472e313826f0aaa0fc42c251c987ea16128e3c2311fd547162838b68a02718a480951c3893e32528e0d13709153ae63738eb8985b185c61651bf85fe176a35cc28b0d7214728dec1cd030a072a8ddc18d039127fe28089fea37332e47fd90d492a3144c28a895098f315242cd431f98f20c7a15fc075057d46de2838b5ea36b2aa44a2814d171946ce1dd82d0a35f169c32751ad895632c28d5c0d70a613eee7dd8632a353094c2b751a7893e18225f0c5ab17c1096e09c825b0655469631c862109b9468e2138282a33f16ac5e1519d8f0e466e02e81cca33316ac843519785c6173a8cac3d50add464e2fc84fca323141c5284baf975e141c5b3518f88e210f28c6c49d17b9461e2838b62a30b16ac1718be0a2ff153c8bf51738c4a45ca8c1c26d0b0946062a7856ea2ff0fdc852517d8c4e45ca8bdc5a10e8945e62d08572a2e70fdc2c2478783921e1c0e6516d8b5617328b5c021006e0f628b4cb170a0e2c8a8b2c2550ae5458e385825f22c30c1c30b8332a2bf11c4298515d8a022e828adc6130c2e2b2a8abc15f067d454e2a982450ae14546238912aa29b16f42bf514980de01d421451478b563ee28a2d095039d450e069821519ad450606b852aa27f08540e551399fda2dba89ac1c9039a03dc10a513384aa15ba823c12b208e07ca895c3b3087944a6309900c9c8b16ac722512788e23dd688c843c9ecf191431c4e399eea3d9c2268e38a247080c1d04fc18c4e09bc2a785809b07168462e4cfd9b061952606c7a3090a164467e4be1996a430a5eec5850b02284e23b840093f7284c28189fa96ef08dc2c58ac98c262b225a6c3b308812d065a6858b0b222d025a6cc0d0b1e2d32564d0c31f821e742f38ac896df057426249c39386141c2808b6e93872f742818b76934b270c28485071349270e5bb850b13852de65f085030a022de25f0cbe10a0e2dc2890c2790b052dee5bd8b738a02141c5b94be3860e40325bdcb7b0a062f8a88fc06107b52dd62a982450ad9271e3128608938b09b42ab822e938327044d3850713892706285850916f1268623985da931f27042838509134126264c48ae70a16263a4c4c5070a1226224e0cb750a1627024d4c9a916f6142c4e349a98a0e14244d4511d97f629562838b8092eb25d44bcca550a1625e24bac5070a1225d288cc5a120fd434e2d090d2a22b2a942808aa6a227140c4cf4b99952e140c55249af9732140428289ae97332e6428489ac8cff19fc3184aeb95d6140c5715111973a140c5b0510f974a140c5b44b9b9736140c5af42b986d60ae2886ccbb1a6944262818b6696bb4424281850116b9442e5b08507175144265ad85071731441652c850314a1440e03183dc985b0c1c3ca8c2ca20327a4508814d123d43fe2f585ef0afd43e628589f6a1ef29442858976a1eb1b0c39c50f385fa176a878c2fd073943be2a78627216143ae11b85ed8bda3eca874c30721d5439e17f80dca1c7188c31c50e18a162d7a060c05b0181437e16d85daa1b708dc86ac3070639434e32d85d6a1a31d14866c58304ea176a863c1e520a5431623980dca18342fc4cf8507135d42fe284850b16b942f602d9078a17726e42858b66a1732b8c285898aa16f0bd415e50b585b60af2858c26f0b0942be17a909ea1570f042ac50a58c4a15fa850c3b908de10f284fc24f057917b618385ec86430c843194a4b8b16163c525499d8b16163c4ce4b4f8b1616345a7509d8e2a2f6e3098bda8e5f1dfc3978d3499670d94659487f9c9a21fa84dc36b1965425e019829aa127182c32e864ea11f127c01c508d85b60e32844d1490c65421e30d836b0ca9420e13785829ff33fe4468508186ce430c7fa88d0a0131bac80490c2a0ff0f041d9856a845b08b4110856ca0f716443175077822a068283ac5ed0c6941ce23985bca0c3)))) (q (q (ReplayFast.packedGroup 6 0x44a26a5c30b1a9549d61b187aea4df18b426f52598a121f9a922c307146548c6184834ea1fb03a40f890fd00f53e762088f9c8faf1f5c28a87ce909f210428a884ea443229c2838884a43f01cc03892058c0a17dc1a25203861217a264fcc9f00f947f618583650665471663c823105120af28bbc5a30cc60bdc2ec51538c4e35f21b8cccf053509a610c837104d140f61ab903c9a0f1174683513382d244ca4adc35d12b543261aa8c2e84b70d7412d50398cca40e2820c5a520813b360728ecc848f16941234177821a05da0a5c069029535be0e88d6e81030a440404755812e1d52006c0690019119e23390c904cd44ce0e992529567106c021807a8e7b05b468384151fb61cf400a80051565449e9158c72a233014c0484c7186b631c26bbc56b16ea344a693c06107b12fce1898326953f2fcc3184a77861228ce092900c9307260c2858a9e863f0c7c92649a1862e0c543138d770a9e472c6899133244904b62d0812d06ba094c9184957813e028c27e47938c8e1782315c15b0689128691284a08aa3027c051828d1a3d055e0ab8344825b1684306812d06be093c17a85730ada0b142fe86050bee1e4a0dfc359040e30ba0acc6050bee0d0a096c5a10c5640942d0815922ca3aec31581bf0ae649ec2f08647025a488465341bfa38a4252096c5a102b218ac2f086470c1a31148a991650ae615ac2a881bf0bfa49ec2fb860523fa255c0968039013e02749024957a3fa191c6858a7702ae248e1bd8342837f08c481281be8c5716840ac856b0bee18142b982fd04ea48642d081590ad617f43068c4522a6459475d85730462154416d82fd037e312c31582ff212a09ec49181c309c230c482985270b81248e49181bb12ad2596837868a92af07942708f0b12c9248e0e3925b124518ae2d081590ae609d417e856b0bee181490c85a102b2459417f90950ae609ec2b585510462454c75d8c45037e1984315812d1fb2206e2e085d68c5708040e3818b099632320dfc81b16ba491c92292711fb214c20acc5a102b219840df85e08af7060419f44bf8af618221c6c359040e073a0dfc15905fa0bfc218862b097e3fbc2d08c45037e49cc8fe838d12ae06ec27e912709f1255e0e3809f12ad0e3617e8fef037e49cc17f843105b6480c0f2910f2212400c3d38719071a2baa4b2d10f2212400c3ce87a70e061c641c6912d147906fe0ac82fd05fe10c431584bf1f963fbc2d091fd12ca0f640188551223215b41189177024206fc88791090c2644241908a5e92cb080400e8061134118ae33085a10c1a193c2fe8d27242d12fe17f82fd02b23fbc2d08c450c1a49dc11882550ad2091413d827507b2349c18c8e91006200ac1d88609189610c416d84bf0b0616dc06e44bf9fde18ac26589d3097e49cc49181e5186216a4887910920063eec3d38719071a4842491c1c70d4206344918a3312ca247c92c89249467400c3ce87a714661c6489e5177840226860e3901712af0374292905282b316844d08fcb02b2311493e825512ae2c5658a85da82b326847e582ff086205627e5c5a10e8a153c137883704aa45da0acc2fd02b209d427184db06f6314a0acc2ff05fa3fbc2d08c450c1a15b42fe86050bee0e8c00e801b00c23f2c26d8159189f0dec6274fcb9f9617542e08d5124de13dc93a4fcb81ba482493285d693433fbc2d08c450c1a49e493d837924fa08c412a8569048a206c1ec8d27063200c4007927f1f96487c4d08b5ca4ff168493c927d0ad2349c622860d24f60de40078fef048a0c64304862b16ba12e44d0527d8c1a16842b685fd0c0a17dc1d18057050d49ee33185e0a4f33fbc2d08c450c1a0bfc93b823104aa15a4122827b10360f646938319086e00c43b492791f96136a93cc81b0c562d74294c52901b949de2d0860d0e8a15b42fe86050bee154c1d1827300ae0a0a43fc4f716b920de31385849037206c43f8e4d0bda20da123c553048e15b2116c22d0535329e0e781cb021e329a910d209244149d69049202a4e701840a0527199c6491c01c526f8bae2c5623c85c095a32b4458a526d8aa6498a8d3c49f0785405631491a697af40545eb526786ba073c0e5813124cd40fe1878c94837f01840df83d9076a13f2153c28f054d3c2e2918c6a9beb3c2c71d82a31e6d1a8647c8da91bea362233bc6a1207e19da935c29f070949a614f88d0a4cf027c01c52658c8e073a931c5a10ad9495e0998064a38b489c2ed4d039a063cb471482a51df52ec68e28bb09eeb028c92b49a18b42311427b89a11ee949861b3834e94671c4c3819125225a28ca92fc50715c546362fc918ca3f3066c8fc4d3d893a34f292ec28f069940fe821903f05421a5a447c049111d496e08a815c9247258c491891d24b30a3c8285257876600e292ac4410aa20ecc2b85253820a054290ed21d001d486e1df921aa4a3057c1a2524f8c0613f28afd15f09f930966128a309893186c6244ad186ca2b42926c367070d492e818830f068d49261878d3c868f0d1c19f5247894a066c922918f09f9491627b84f9087a066c7ec475fa1aa1d7c62446858c261a1480152438c4e48943044a8586ce2a12920c03f00f51b8e371859aa47f0ec4915523d851e2c4a91dc365051e2b3246ac8d5031548e61b38af6a46f0d1491ac1190c1130961478c24a467104c20f8dc28943) (ReplayFast.packedGroup 6 0xb0235fc09d01421afc17a82ba8d7f028440a92cf051e3bea21cc38106f505c6481801d005e21b417e8cfb02e2097472588f682e321b467d8815051e0544475830f06aa4324355900703ca09dc09081830faa23dc3138583068a16a40a38c7902e21afc3bf41519b0a054406c80a3014223dc47e8e0b06f621941b38dcf18de16fc21c88ec9b0b0544476837f02ab210c06c80a10b82055421c884706da23f221ccdb50b2e37520aac02f04e6028c6e78d951b5e0cc4423415182a20554313837e82ab055421c873f81b237da0aac73f1b1605540a381511b86361430184c506fe31bc051809f11b623342558de309da36926c2c585087310e40a8473f82a2028c04f84fd0bf2180c2c2843984de0dfa0aacdc301460274018801d08721cfc6c28d951b1613940aa8d8d875e118c207844d1c5a0f9a6c5cdc301b200c400e852f0a66052c26383dd1cfe220239fc15109761cfa408c1a903e51cfe06c80a3005a027c0b285330676493c41b443982a2028c050809f0872366c6dc8d8d1b7613bc408443988721cfc0518dc48e7f05444088dc301b200b439f842f1b160594313833b0b0616f480289029b17362c408c37f01b2028c04f86270676160c41b85bd0c0613fc80288da8e7f370c1d7846302a200b439f8811086a1d04867910707d60f9c254840f02ca0cbc19d86af1b5920461d78463005a027c6c5816510221ba48aa83e7081e367c2778dda9b170ebc231809f09520fac39c903b10220dfa39fcdc3075e118c0a8802d013e1cfc6c5840b07ce1ce481d881102ba133c0b24d8b806200741ed4811865e0cec3578d9909de36c239fc3af08c600c400e84350e82433c1f3840b07b910e66e180a30062007404f8d8b1b2e36542778469075e10e421a8741219e0f9c205840f07ba364a21cc0a31b2a02746c28031003a11340aac3df1b250546993932b1021052e06c852f099214ca053c1d902160ebc23184ab09de055439f84390e661cdc8378c631fb6066421a815105220a4c05380a90295204630f80d900624874051809d0142027c31c8d210c8a191c32e865b0b7a0a3482e858309f6210c30184c5265a09d41608db31b6a37546de85c7102136ce6d9932f10de48ec40b532f813e217c467834b1b49217e1b3885e9b6702846d9532d81a60274050828705860c0a995c61f26414c9e48693272653189c9905327909a4c94991886ca64b0dac6df5323813a02843e3835705e22f7c32282c097bf0d5c5ef532184de161430283408ea7086416a87529d170b3c10e80471d152046408828f12014c7e1a58dcca63b00c400e83dea51b17dc2fd928ca63700dc01a8318a633092c4ad4c5d8b46317298bc19d09f94c561ad824b057936061b38d8124994c2e623930b1af14c4e07d8cc0a62333ec3e3530f8416136a858c5ef0bd60fdc858530d8c8619242f0530b882a35a2984c10503c20542876c1a51c19349627a852a81d703b40758d2482a704140a94bd38c2e43b486a45e78bce0c72394cbd324f919a61d6866900321ca424d850307954c1e285893e9aaf0f5c6ab5305a0ce1ca2981c45d1f8e49f2706c0e724fa1124706530183be494a559c0ed15654bfe2248d64a5fb082c617488d911a1fb254fc617153d1dbe02b876ea5f72c942c58b2a92bb141c5b04955a36e2e9a4a8c95112aa257297cc62706914bde184828f06a541fe83f843ca5eb3c8475083311eb942d61b28fb1070a0a2485a52f385b61bc2978c4b70d514bbe9058038a5db169412b8744a5d718b427152e9849e4b9e2d2856ca5cb03ec10844a1894200e2971c4791a194b862d085d6a5bf127490d52dd8a7607da96dc64d0395195e31d864e895b18642568656a08f04140e99046a5b348741d9800ea5af0db4185834ca5ab11e42de52d396220db4540467988d619e2729c0e100f91c467d883650e21392e137827e9bdb37b472581a91ca54b461b68cd0a59f23ac40a8237105d4b361aa83a4a59741bc0cc496f8a0625ba964c10b02a14b1e0858198a58b0d640e54ccf999e0a6272cc4711cb145d68ba82e69cfb075473e52c3875e118c1f352c1807a01ea1a7c30b069d4afe19d80d097e300dc01a83190ed1053e0e98bf1029d40b604c82c7053e40b2176c2c705d94af602b842701214aee363869ea57304540af52b780a6050295ac0fb04294ace23783b905a14ac68c784fd09f245442b752af80d201ac19b4f478b9a3efc8f54e8b9d163d1a956c35705e20e7432282bca557358413e44438b46110a954c10d02c14a9e1b38fba9c0b03ac702807ca54b08c4896527b8b4249ea951c1ff06b230ba950c2310bd94a7e22d848ca53b018c12e529b8b6e160294cc25325320c94326864704ca15b294cc5fb0c0a18e4322856ca52f0dac7dd529586aa4a4e1bf8bdaa5230d541bd528f84a6153c946c3250c9a15b2945c55507fa16128c7c60309f213f41e0918ea07f183c81f5289888e1742943c5ab221a47ac22285cc9c833d3c720829905423d02878c45f03c643c2942c3550d554a0e1aa928184a61aaa93dc2fd24f54716079845f20591bc62a486e70de247142b1505fa0be166293fc0631ee9453e1d7846300da026c0ec91b1229e0be48658435032602ca0c8c0f30321468603391a092cb06644b2807aa4fb118c1d783e487230e541c8864ea4f3185480752778612)) (q (ReplayFast.packedGroup 6 0xd94481828f063b38a401e80e10146028479d8b011e710a4e2fd86050afd08f6049807701520a9c426831b01460274050831d053a20fc125888b10da0ddc15d88eb06ca0bd448489031132163418f823d0526113a18fc8eb013a388498e855f1c7908f6070803d1ca61a2c359823d1e1a2c04787431d909a1f1c40a886d0b52240c486828f25ae44ec84342a7861e09bc6388583106e0a1414188150b52151c16d823112060a9c14786e30de90b06137828485170a3c38842138c9a1e4a054c093015222fa0a8cedb02da3a5a0a5c16b1cc902a60a580a90292027c1be815110de20d41b68ec282a3052c0a48843015201dc069802d003a084c30f863902a2191c32e9143042a04ec67686a10f81084e0a58077005e09cc142828305b608c4414821311f9052e054814900160364051809f0c46438c637837b264219742de828d09f621940a588fd11da0d9c672414b813e236448588e30a260d9c76540a9815200c400e84d90295084e15c884682a3034c04e802d003a027c31c84d70c8e46f41098d7e81530274016801d013e02a40a88141038d05460a4815082e30c2418f415180620074069821509a6052e1ec8877082e3b1a054c14901a6083c05441499c160dfc99140a999e60074016813b01521f340a4885d03d2395a054c01d005a04ec3e080a9029300b4705815d11f102a6050837b1cc20d2c73240a78c3e401439f4093814e024c06c80a3013e02a4871878f01cb197421c40c99016140440440a991ee029e04990ef0291024e0a480d90126029c054827b04f245ec06440a98a9e02a497487c6819316f42c140a986ee05c4426886d264a2432053c0a90fc2052404980a7029502a60a485a50126029c04e903d05ea0ddc1608864814f027405080a70b4a4ba412785f70586191c31c88f6814f09ec06987c7060616842b685f7200a23da049c093029205443f040938292028c04e80930142027c2b280a7063a1efc426890310da210c06483651b3a36d46c38dcf1b7a3644148828f0526039423183af03b2042c8a7828b20ca10bc84280a903310c760a48565063a05c4432431d8292029c06c81710b820b0432d85a10bb10b0606c85c111e623f442388ed0b560dac6ea417181b241842de81558cb623920a5c15511d90326050809f1b6e4c7c6d040a782e21afc16088430146028404f831d06ce052c38292990e0e09dc0538639019220ac3f7828f104613b476040a78462029c8244707813a028468140a78c360d9c051809d012608c48dc875f1ff23d5471880a71ead1c160508849051e3cc20a5c6bf05820c741b3815102961fbc31c414b8146027c0a5880924263d6a18ec851063a054440b431d86ca241404e80a1051e3ec47148f2d0e2a0a943828efb21aa094c41942c199fe0364051809d0142027c32286470cba196c160828d0b7a13ec830870710a2242c40b831d12091c1e479880d0dcf0d9c05082e318ee3d2c470851311ad1afe2b2883502a21afa227c44f1e751afe400886901b2028435f865b10de21ac2de8d188d7f18e430f88648acb027405087c70b4a0d5c160417192062134050802f264621b40a8881502e209cc13b917b12120c761718365051e3cb20b8c151102a4c8c4368903109a028447b854f0b06161442185a90c4a0c2c1b2828f121a233479c8e93095619620a8c09d014234420a4c15102e21afc47b87f1005a057435f87d5109a028c04e837f063a0b6c13d827901924c8c43683650e223d5474b8e311e2a3c0c1d781491d150c7635f88eb0fe20dfc3ed8909005a057442680a3013a028404f87f5053a0aec118827704960c2c0649323105e21b418e83650e0e3d547618e311e623c5437384ed1b1a159439847f5909a20543e3886d06ca0b8c7a247f385e21f1a3f8c6bf11d623dc04788810b1a24241bf87da8fc31f1c1bb47db8142213404e931110da24341b587db04f209dc15d8d0310291f6e30d836b120615242c185a9210e0c2c3d987130efa1e541a791eb09da124c4ab88da8dd317ec80e46bf8d7e196c04e801d013e1ba404786391932187c0c381c706fe1fd447e92d1108d1ba635f865b01b21ba431c85fb0c3e170461885db04f60c92374c6bf003a034c04884cd0816196c2e180d9005e18e4269861f04e61704618881b21e6176c8a185a3256a09ec679801d005a04ec0ae86e90fc61fcc3f087db0f821fb411b814d1c8d1ba604e809f19de37b475685950db21ba23f7c0a3013e464a35fc0a3013e1fbc2fc86bf09fa052a35fc7ef014617e404f84ff0c3e034c00e86bf09ae134c04847ef99fe0364051809f0c72197414684fb0d7e007404f8d21006218e4323884301b233fc32e80a3051a13ec32280a10b7a034c04e873f229a09e413b86030c0a0b0419284c51136024464c8187237a1ff43f883db0fdd1fc644888950b1a21c23f7c85f0fde1fc242fc37d0146027404f8cd110be233c71c489b813e0df406c8cff01460a3427d802d011e450c95b8cf320961ff646e889b102e33c43fe4439851a13ec35f417182e231bc31180d90146027c871863d0cba0a3427d84390d7f237c28088d282e305c447b8627087309bc39f417182a224344818171070210e41b386bf19f609bc47b4cfb861e0274016809f067e492c1a387fb1faa05e466846bf8142027400e802f0d7e097413d85a30f26) (q (ReplayFast.packedGroup 6 0x27f265accb50c61388609091ba9c1f08042a24e098c1a38226f6cfcb1d75378e0f48fb52262493260ec5a506ae0bc484f4c19983a16ac60c415182a236fa6eac09500ce03847284347868e05723adc46b0eb536f62ab829a988319946204dbb81fe08526dcc0611fde05026dbced51d1e05b46d54db58052062a104c2091b3532661b18c989b6711742464db180920f2c95d80ae8bcf08dc3b587030bce158a29cc36720061ebc3d385390e3249326d7c2371b5b341480148a5914a16026d2c42707ad2d5e2c6858b16ad366e17d83a48bab17541bd83591b4a366c04f8479239e2a6a6d2c07500e611e41bf921f106e170239ec45d0e7936860e981f29b373f4404f85d5a58a0dea2e9c5d50ba6193a6ccc1251315365e32f8355073d365603a923e9b270eec2004d8d827204c47e2447d80c211f26c5c61f1b0b197431c4d7f9366251c0928a5e9aef03dc05f4d5f8b5631e2570c36506da2b826a3c2d5106532a62328ca89a4b21ac22e8e0e9a47072c02c81c8839b017c02d81cc8e2f044c847459b8b361c5c1a642579852095c4704d11821e0682681c3bb080929ee1b38a7a99f711cc6ad488b91163fcc67d858f180d33fe047828699f73fcc60e4cf38b4629f2678cc290add33be6bb8b751852344c8b24ce5a1aa3fec8434cbf8cc6168c17b85e0993b153c8ca4c9b86aa4a1402f9006826f0c3c09b832899330a241a64c559d7e06bc7304c3386be0722618c3f7210530ae2aa83fd0afd2d4e1879012967f3d7479b834b1d912b461fb8d74930b0d6c12586aa925b0a3c79b4927806a008c09d4919936e0494531490b935a049452c4905814601cc8624901814611c406e42a3854638bc711829f1c5523f6322864d073923e674e8e6d02d6371a47bce0b09bd23ce2fc8607068523c63328359186523ae96a8d468fb70b3c3ed48e386b60c4c0988c5491c316942b848dd81de40aa130d2d7224a0a5413081988d0b0db4185814d0d09236614792d691a7400c1b587a71f761c642d488cfa1be0e12466cc7309bd22fe8f8818a914b18142fb8340913716941278744912b117c0f1872490d3059c09f86a08e0b0d6461546cb81de21a2297c52f06da1c121d0c359074110b6029842c85f3117c073844909de0664365908505f21a6c21a8009015d0a8e44a8f2f05463c0244ac2a505423bf2448c0f111e122361aa900691172cfc65f8fe516a5220602e8f7490a31504428487787621002437c04308361faa436c4bd02bd1f8616387e08dbb010c20d86dc90d710543f54869859a435a21fc2c908ba104c3f1874b219e441c21f486588e6203a3c8c45d081a1e4242fc17f02bd217620b8c9090a311c469245778a6a122a03fcfdb0d1e01fa25fc577097d205e0eb8816909b118416c90d6801b00341f2484980460242423c6d3091520fe2068928906b12ac1f4483381da4682417c47705a120ae07f89cc9053172c35f4823a1ea1652410c1172469205e22f918a901f01bc07e80dc901b06940ce480b83aa0b2c392480982fe4562400c76919351ff60c087f589764ae23f8c0410fd51fb600f8c988fd703b403e45938b260f9a3f1c0f30b9612423f0c29f05d1164e87a85928fb7026475747078b921c1a3eac54109891f36192900700be04f23dfcc6b16b91e662d182f526291e4e1b38aee8f1f4b4c1b28aca8f172b1c1b28b0a8ebf0d9c1b68a7e8e7f0d9c96947118e2227841b689ee8e230d9c1b289e88e0f03cc3c547058a5e0d9449a421f843e0a1a297c52f12591bd65428ad08dcf03a487d46e3923225b409289d68dbb03b43cc86be86df0dbc36e414380c2050a35fc445253d1ace8c4807a8acb4c2c209841f187d154664e800d002b00541f2452f86ce249a280c52f01260372227cab106ca2be221ccab706ca2bf218fcc4106b204fa146c415081a3772054c50b16c10096069828301520a12005c00b004a34741ae802f826a342a005c0a3013e00bc09080e519be20840059279114500be017828c863b00941008d1c851b027404f828c804b00bc01242a79f663fd47d84025813a027c012828d838e347211ec09d01422612017c02f01cb22942818888805f347c2a08092804b009404e8031005a0074017813d24ce0502053c025013a00c400e802f24cd002e00588be812718ec06c85508017002c06c8031005a007401780931abe133416840938126002c06c80310c3e029c20088ab01ca134431c81498c8e450a072c0a701b200c400584010126028c04f8cdf135d032604e80a10c8a191c16140a984960c0a053c8ab0016024c1fb80a70146027406c802d09b2057c06982150c3e0094018801d005e027c933813d0c7214c432384fb200e02a406487c10fda348c3f140c986f6027404f8cdd19a102a6467888c814f136404980d3013a00b400e809f042a05040e390bf0fd5024e00580d9006222fc26484d30801002e049800b014e02a447b80d90146027c07290e2815302a444980a710ca02a41c08377014e00bc139809300ee211c1b28283054e092c406828f11d9029e0548093001601dc06c80a3013e08f40a4861f014e18e4137837d0c8a191c32e865b051a4cb42de84fb049609d4064890510d2203c373890081930df466e82a7051e0322153c09d01420c7211ec0a9012601dc04e80a1054e213411e829318e21f1c40a87e110da) (ReplayFast.packedGroup 6 0x4ec3e980751af60e4c19f88410f861fe43ff47c3802e216400d80270662184409d80d505e202e469f8df1110a02ac3f340758fa60cc430887c3243e01cc1988075106e1f423e1c7cf0c2a1f0c3e248138b16477a3e1c7c3060e34fc80647f98fce491440e47d38036009c19886110276035442c801705e202e43e988130ff220b409288971be1184642c801705fa0cc403a807300e2227c4468c4d18721ba442287d3120e232c42588e91af6053430883931cee3aaa422c859002e0d5444f832d00e601d461c86e9111a21f445883931eba39dc42248b1866235ec3e848978156225a44fc331004e006c09e487d84a6005c17e88e70b1623ba43dc3550cca082c1cf485980e601bc14241fb8cca0d6450a41f583f603140fa484f831a293241dc10b10750f9622e83e4907713940cc47d78a4631923e4c44718bd1ef61b2926b1f6118462c588f486d30d7c2d29092802f005c3e48331a442135443941ef83ae07ca00bc1ef02ce21cc205885900ea01cc038806f004e006c00b881d02821ef435088c703ca131c47c889f1f6a1e743d387030e320e1c1b1833f10763fdc0a68369024e3a646c78e8f08ba351a00bc017117507be42c807100de0cc4460861110760df40f74611a2a622c2198c0171176079442c8cb303ca2164039807110760cfc6be83630c2230020f7c36b02a1036e2699220802f37bc42c80d500e601c4037837d01b6134c26688a7002e213c26c87d7042a07bc6db815106623a0a06dc0db1c9a21f432d86390c3e21ea06dc5c301b6393443d40db81b601d4039861f1bed39de1b1807300e24bd26f4c0612335210630a861710810a361468de91f3a3e92146ce15051a377a73acc8d1b69047608e878688ff16b423f85cc92e325c42e64e559f223e2c2cb8f3c98a300d40138c870f721aaa611c4490e69308670784da981f30cc0144b4fa2960af25a0cb41181e2d3c6114551813e03721e6c6430c960e92008c453009210341d48791260a0f32006c5510022003260cc4f108e2486a235c46b07d12ade30a8ab69747116c224848b226e02c2599c5a32049128680a84a0960b0fc414946b58e661ad41e744a58c761824251c4a509452a161008c328947128c01c4a6d8a162d9214ac4610b92124210ec21d059e0a52383c21d0e0d26a64d481d103b23a024d4ce551ced268e4d181d903a6077c75a49a3934607440ed8e84934739f473a414b829636fa3fbc35b0fed264e239843c9323129408f482981e61064414497d907e2c143bc4767812e1d9a288c5130a222cca4b8c4450b31250e037805325dd19ae150866a8ad3142c5b443db8ad20f6a48bcfdd1c8d244604c82c721ad243e60c8c2084b3169412c82471a25242e2fd86050b011fb617a864707c107b61b3879e82e305c40f6835f135d1f7e28389a28f3f0e1c89890c284b309642b54539929e26ec0928a6684b330a412c857282e3132c0b841938482093401c41439fde050a0b8c1ed06be0d6c26485390f3e05c44bb89b9122a184c319879d0e061bac79d8f2d09d2242a0b8c79f0a7213241ad81ed06be05c449081e90a0a38e45364171832607a4092817083271f7c4bc8f3b0326250a3efd27712991e7e0f687df0a0a2e92390c505174517961c3871f0e421c0c3cf85e48fbf0d7c0f687dda22626b229cc4c906ae2be41ab835b06be1f744c541ed86be0d6c1ab8f4b03da14e43ef8993132225c448883091b3244a23efcaf90fbb24bc51e8f3915ed14e6265853883db1fb429c84cb06b60d7c785818d0a6a139425489a9121e245c4be87df0fba400c1b38f2d1c721e9c7dd846d03ce07b438c86b9059a44f248bc35b06be14e4785818d09961fb44d48f3b1375243e48b8f3b121d26a6785818d1352248479d894e935307a42858e3916d11fb61af8f4b0a72132c1ad84c71e162a7429189d306ae12745e787ed214231424bcc94d1372049453247ed827e0de4542894d1cca2a7474b8edb02d606743f68dbe8a7326a47e5853906ae0d7c4c44539893a14e427c850f1e5914e61af8f4b13820d7c1ad8357031a26a44c485391e7625e27e5cf4b06be27024d4c35f135129361b2834e9497292c5264f4b89920d7c8604f3ba13a272a76dce651db605a474b4f398c2629da36dc2c70db53cbe0d3924c9e5b0d9c3d7478b833a3c2a3afc75f0f15272e1b3923086e317ec2f98370933b26744e54f0f822e0592786c5fb06e318043038370956f185c3098ab681c707440714f0183de38e241ac46910690a36209828c9dff0d6489146e783a61b9a0c8c46103213bf60ee8efe9d6700cc7594eaf8c063aba6f9c4631be51fc620f87f09a0717bc681483f88ba20fa615c625185510b60c3842c90cb028c4324677a0da19da221c0e125810bde17b84429ca700f47294efb82fa4ad2765c62525152f5e3168bd69d9306dc6884ec786ba48ba760c317246d119e16b84669d7f16dc21e4eb3803e491a757c4a323191e0e00f87829d27183c9244d3d8c7634f25ebc61317ad3a2e2d290ae843f087c1424e7f81ee2db2728c0f71d65204602f900081c7038c4084e4783b24b223adc2d70eb538f62d085b707ea4342431c8631ed9340e2fb86050bfa340a71cd24d2262400a717c3651c4538b61ac82fb04060e9268ac60d1a2931761af8c5c9c57153c96a857e9c5309c41174e238616)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfd406e4147892a051c2c785190b16131c5954519828e162c256cbad0a0e2d9224ac495028e162c5df4495892a12b428c826f0c4e051c2c58a63061e26141a292b902be00cc086829918aa281c1478bc48d970c3c90c44ad8a32051c2c58bd914ee12540a3858b129512564528519034a09bc31381470b16163c0ab84d5092a12b44cc455d847608dc1658e048a3309bc31388a5028e162c316800b0a321574365899d12f6472c5ab46cb801631446848a4a8abb14640a3858b114a26dc0a3858b0b1e18b40058d0903f629d41788daf13e914660a385190b162e4a28cc1470b1624ec28c8c751339146628c814718a2162c53145198a32051a0f3c1e71c7114662c58af50b16146471c8bcc8a33162c45c88b712962f340f3c1e71f6a1e9c38c879b1f6e1e743818615201e44b47038367227a15740938123046a146432a86cb092e19c249dc8a509aa051c2c792fa8abb44b42ae9202914b051c2c588a519662ff2452c1471276162c1378b93114a2eb249dc1470b162f320a3cbb70b224bec0a384af898e2552256ceaf262d125635490730b05051e5db814716622724316850b16f9083610682fb01a1051e5c68615092a189c2c88b310c5a002c13784ad095e29d44cd893b14ee291c1878b5715ba051c59a4add8c763abc81f44af8016189c13791cb16ae26c452e861514ee2512256c59112aa135497d44958b2218b46868a750b2233bc56e41478a2e12541a0834506c6051c25643e38c0616021a4c6270926180c303883706920f8c0a384ae9a1b255426a8c7586f631d20abc31702ad2cc65d98bb70b222554316800b1a1a0d643328207073e0e941b182fb01ba342453a8b3119e22cd428b87ae9a130d6410386651a120e92686caef19de2eea684c2fb01ba0fd481c87e7210533c6292903899df0d9c2e3499183362642628c62720620d74187800b190e3144355826f0f720d14765815e96ff141c5bf48a58c4e145434387af0b520d8c4524cb38c5a141c5be4c79828e4be263ac26f067e189c903932107ee057a2e3d0030f4e1c647dd85c70709319646584a496af0c3c4468b5718bf04341a24c298c4e160441b83f50b79307e7609250981b09bc8be4bf784d6090c141413784a204da59ecb3d0b222fda600c5150d0d2d5e4169284964741cc8d349c78e2e271a570c8f106c62b6e754850f20712b661068d9a95af3fdc5304a8d82d2411a3a8c3130ea123561308b2c8eab0d545ed451384160342130c7d122d2144c0df82608ea308040e78e9f0052235482945139516185c4ca8b2f0eaa1d4456d8c750c661ed428785130f3a2b5c56c87131a9631aa3a8c1a50ea22c8a3e7c2890b460d7c85b47519e021d423aac26115162cbc3aa8ad48ea30c2c7d98c75252e38e4675879d0f4e11b4389871925ae498489e82c70ea11d5663a90c71c711d46077875489d32f8414f8d5e8743199410383a084c32cb413087d0869f199468b4261869e06945978b2515162cac97d8a4506da430c3a8907516ee40246848ea90f3a07742748235020e16bc2d5871304c11f0e3989160869f2cb43e887c314ea0d3c3e7433386da0c2c30992971f6632cc3ce879b0f4e31d40eb87130e161c6423692d7066644f407787da8f871f0c59790c30f3a1e6c3898fb715160db48928fff031a143c63584f9163e181c3428c73126d173e2d585ce869f069430d836d061618cc6758c750f3a1e6c389870b069e0d34199810b1d5a1b848378efc8f9f1f3c5464a7596862d5c5aa4995932a2b8453a4a9580823bb24cac36506ce2a523e2c7c513292cde1478c789333141459b49959332140c4ca4bef8a8e12925e8c28f0b3d0bce17980dc96033a5c6df8f5b1eb239947aa803f23592a4e0768b009523035c107444d889a2a4422484451c652a467b184531c69113671b8f73089a3d9250ac2c71e21265e80b92c492fb0a0c13f80fd0121241e92d913492031a9c6b081ce91f30bec06e455181f202fa00bc0170aa1129600b84a48947005c25144a1802e1282408c0171021064e00b819284b3005c12c48f5802e439a477c01719e1095e00b825691d3005c4804717802e1c5a473c017183d232e00b8fc4918f005c89748c1802e3632440c0171101200600b88009177005c93f48b1802e490a453c0171851140600b8500913f005c8934897802e4b8a442c01719dd21f600b927083fb005c0fe4529802e14a2439c0171d8d216600b8f749097005c9334845802e48aa420c017244920b600b91cc9043005c689481d802e34323ffc01717a11fe600b8bee8f73005c3dc47e7802e3f42180c01706011f4e00b8fd28493005c12440dd802e037201cc01700711f464cb850b162d1a461188d008a1b1a4427d4387861629341b28ceb1ade0e1c08581ab0332063c28645cf8d024bcc2e747cf9522162c54947c58a16141458d47c3962e18462818b2086633e7c7cc84ef1da10c7e00b91da84e3193418f40db836e083a06ac4ab12f901d600b8139245901ce33085d680e309c48ee406f981a41ea015c10d02bd009e410815e803717ec31c4017802e036c43940178056006c03a83df00360cc40138017028201cc03782530505005e00b807106b2216417880d50036451400b8071040e488203ad14910e501c60389259114e131c439407190b2005c178833100e601c4013801b0c22) (ReplayFast.packedGroup 6 0x5a484d430180160c048bb482592f6059c372829d0952016c3168a37144a29dc801879d0f361e9c3818fb70e161c6441388d50b2220945844827946e1b9453b90030f4e1c643cd870b1f6e1e743818167053a12a42e18b31104b32e494b846d213647640eb80ef059a0ba437d90a31666209c412902a96673fdc9298c4896631b9451b8a2515dd29de02d8aa8944b05c402d862d05e232fc1a788d5167a16445bf46e580b618b4130858f0b221b945638c11144e3054147837f0d060a9c58546e580b61b941bf8a2514ee2b7619984c094ef016c31682610b1e2aa2512c05b0c5a09842c8858f0eaa2eda372c97b0dca016c3168a7711aa0d8c7dd85a920061e7438990f3144929de02d83789487016c17e8aa90bda400c118879b22c609fa51bc05b0c5a163c13046e580b618b437288d493b7016c38ec62d04c11b96521858f13b6266402d84a915520c1c801879b0e161e74381805b0ebe3eec3d78ceb0dca1c7484d84c093b7163c2c88bb700b6400c3ce871314ee298451b88d913b529de02d8aa9060e0bf4309800b201a352418085da9487016c31688d50952163c0b3805b20061e743cd87030e261c2c51286830ebe3eec3d789e514861b962f69161060e1bac6b38ceb0dca07847ed925293cb29fc51b814713c928962c8858f00b618b45a08ac511b22892521c333148529d62db83ff0b0529060c2839e947729042838a3a94970d7c70449ff8052073a4fdc7ed1d1527d64ff89fa936707f40e7493b831a4bda17fc50b1705016e56e89f512760bfc02d8a4b061e4a0c12987ad251e2bc44d98bc31bc62e3a525ca7514bd27d656e8a4b127627d45eb86330f363edc5de8bc3171e16ac6348c0106c62ea453b8cef136623c4578459d851e4bdc6a6859c95bb292c4fa8bc3177a16ac49d89470b222c9c5c78c0109aa2ea253acfc10c4e09bc3878d7494970bfc4fa8bbe948f19344424a338cca3f0a50dc4a309ed27d617f805b0016189c1378fc11aea2a6c15f499d86c623c24cdc2f103f524ee4ce85911336016c17f893b098e2c9a4cec05b05fe24ec5df499b85fe016c49d910a848b09541228038927718a41378d7507fe16f47e044958e8a19148c08545204638aa17fc05b0b42125449d902505fe01cc00588851336131c26a88cf05b62f5c01a8661103611e44ce85451d6607944e4d08915d52676107854493370bfc71e80dc92bb0e5c2a2493b80b6168424a866125c237b462285c108e611e427b9110919f198445bc2fd07c1125602d84950b42002c4428035218220de7598b5c8fbf11dc21447638c7a3a441f04495892a016c316812d0fbe2ea23abc5a11c4e1d8c2b644958c5a125426d4147a0061e9c38c879d0e260d9c6d692692279016e0a388370cc2016c3ab8bc31c724084796475780b61d5c57840a9815226ca41bc83700b62ea241bc05b12b91f7e28487de8eaf051c02d875705fa176c2d483631f762f0a3d2d0e113611e8600f90948eaf051c341c2fd0d051b2e691909525891a0e3318213073917962db83ff0afd0c0633185a90b6e3eec18080dd06c63bfa2aec1a30689155e93992b708510f3602e81ce86430c842ed43498bbe10a2190d099261a12fa0d1c30f02be043419341258762284a038c8cb00e200e202dc627028e002c137805b1d9604940d182fd16ae32fc13f82c100aa210412e8341068a155c3ac8349181a0ffc06e931314360f343d041a38642068c260cad50b1e2bba190c3210aba13040a390030f4e1c642f28363119d1796137805b1216160c25e92f88983016c137858307fe3b2c21e84c08abb051c190805b04de3b2c2d492a71d7e13064e9910e892b049497543498c06130441b4321828e016c09292eb0347051c02d862704de0fdc8588c0d13361d6437485fd028e002c06e88f5011a0a0421481a3100104961378c53116e0dea02dc05b024a07a631684e0824b051c49d837b0d95016e02d81471276146487b81471276125428c805b14ce0dec092405b80b6051c49d849502e613540f48af90c262bbc4f5892f046e366419041e980b6051c49d849504de266c330800b11ce143c57c92750249016e0a3893b06f6016a0f3c719119d05ce17a8b3280b7016c309814704de125426a90030f4a1a0c09281e702ea05cc4d541e7828e125426a826f00b6049480187a50d06184c0ba817313621f943f481e682eb4c1c48a412584de266c26a86610016239c3fc850f0d0e16a44858073237e4be495c8cf280b7051c137899b092a1354005812500b6023406e41258816170c5cb8fb50f4a1a0c30a8bbb129e26ec0f48125211217940ba855d0641016e5cb814712761254005826f13361fe431384d52396487428c86151f6a1e6c3ab8349133a2ccc812930d050219343d0805b194d2676005826f11ea266e2db83f50b0524ee137862700160bf465f8e4b058201544cd88b712764c4c864825c916f0bf41608e4b00aa09bc313800b02ae022445b499b80aa09bc31391cb011e2d5c49d825c933329142c78a5c92f72cbc2c78bba82e7049451981e902e60c1463c493b80660c549284495a4de09bc31381470016055c24a82fd0582022404288b781ba232c94d4495892a229631684da8d9709bc313800b06824c84485847701ba23d404482c08a3309bc31386ca892b051c04782c105fe0dec313800b2642)) (q (ReplayFast.packedGroup 6 0xa0239fc73f0f1d155e5548bb514063ac4577438b806a20da0f3c55703ce25dc4f0838b0ec628b460d89e516210e2e81c82fd1629079e4bb89e1144e19842ab89db03ce400c7dd87af0f3a1e9c2d4850f0e261c642ed854505b607941c587b483cf155c02d90031f761e9c2d481e71501289e81c82fd0a1e49d41d049e18aae442a4edc05b0e7d25de2ab80a88ec7016c56546e5a44e46fa343c2fd043d1a0e54c8145064d155e372814700b6002c2ab860d0b4238f475d917b07a608c421e897700e6409413d82750ec6312c1ae86870d0525de2ab81471d760f4c37285a100162d7475988848e0b168430687048cab464452d45578dca051c02d865509aa131c55b81bf0aae18cc49ac79d0f361c4c38588cd9562113c4668a0b1d622f22466ca8715fa388c49a455780b6051c37286550aae06fc330800b13761ebc28789db11cd155e0a386e50caa131c26a805b104e155c02d8ab70c661e7438183791776410c4668f3102c63a5c880828f144d242e91e89ee919b016c227455780b61b9432a88270016155c343c6610b5216dc343850f11cd155e02d8379028e13542638ab70c661e9c38c86610016176c16d88cd0f5e0e142878aeb23f20f8c473815d04f20fd42ab8b00919b016c2638ab7119a0d9c57548cd8bb60b6c330800b119a149447a48cd80b615140f29089242121ce2db87f88cab2ec4439805b0dca27840a3862d0c262d7451b90030f3a1e6c3898fb70e1625dc51586550b52242c466497780b618941fb89770b521a1c267850f13e528de8c18aa69277273c1288243133121ce02d89e106f22ec45ae861320061e9c38c8a2b1f761ebc2d4850f07c6097c2ed82db04ea0e147818a3b127621ca515c9bb1761289e5308237225927ce24e91f916dd2786372805b06b24a4a1f1c58321420f8a4edc5b707ea0a4c86687ac904f0bf4413490b860a242c12f8ff10f69273e1ae87ad065a04e442249778c4a0fdc3ac897693770d9c908499986ba01d4422832692ef0d740058c2b052601d419343e389ee17e41f146e58dca016c17f90b911a615a62b489ba8f6b27ac46c8af28dcb1b944bb917b04621ed24bbd0f700b60bfc4bb89b121d625b24bbc05b05fe142c4fb90eb16bd21ce4f0823714fd1ed602d82ff0f6a17b44bb47b58a1617b452842ff952e142c4c0428b8c4a2b420a3c147164e051c1458591177d0a2e3da828b05fd1ed63e8828b8516002c3da89990b42094c43992630c0a096a4ccc14714491fb630a861715691ed60a380a88517051c1458b2685ff18b409689da8517051c2c88bbf0516051c02d8a250fda0bd41278e8b0d4a09fa145c28b028e29241458a371332051c4e782ff028e273c30b820706b22d143da89f2939f016c547499985161f4217fcb4513e6279456f428b8516051c52f428b8b2228dc0a382ff139e185c1458a2b182e2794587820706b21ed2145c9cf0c5a0a2c096858f1331273e0a38a6c85ff16440a38a2705fe273a513c14714da163c5138bb294db016c5554a37946e45a2521c62d025928de0a38a250b22016c5558bbf144f49ec0a38bbd15e227945024a258b1e2eca4dbc5b701b925ee8e88544927733a48b0482786fe0e823dad00f0c6604843ce81c90e2624ea2ecc25312b513060e78e7503910c069198dc7082e3db2145c2fd0413185c319879b0e160e841b1916104be17b45f1823102420a04014838c828f0c0444d814700b61ed45458b2913e22cac1048ad505c60a2a104c3010f6a153c10491a904a61d147f7916b0c5a31340308859098217648b444c18f6a1f42104c7b500b62a2c52292a10f6a27c4522805b15160c1c30b8b29060246043a286450c9a08244f28ad4841329148b487d109820ecc58b862d201a140c090820916411ed618081470b22153c41391a904a61d1402d8aaf178a281c3da897b13ca2bd24bdcfef22d6094c3168c4d027221642ec84ac904f051c2c8805b155e2f144138af5116f27945034827828e1644531805b155e185c1808827116e08c487448b794c62abc183861723021d1432284ad09820ecc5b283590c5a40342818121174208261c689d3086208242704827828e1ed62c8875794da26da2ecc20712b607ec64184e125b6274c80b44c187b2349c02e838c828f0c0444d830122f6094c180917b0bb208c402d84c1156e18cc3ce87030e26051a341ca670bda2ac22f2caa70a1226020a3c147242a29844eb88d9146913062ec83011d76153c02d86250bca18341bc92d90981051e2f68a7913c6051c55845d98cc622dc18044c197e21d5a180c05b0c5a0c0446a858f104d0c0651b86830b460c0402d8cbf155225ec5c684c105ea0dac94b87b50b5217645d34683946e1a0c53b899995ba28923a8c60f18e60d7409a86010ea11a0e34186e580b64a52341ca370d06016c3728999144b2c2c6088a2713cb0a3c153499980b61a0c51b8add0dcb27945634683946e1a0c1b18999148625ea180c3010dca05c402d862d144a2094130858f0b223052512c05b0c5a289446a45d98cc21762512c6e502e20c0451b860f00b616445128ac504960c94786833316120dfc9564a258dca05c418088258c1e092c3cc8f0d06490c064bd88250dca016c3168a3706022354413c591176d0c0653b90030f3a1c0c3cd870b0c26251452e924513620c042608ff71892) (ReplayFast.packedGroup 6 0x4dc187862704de0d041a283630c1e02d4185851906aa4a1464d81a30f062fac7de904d1d5216a414690170b12028c46b84e70179162664d826f0c4e2d5c46583fd0b110c2e187862704de0d14307851906aa4a1464d81a30f06443c146c63b19c612744634157861e189c13783450c1e056c8e1882c826f04dc146815706161a44452430b8bd202d41858685917e2ab22f4cab7016a1a14317879d0ed617a4348c37f10f517a605a911d21822f24274c69112b5055e14681568617430c3ce877d209a16ac3af8b370e210a3614680b50bd20c2c8618ae10f3a1dac3be88cd1306278c55484e91a01233605a90c30f3a1c4c5708d73136a4494282818d1e162e7a185cab1016a185c317879d0e261df45dd830b179113b61bf88f08617282c185828f0b3e0d4c21584ed13a62e922f4c0b50d0a430c3d387190bd2171c47189e68b8f171c4f145e9816a1a14861879d0bd222fa342cab1016a185c317879d0f4e17a438c8a2f119a2c4a146c1370c5a235430780b5123643041ae8c73026a256c30083131a1620b41fe868503fe073c1eb802905191a163168684918318ec1ae91430c1e18242aa88c10656241c4c8882c924340c4860491b826e4baa2a6c25100c20cb224fcaa50a0a26020abc1e9026f127c313826f2396151c2a6808f206204dc0ab8bf7007230a430180a3262e03922a6c30f0c4e09bc1a083452522068a2a3c30f0c4e09bc1a091cb186216f406c8b5706f5127e2a3854d112629b449d849f24de023c09a8262893f0fc42aa80350c4a133c852849f229a11e45b7454d8a8e0d7430780b50c5a1534047866f09aa1a1633391ae8a9b02d42a6868512361c444f3904d13d1246e05a8ab70c5e1e9c38c85c7159a238e54188ad85c644f2342cab7016a22b4388862f0f361c2c471904d141a1a1448d48e393de247c7178a10915b2adc05a88ad0c5e1e9c38c88cd12622bec3428b12919b0b8c1b28384917f2f241998af2915b2adc05a862f0f3a17a6389820904ae28b22f2c3672099171e53c9185156115362a384c70c4a0fdc3ac829906f202d431686670b8e2dec88a854d06da3cf22e3c35d0c1e18ec8d7459d876a10a22a6c9f5051e270a2a3c0b505aa43046a191e0866f151c30291c70ac50b5605a82ff144e42e48fb8568835717944d789890c2e13941b2830b0c622a7c3ce879b0e261c2c7d88a4d035647f2117c26d208608ba145c24f05e20a1a0bac207071a043c962411d8c7e1824905811c828f4b545b740b5816a016c5558a49016a05d40a3828b00b60b54263889b15462ab451a8a9713c63ed4281879d0f362a94389877d1f6e2ac42d58e450a1e167216ac05b016a2aac005805b028e292405a817525da153c1298a3b04b646a43a2901b05fe0f4c326832b00ea09b41178ab715620a24319879d0f461df43408aad152e278c53c85ab186a0b8c944428b80b602d451b417580b629242c58aa9016b05d4524858b016a2552131c35903fe22fa05ac14709aa02d40ba86171492162c0a386330f3622bc52e8945115a2ed418385ed1cf2012c0918263098e2e32131c70b029a27f419b821905aa098c370866d0a9a125c2f440b5816a05d4524858b12a902d60a384d5149205d414586170b16002c0a380b514da18cc3cd870b15de25142638e2f17190a2e05a81750f1d095e2d5929682eb0a2c0a3825702ea195444d90c11456185c3198e790bda1e7409082310e261d143268787031a171c459d1871755171e2e3850725ee27da2e3d2f714010a2e0a382571136002c194825314763fac2e3825b9476094c3a2864d065618fc515854f0c1a0a2c13689c684af442c0bac14709aa05d2104cbc915f23ac45054175828e095c0ba825b098e22cc515889b0bda08c43a285c71cf204841c68c83041122ce0a38257098e295c490868514cd096e0a384d504ae051c52f8bbd098e251c18388b30c2e17b473c863300961e743cd870b255e2e3c091814d13fa0cdc10c82d504c61b84336854d092e1e5212bc8e3028e094c0058a3b06ba0cac098825b11de208412b901b0652296c136828b0b8f185c524805b0c661e743cd87130e1628b4466836b0b8d296e0a384c70c2e18cc3cd870b171e2bc4717894691c7002c0a38a3b203642e4199856884af091c471882104ad292652d814709aa2922523cbc5179a2364503432984a628ec1948325025e291a53fc555234d29de29189f294db0d7410381fb12760bc417d80350046169c84a8c412032072a524c0b5149212b252dc0b5095929260a384c7016a016c557894b17261a145e64a3b8c0a0c441898821235124560878140906f0acc640425f86aa183c12582f118e23c3415e4175a1ee02a441b8147218202d402d82ff09aa0c1c30b85ed0c6608c43cd870b02ea24544cf8503135a460426384211356053419b825f1aea160c2fc907325aa13da0bac617248a05d2516c7b515f128ae12a8c9c8fbb1f74285850516b50f3e00c86c7079d289e4da850b16c527861ab82f1069d276e2d58c0a92ef17e4301914c906f02d43c7c7a50b161d5a0d5cead066a07640d5810b25961b8206acf591eaa3a5c7a98e3101aa3d6a0f3cf591eae3d6c76182f91c6102d60f3878f06be168c17a8837016a41aa41bc1e702e6442c0f382f50bb6002c4db47af84fe1a9415e478f83ce05cc8604763969e))) (q (q (ReplayFast.packedGroup 6 0x18d41c487a2826f02d430b81370c5e1e7412f80190e2622cc33a8cb686570ea42c4425f95e604de12f80bd026e02a212fc13704be185c00c80b50c5a18bc3d187a70d021c6419587110f9a1ebc2a78625027e39c433d86e3232e3bc417185a903ca3d248bf858109c609d424a47cd826e02d412f87cd22f608c45e990f68f9b04dc05a87b5827e1d7e6bf8e708cf724644a5432b816a185c317879d0e0604dc4978a3d1a1e262a09bc67b026e02f43af832a8ceb213c785432b84be19d405a867b026e22dc129835d0c2e18bc3d387190f3a1c4c2d290b4826f19ec05a86170cea18bc3d387190f3a1c4c381825f00321c443d7813704ae2ec4263832b1d62277a195d0d51fee08c4090832b23011ebe5df875f84ae2f0a388c67b016a185c31787a70e32097c00c824f0b4a226c0b88751058a0b6c8ec8bc28cf719ec05a86170c5e1e743898a2c8cf7097c44d8af08ceb19d405a837906ca3d7233ac0b50032097c33485a116ea0a6479b837912160db47ae4669849e226c0b882f50b461eba257cad51a5e2b8a12fc25f017a12bc5938bb31f661e743b58d2f16c112be12f80bd0032131c885425f816a185c317879d0e06006438884af0cd229747fb8d4916be141c5cd8ba704be18945d946698952185c317879d0ed6340469a879b0e161df43898703024e13ae0278be90a92185c1838ff7046a30b495783ad021219d433d84eb149912be257840b0c2e18bc3cd870b0f3a1df4381876b095215245f48d351a0219a426386548cd3013c30b83071fee08d461692af021219a2388c6170c5e1e743b58aef15c634bc56a84c70a0e2bb200cc71100322ab2388c0191722006438880b5017a1fb4317879b0e1625247178af28e23006455680b5003218d43ce870314c23fdc88d8b6312922e44281814d173e3a8431f81608de328d455491df13c50f1e6978a96803318b400c84e0824f0f1c5224019824e02f400c8aaa824f006455186150e22006451a892b024e2abc05a86350f4e1c643788aa902c63a843a889e31de205a486c47519136093c82082470e7b09cc8d146f1816a18d43ce877d221a2a5c22591eb093716ac55841278c5a137c00c8173016a28d44f191df155216845ba82991259006637889410de2006405e8b8e80331bc47d9879d0e0602d44518a5721aa3fdc68781270462048c4d58019171a058c5ac8ea10a0605ac5c58dc90c7e109c04388ee8033228444e86170a92443411a8c2d075a00645ac850309351bc638880b50de2058c750814d1296095c4a746f1816a234c378894e8e2329e457480b502c63a840a6892e8de305340b18ea08d4b1ef451142c5857a0b1435292aa8d2340c43a8429581e60a52138c64104e1129e07884a68cf303a439e463f806a3aca2f4c3391e1d09a614e8e4080d701ac13445df80ce327a2e7c30f0f99162620a8d248ac303bc405454783ae224217cc1dd05f109c6323827085af0b5c33c44a783ae4b721e3cd2f14a10e2617a85a30de216a42ed432b8a6a08c43a2864d12020cac846828686b70f1c2a58560865706940f281cf0392358492d8dc9152a3a8216ac061127903969548161062630e205ec0bd01ca0d6c41240e5817a039498c82d513c2430216ac0bd130a039498c825a85870a6c161425f93a6428453b40e5817a092c1ad860f01ca097c3fb8feb05e21914786880501760e92104c1470525039605e80e518e2181c0d5898518e20c4416a86050c0e096c49d83f1052641cc10483c285ab0a6c3cc426187e2129a117c7690bbd082654d85a90c0a17ec30380b508421ba48a6890508f213dc8878aeb06ce3ef20f4d0c30b9e1e8a072c0bd113626141ad824b01ca1fdc0f48c71062218141eb8209016a0de41eb862d04c23da47ae875f04b60f2409c8889133108261fe8b23185503962d182f50ec6358416240bd817a094c3a2864d01ca1764946832d22f643040c2849481cb02f412987450c9a4a0431f917b0a9e46a430780e5189a406c449928d2416018430383111b2a2164715893d207221fa072c0bd04a61d14326917b0a9e46a4946832d00c2039469383b11fce2a6c0488303050d039605e825322f61d143269281016a082455b8631126a096c117809f0142027405180d301ca13ec181850f05461c44754422f8a9e46a41e982530e8a193451d832b045e01d212dc2d50ead0826129917b04b645fc06c85bc8357255c07240bd816a02f40d58627061e09bc1a0834506c6082444682fd21920b040bb80fb1fbe29d44e68c310b523ef446242098a3206ae05e9295035602f4104875106f202d42b490b907120bfa104c209146d0e261b58f5c835702f494a80bd0356151c55b8661016a18bc3ce87a70e261c6449a89bb1f7a16a42c48ea90bb6143c16d854503ca0e2453c458991a61ed22a3c4c70c5a098405a820915622aa4861879d0ed62a5c05a83c91a6a2ab2104c0b50c2e18bc3ce871304120ccc3da41ab816a18b40d584df0c5a138c05a83f70c4a2d745d8849d13e6230428782930b523ee205ec5890a8e40c405e87568a8f18b42c48627061e09bc1a285e906aa4a140d187830a8e1f342718cf914d917a628c8589817a47cc05a862f0f3a1c4c5238aae8617287c5ff8ac311b2300a09bcaf5155e22dc5e240bd816a04dc313830f04de0d041b180bd206215a48268a26817b) (ReplayFast.packedGroup 6 0x19dc12587c70d46006c8608355064e13ac33b8313105a0dfc2fd86070cca0d5443d839f01ba1a941fc87d48d4719dc1bf90c104a6017c00d84c910f604f401a83dd070e235233bc37f06aa0cb47f590c109d6224c2fd86070cca006c1cf85dd0faa03741ff87508aaf0d543008327064a017c31e824b0aae0bf433b87548077003c351867704ea00ea3d7c90f1efd0d061a0827501a11e5e1bf8d968ea33fac141831104e506161eb81848e430dfc7f18d968d4b17745f9815c888344e401a84408ceb13bc6f245c78b8e1c84208841b1f0d171e7c18dcb082a3e0200dc3550cea006c2e386a4892f4c4c24b401b8cea006c26d81fb04f6256c27046758ea2382c00d84ed00361d4432f867509b91d4600d84db0cca138433ac1ff026a19d2398c6a909311c866e6840d1ba11ab621d80dc8d0f1a1c6d5455d84de1572274ca0f14610b9617286ac86df13a41b7471d8bf20f0a388c8332342038471b451795122c749008b1d1636145c58c46f19c161382343cf190cc7105478e4185893223520c1c3550cbe0e9200dc3550036060c0c290c9092f3f7c19641838306006c1aa8185262630ba0c2c183003613844558e0b0d0d060e00d8355030a060c1cec66306aa09ec24b839d200e0dfa0c2c01b0de2061486446f18cc60d5419385fb200a4c3c33ac3550cea0e7a0c1c32d030630ba352c65f1a4246942fd84eb19820c922e3c3551a42061c2fd83268037289c00d862d0b8e1382342c93d0659171e00d868506aa171c316835504f61a92342c01b06aa1a147f586ab062202f436dc27305051a961a784da8d0b094c125801b0c5a136c05a866f23c115761aa830f0c4e157233ac3270bd2062a334c03f007a37c2274cb4b09d1171e0c3832c8b2f3e9c7d185971e810e1e1c385c7083e10646e045c79b92106c7b444eb8cca2b62180c30109d5155e8138d9b0171126643184991c92371a275cdc91ef610547b740e58c0a0f0a00dc01b09c222ac27585571c1603942dc8b4b1d4624dc545814d163d13ae2ab8e0b01ca22ac94c85b909d646d42c6919f1efd13ae2758bc28aaf382c5c98bcd12960394557814d115613ae2dc90591d4513a682d8b548037006c26b90ba895f0a3c504449b8e4226e200dc9c10cbe438c00d44999c2a10346e0401b8cbe0d541bf8a4100360c9a24bc18319cd1256030911f090700d409e43c799160f0a1c3cf7b1b8e10747b242d585aa0cb21b7cfe916a10d9631d8e08854f43e44b6423f847e142c4b7423f92d614144fc406f992a232c458404b93963cbc37540198d0a01bc00c84cb00960bfc153806f003218b41b780b50032012c03782a714f208fc5518aaf13c61854171849b196908fe5cc863b0c1a3a7c55b8ab10c621e8c3408a97155e0f1c11f42a7854e0b160258aa8854f006403784cb00de012c00c80b5152e2a8c30a910d079208fe26a8a8a824f08c483a406f946e012e025823f00de185c00c80b515e618c43ce8713058a289a025c06f14c202d4093855b15e6185c318879d0e0643543d387190e261ef4025412780de289c11f82a70c2e049c05a86310f3a1c4c00c82c5840204d41ae884f03910a9e03782a7024e298405a8bd30c2e18c43d387190f3a1c4c3528617016a18c43ce87130f361c2c8ef8fb10e6247f2025c6170c621e9c38c879d0e262f4c183900b00960d947d886db07090a9e153806f144d0a9e0938617016a18c43ce8019047e01bc38182a7150a185c05a86310f3a1c4c42742a7824204d456b423f80de22ca093caf300df01bc11f812684b70f2456a423f89960062093c23f024e095e05e80a8847f049c1ae806f0032080409a81c9191a073c11f8db482e30d74860406fa18201bc162812680df049c037801904ae430405a81710929095e860823f80324c64093c23f21ee08fc12d80b517a608c411f812722f602a211fc01900de049c153823f070e298c12b8a66870f18b41b7c4d5025908fe00c81270ab601bc05a8167034a08fa153c2a700de12b412b8bb0866b03b403d42a78caa049c05a8bd3046245ec885423f97a6185c318879d0e063fdc02583070f361c2c38989e506ca293415383350216086c11f836f0255049e0378019092e049c87b80b502ce14d43d286170c621e743d387190e26120c2858505070d049e24c8a5d0932125c00c84d50c2e02d4318879d0ed6049a24cc019092e185c03780b50c621e743818ff70242059c0d284830032185c03780b50c621e743898499109e2a1224cc617016a18c43ce87130aad125e24b8975092e01bc05a801902ce263c85f8482892f25540d2806f016a00640b386550907185c65e910d009e18c43ce877d17d215243cd870b0e261c0c1838ff7046a30b495784eb092e1264241449593ca1e5a1e3c5ab1a5101be85c825f00320f1c30b84d514862b8c56a8af515f216ac03743c7816a006412f861709aa32ec2578aee858b176400c425fa4be2bb20b8c6170c5e1e743b584e8826f479c0074019826e2ab409b82ff026e006405e8aaa803304dc05a81710032171c55740198c5a006424a84c7025a04dc0b880b50de105c609b8019016a05c412f83c7049e169444d8751058a0b6c5578be115950f1e24a8019026e2aa405a86350f3a1dac26383c70e39125609b8a3684bf19a40b8825f15510e262d58be1209a391487885cc84bf)) (q (ReplayFast.packedGroup 6 0x259c48e8c7712d1030e79e8f4d054238fa041c0c304d200ec041868504a60df4860833703050b562068f848493104c2078f82830713843418f0b11aa0f5c0c18f591eba10647a94157851e1962061c03b06f2055c00e802d01a6083c09e80c282af055c3fb824b127a008c16a90c10412132432e88e5080a12643e8420980760b020abc03b218208242a08157064e181c189819d09f21a941bc8183029640420abc20902ae4a6424a803b2182150c4728a910992101c1bc90270f0a150424c8249200a17e427c851721ba1132124c03b1f92087a0abc03b04122a4486084e102ae094c1248325127a0b542fd80232302100c1724157a18208243c284e11e1600ec548902707ae055a104d0c104120cde32e88e501510826104832706260cb4121825100724304270815d064e17ec30386a12022148c4e983b90989082610490c10cba239426492a900760de439f8151128d0c7e37a830b921e3d7a160c019217508262da84e1218200ec10481451e1508261bc818302a240420c1c49f06da113a0abc01921ba060a089c54523ce0f1a061c843013a027c350852f19a21f0203ac4dd09c61884802403b807601d426a801a80eb01d4490803a80eb00ec00d808f218204d4267826280770d5400d803b09d601d40df82fd17b6134c1b185db0b52030c34185cf005a1f9c803811309f2126c02d8fbd0ad1030e1aa929300eb0d5401d860f00ea31343fb83270c0219948d7407586aa00ec27586650036183c0ab824304960c8c0618209026207ec1038cf900ea131c13a827b02be03741a283ed0a8a17d42148525146610c480b92da841300ec00d80c3098e15740544183889a269c2828b70818700ec276815704a200ec09e8113021e0d5406186650a8208220abc3550d560dfc1aa86ab00763fac30384ed0cca0e7c3c28541018713e43ee403b8186223494a80c300760d5419385fb1a42137a01dc0c3111a0dfc00d83550076090c125825304a2030c44683270f8e211418981570bf634841f786050c0e08c4160829902ba155c1e281830b721ebc2dc915b23ca1e743b587130ace0c2c8db847c85830fbc0a390a482af17ec0ab8d2106dd055e2fd86050c0e34841f78231028e42944e0915b0691030e0ab8e0b09be030c6718b5c818700ec0ab801b01860d5461782fd05820844121831f00e90b0604682c10dc9030e0ab8e0b09be055c70580c300b62eba061c01b0076090c1288157218204c419b83410c52382c19182530c1e030c1fc834504ee119c2ac876907de10a2233c3630c1e34f425088df16f22dcc8ae904d13850fe630784bb245242ac5508b5c818716e4061827b0cdd0d061fb8c0d04de160c2aa8fd90b790cde01d81570c520c8c1a08785068612ec3df4157a52a0cdc01d824b0f8e090c0ab825116ba128c1ce87850ced0cde19b801b099a2eba19bd0c116ba00ec1fc81570c5a094412587c704861c5c03a832304a608c430780b508ce337c27b87850a1e12e406883370949119e05a91e50f461a043ce871322b618ec6aa84b918d61e1406883630616119c24189db1165120e2e68fbd1702121c5fd4467816a10ee65e8bbc861702d41858bb70a0e32f45c443f9912600ec86087b90262006c121825111560fc41c384de87e70234142439da2be13e21c3c7170c4a051c615433786c6094c8f28ea90f3a1dac19b8a5507f10dbe05a89c08693263c65e89a482af0d24449803b02ae1ee417d84df1a4217e45ae879701ba1e1421d84fc8693224c01d81570f720bec18fcb5d0d5a14a2168c3992589055e1a4831f02ae0dbc455872105a10dbe26f8349863e224c17d801b07e6037218fc03b02ae006c129827b069108261bf839e82af00ec128848280770d5494292931fd617ec69084df00363fac2fd92851126183c1aa832d0c021814188803b12860c4c1f781572215060e05a8bae82af17ec3038208807700ec17e828680774a1400d8feb11260c4c86089cf0ea217ec690860707e20a4c0a384de8037060c0ab803b00360d5427584cb04d3330404880530659060e300863d00760d547f5832704f63f7c96641578076006c25483550702183c1c3839d065e4a144468c9b061e18a413d82771fbe060c5a983451ac202440ad9281130a090c06980d701be0c7c400829902ae16fc1dd8d5511161d541b785971e823c9c7d38f4f04d21c1a1b7c467081a0dbc5a28f431e5602047a844679e4a3e642338fa08eab3eb47948fa908ce3e921ced0c100760d541ce81ff026a4c644ff439d912624ec011803b06aa125c04882fb0ced0e1e864803b06aa3f7c24b839d065900ee00d803b0eaa0e1c01d90311c16138a1c3c03b070e006c3aaccf906aa13ac06e852720711a8e051809d089a21c21fccbf91d522fea1c3c38700760fe40ff867786fe03422abc0230c0a17ec30391a7098a3e4c3c34387870e00ec63983f98036138c3108d20870f0fe41c3414b82963a5a23ecabf17ea287468c8bfa87f30c8c2fd803b06aa094469084e303fe20dc0e7438780761eb42fd895b1a42138a01dc355070e1804192824b06aa0e1c300832504a600ea172c5dd0fa900ee1aa90c10cca0e1c3008325064e0b9401d83870036430426485570c763fb42fe85f520e619bc2bf888a870f0fe494183f9003618a418790c106aa22343418f0b0c1e11f41c387c487f3) (q (ReplayFast.packedGroup 6 0xec0178083004a00c4129824b0d22094403a8337026a138480285fb064e04c42fb85f902a219840d28183022606ac49d411387ae19840898541202e0f5c39f8379030a3d747ad844d02c2145c20e841f1f0506161eb83790e62184428b4135805e020c012869100ea03966c584e080eb00bc263803b005e1324018825311aa006437a837907ae08247a9403180760de4041802f0c1e009400c86910cc20cb419286070c0217ec1888e9f1896345480286f5026a138401886e50db6061403a80e5040b06dc63d40e5a0a629f495e842509ea03920c2c083005e009401d860f00320de419683250c02312c3308d150bf6401437a81350d2213840188311026204e449d836f014100c630786011d3e181c098803120a6051c292895701ba23d40468286806317ec802813903820814018893b07be002c2208898806300c44db8b04828f414c8e8901714f904d6041802f004a0c942fd90050076006430383bd221103566448544804b0094017803b06f200642dc80d509a60c7a06ac083005e035449d801d19b20364069803b00320de4012840304d204d494c83dd0e7e171c35141358dea0de418540d58076006401780d509a61bd41bc802506150356017860f030a4a6432e80d50cae04d43fb85a6826b020c012802f030a0354307865d0cae4a640118037026a051c12585a68293052464484f681ab061401784d7005e061494c80d50fee0c9c30091ec81ab00bc0c2865d09924a6401d8379004a060c06a8c710e7e19cc8f641619b9e36446ce8dd11b0e042c17c40d5805e061432e80830c02424c3028607099200d40b09299007600941eb8113078e169c0e081b70a820a741eb803b06f2069406a814903cf2dac74b8ec30216079a0c2c0250b7200ec00c8379063d060e134849712f5054641b8029043d051e139897c804b00ec04180251276002c1bc8cdd1eb900960418147004a31cc0178d8b030a00ec0a38c7101061eb41468025005e362c639928f066e006437a84e117d60de429a860f02a209dc1a040c3818613a47c741518ce60a14149818302a2150c8d742938b3a12fa146c2750b062a6c1814147805e00940418147263204d410084c0828f00bc6c580830076051c49d80d9003216f40504147804a00bc6c58147030b0fc42704147852641cc30392d509ee00bc6c5803b00eb00648844025805e020c264803b0c1e009463887ad18e60c9c121825102620a340a3893b1fb2405c04e80d303960c0c0c283f723d2329403a41858c4a25dc172414780620ff41c3407580320612012c02f0996020c01786250622132401d8147127601d406983f704d2009465280190141051e3128607062630ac1fe8146877b255c4e9852312760ee426589f280eb0c44303893b003a027442187d5109500be041803b00ea00ba050c00b014602841bc89030dea39520c2c0a106f2240c40a890d12121bd463b407580ea061421c9004849312bc5e341fd978641645de4075a2160924041807507e20ff426d83fb07fa0fc41de80230062187c2c084dd263204d44ad81fd0f0e09dc647818a849300dc12483ef089e0f04125873c878300d401b824900620fbc41085a70106113c0c284cd076a00ec1bc83c1001e183c26c8da50db60fb43b486370c9d0fb601d85fb064618e48ce83ed202e499427b91ab0861113e1f783b70076006403a905d175d0fbe1e080752216155438e857e8493020c1249299089d09261eb8075007609242aa905d07dd039630380e4889f176427143c187660f04214808d00621ab45ae43c180ea0f040c2905d076600ec124c37922d21cfc12442d589521622124c2d504923e0420c8f8685ab3e2416a8f8c888338fc7c684531f090fbe2bf862509b500be49d802f228501d603a847707de0614802861f0b810fbe38780748293028c1dc893a80eb01d40c28149200a17e43108b5d09ee11e4298436f9fb217020a4c185253201d4041814906de31cc09a86070c0a13641eb83c31a16227a0a4c18507de4a64041807500760de400781490a9a0f7c1da92d510fd10ce0208a92829300ec22087ad064e09440988149089e17e42198277085105262fb85b90c720524465444f8f5a0944121860f078618247ec861f0b75110601d86070bf6181431c83c3029224ea1f7c185253201d404183d7007646940a4893b0b7229fc26e43eda412405c66684f6877f00a40c481ce830b00ec1f74075810601d463985fb030a40141df4185810601d4051893b0766061426d808f08510616041807518e604d498c85d9014624ec1d984cf030a06042ab407580ea020c051893b006e0a6c3cc8c71077f17ec6a88473229a16e203ac083014624ec2398d510c1e01d41f683bf09be10e630f910a87f30fe421c43bf8c1e354404180a3127601d401d83bf07df00645d743ed804600dc05184a521b90efe1df83b307da188431d844080eb0fbc7c98083014624ec1d98d51007601d4214808d005244fa03ac0750b7217ec239914c87df17ec2398d5107de137c80285b90bf645321fcc36d14f50fbe2fd8083014624ec1df803516dd0fb631091d686ab374c7c684151f1108261aa8bb88107020c86084d704110f1e4dd844e86df0944665435587922d9a041c0832182134c1044349807600621a0cf451eba3c547ac843f1ea90cde3c18160861716e4185418392c6) (ReplayFast.packedGroup 6 0x32208ec0e717450326054862d023a05d4888835f0c7e0d94064814302b213820a1c35f0b4a050a0acc20106be0d94064863f22d6056442c84a30a7e13da0bac085017a05c605a80c282b304cc1e6411d817a02a40428025016a030c2d285730b4a047492a8fef099649cc80b8c330a86485c525411d86be169431f8ce313a60d942658543023a050e4708553114e02dc161411d9b72316c0e740bd8152021431685a1025a498c8bc81310cc20f4c1ea855305b6175c40d84791fb2414c8fc84c703ca2f5c4e440858226009404280bd06b2050c2a79181193a1d1431392e7208607f408e809f013a336c8ea411d87a61834420811d1041055e1ac81ff0749050e0a181cd1839050e05e8359016a055c93d815905b60e4c17d8cd70286058606e815b207214940a24159817a07ec8854157817a044c4788025010a055c0ac82db06b22f6c05a814282b30d6414388fd010e15b48ea888502b218fc08690330f0d055e04280b509aa055c67f82db0285055e95180bda182058405e815682c30bf40abc1570b4a0d5c11682bc82af021401284d5027e02d482180a92302334c15186e31ce1051680b87a102e902163168085025a055c16d80b505f6050c67c80dd11e20d8c56d814482b7081c1ac86ca828b33c48874143895a22cc5f08bb0810b02148bd8157017b0b6c05a8a270eae2f842b4408582ae0bc4860811302ae02148218551016a18b4270815b028502168608157010a199410580bd0fba058413c856f040a05148c74161810a044c1418181240a15ba05ec39f0c9a15ca042d0c1010a082c7f7819d02ae0e4c8218551022602d405e81439bea08fa05ec15b2562057c4794085822618b40b080850c9a3fbc05e87dc810b00940a18665073e081404281710fb9081614192230315055e0898e4b02ad07f618a8e28839b091c14d41ab8c1a15b42fe864e82af055c8854185830e0efa0c1d20722ad055e0fd815682eb081c0ba899682af044c31681570c9a0d3c0b0c7dd09c2056e314878b02b61f5a0abc57303f61f740ab80250286044c316817100ae1384105816082e33fbc8b583d910b20ed498b416184fa4afc0c540bd817a15b20abcfef0f161f72089c11302ae28da089c161016a055c08980190c761c1430b86310f363edc30b84ad11662ec41b68c6882c32d740abc11309da00620a8d01f149d051e96b8b688227430408980190b4a18341ab81470fb9044e00c927b21821d5c0a585350226102c00c8025016a15a417f8a270c26430c5f09147209a16ac18385ed1cf21e743d1879b05b60d8c1b983750efa1a043858513184e173495786e301e6117c8d8829f0da630d4223848a8297009487b4113a1821d5c00c8535004a02d431687dd09ca43dc2b482ff144e1f4430990c317c2451c82685ab060e1e743d1879b05b60d8c1b983750efa1a043858513184e11fc2e692af09123a3435c40c38c6a1e8c3408af10186044a0a4c6610cad051e33286568273229c25241318b42409205ec19d231d020e35790b3043900ee0e687868063141c4fb4025807600c428c80248063183c01d80bd06ba009418792812062321c35581390262090c04180310c46051c31d887d093a355427b84bb189d051e012830f017a40c41ae86ab190e04e4041860f250204c4121803109922d72018c623025e494413b90e30c7a137411780310851020e0418bc0825f188c6c240bd828e02f401290c109ae134c0974147817a1324860413784122cb2097c6230c72197426e40bda176020e04189850049020e05e825306924a0432680830ae217dc18787ad00761f748c7837b153a0d0a041c0bd04a60d2461d92810c820c3c3d6860f028e04bc09b8061074645ac2fc88590105051e05e8253069230ec030830f0f5a00ec09e810d251a248a09bcd1d065104d6020886a817b02f43078025061e04dc118824304a2051c02d8629026a444469e90ab13a504d65ae89551762184c09a4147826e08c4012805b17ae10ec5d94137a222009418787ad0d56191c3268137218201cc40d852508e6143209bc0bd0076009402d8257061e1eb409b8c0b160e30142f28c06826f00ec118805b026e18bc65e87a70e32306c60b8a29115a2c3209bc5e31d7104d6317879d0ed632f42b188ed17dd044e5e681fd254d030e0fe91971409029e23688dc8143172c5e54083a62e1f7203accc50bad00be5128208804b0094017835d015100be01d802f1b1600941ae82c0805f05c4012c113004a00bc269803b00322f02018c3bb1fb246ca012c03b010600bc01280190226134c37a803104a6092c3488075066e0de433080a1064e342c182893b07e22c1437485a90b6e09dc473814b0a1e258c499896902ae2472050c025005e044c041803104a2090c19180a1014e06dc2a08d1f094613e2053c2510486029c82984a30a4a23d406e832107e50286041860f005e009401d83790062092c03a8113026204d40e0801909a61bd45f5825104a61504061827b0ce6174c05090cd07620f7a050c0310646020c09880750852098405040c38186176c0058872814300ec041802f0c1e006426986f506f210a433983f10eda028449d4135828e414c09b8c4a822700bc04180250062094c125869100ea094409a84e1200a05442fc85fb0bee0f5c193811302921fbc49d83c3040a072c27a90528227))))) (q (q (q (ReplayFast.packedGroup 6 0x90e0a38018847f009432a42278442009412e421983ca493210bc36311f908360cf91d31f7d07362298fc70f21067e22d84450e8505862068db2819703cc065902a802b422c83384ab08d20054783414f808601ec55980e91dad00ee15b803a8277107c2098dcc81832d0c0a28b1c817f101c20280d7109102a6493813b1082317a050c1df2341004e05080a90de2102c47b88cf002602fc02d80c1017a09ec0fd87b481833c841978285050637241548f370d5e41c43448e53137a38ea054c0a11c1609bc0608277017a02a2060c0a11c160304145813f04e2137c11f813989d604e2060c0a11c160a2c05f805b1ce2137c332814f00b609bc37180bd04ea2fac06087d8817f382c054c24311ed028647b8665041a028447b86f1039a023411380dd017e0bc40b082270de223dc05081cd011a037405f827b05e2382c4e880a905b6023406e845900ee102c197897918fa397c7b08e6d1ce237c411e821901ce085c31383f5199e44847348e610fce067c3ed8c250a3639ba10bc4271cce157c60440bf88b20d8c29a8e0b081607ec05f805b1ce214e47de85a91afe0fd484140bf870225e472f8e631cda0b2407980bf053a0b9c37f86d30fc639c205fce631cda03cc72f8381065e445c6f8827f017e2fac10b8e61010219aa113c1cd014223dc33286f11c1623c45ef822705fa0a3419f92b904e60a64019815e844f021c3328bdf067e057c019825d04fd073605088f71c16089c1b1826b05e20e4c1c788f9052208fc81c82590a1e11e423a86a1210625845eb805b1d5218bc0e6891e85231bc447b80a1044e09ac47c838f07260bf417882db1c160a4402d8e711a9214e433d86e317c22ddc530429188b2102c4bc8c7d1cbe36247368e57047a0a44902886912c2189c8e4429198fa4ae419e815f0f06393c6678e5d012e07447308041059e20ca135c0a10509089e3328e0b11e20cfc5ef92b9044e0bf41358273051b25e46a485390cf61b8c5bb90f684e73994727834b1cc109ae1548282844f19945ef8273067d028647b86650de20284106c13f1336053e7168160814309ac29a8e0b08160e04050808d04f209dc0fd80dd08b202fc0548978817f398c7368e7101e6172c3f1874f0dfa0bbc176829d05323982050c0bf244609bc13585351c160e0419780a100b608341c98e711b923a847bd86a11dc60414076814e841b07ec3af40a1a44602841c986a112c102860fd89791cda02840b985db0b820a1c94e87de814325e473180a11ce102fe478826f017e016c3af40bf8cca2f7c478820d1c1625e46c4822704ea39c472e80410a6a102c47c8e6d08b203b43f88d650d261b4c05f84911be217142248e7308e639aa113c0671cca19945ef820d0a6a102c0688e6301ba15047368459044e39bc73081e3013217c4738423d8bf208f213ec479052d07364af81cd124909ce13e815f0066007c12e42699e3211a478f426180b63ef2129c62904a5004e3068627134209bc2a78fc10026307a122c6230c72191469587450c7a153c305826f1aea3b041d8824484b340cc01581c884af09bc19f920d10da4ca2129c3170c550946906915684974ae41ce4243a176442411fc1fb19e223e211ac63b04de08d495c839d0c46182c11ec6030c0e307a11ac26f23f508be32a8237006108b62bd828284270c3c3d88c3a80bf017c12e41758e061c4c0ac4147804a02d40a341598dd63884918414782b22ec4116817504260564861879b0e161e74389829d070208bc2568a370a0e051c1b68d730f8508be861879b0e163edc3d186810f3a1c4c3098aa706124abc25688a907120db43e192d6845b056432a4175845a05660ac899b0211056608490390a1e05d408483a120aa05620bac2fb02ea04e2109ccbf042608b632a91df006300c45004213904e04220acc15914cd042601280b5021107f6093804a8213012c11880a7a0ea43da025c109004a15a405381fd00b602a487b90b921861e9c38c879d0e261c0c025899e814f009487b81fd0152016c85c91df0a16289c2b487e50fd2184c840836703da0a447548fbd0cfe075c2d580a683fb02a400c40ab815610bc72140a9a18202a4084c1130f4902a6084805b250a07f41788e4b015107f610990f6821307f4089878f0211084e8ef82a68213044c10987a5004a43dc83a823504760bfc5138617060e15243188e950fba44343ce87a30f3613943be87950d021c2c5f48109075a4abc33887411e8e16ac2b4421383fa1d5a102c2fb0fe603720fec0b502e60bf40fe821325f907f601281130ad21e9430981fd0409087e332895c843b342c4d9420b9582333a104c0f1102d068e0d18162840b1b8c4f18e9521ed07f656490f6839b179c3ce417599f233c406e41718b5625c20acd1df141505161e48b2e82870b348f74139828a056a089c0bd113602160898085017a45ec725826f050603f418140c390b2286a05ec0bd018602a41af80850c5a04e43338142827302f40548159018608f41c5825881870214061917902e1030e04280b5018602f40ac83d50152498c93686050bee2d74306863f012604e20acc62d017a021405a80a9025a199c061835f02870d945ae40c9816e495a05ec175208202a40ba835f0b4a02f406485b9004a0f540a191d525ce06ac453863f169a1084213853f0ec611ec179414389aa) (ReplayFast.packedGroup 6 0x214005805b175e01bc0cd895480df021402d8baf18de12b45ae80310b1a442c0379168810b009432a803104be00840428baf18de12b4171809312aa179c38f838506ce2ec2049c0250caa02145d78b5d0126066e122910a810b008414e862d010900c6010829d006218b401286550452016c042c19b23be1e744aa8703254a0212114c0250caa008414e8031028e28dc4aa8217a54202120f4c28f032500c611f8031175e0c248608b5d0c761c14010865f095a2ec4459828f03260db48718a36806300c44aa41938b560d342cd87090bc61eec6344031975e382c51b8307006203261b68bb0806322cc0108237051e2322010c02100620324455910a819300945d780c900b6066c3ce87130e0643041ac8655061244b41188293175e032402d819b0f3a1c0c32a912d04620bc4089895517621e6c7db90c106b212b4459861318d2085c0f440c9828e064a010c021006203240cd879d04be2ebc860835f17620d9c0f681e502ea08fa0cdc635175d03265d780c904bd064e12789548193016c51b8333176100860108030810f1ecc0f2817480df1364266823480cb021c032402196ba099c885861f0042452c6de8a6e804301bc01290c1004247e4064860726360c6427b822904e50326860806f004247e4049861f0c16064c064824d18c903260c990c100de0084049889b0c3e009431d860b116625542568a370caa2ec42a4861b060e16ac0648609094a124c05b87950d820aec3c687b30efe0b6c2e891990ca647ac29b844715cd03268fc861f06be08b44654021804203240c9c24113890326049861f06be182c0648555231e066c01c8193045b02dc7b382c281930d7c31d8609094a13cc05b824d1bd2439469182bb019236ea010c093004a008431f83188043181430f8021048208a43ac858104fa2a6c179853105020fdc268809080df12b403789551136442a037c8b30c164304116863f04820934118863b0126128c0c98257060a01bc8854257804a19543b8858d2216472c8b4422d86f6442c137822d04ad099e01890c118ba18ec5ae42638c3e1894270411f9522005c4e6811e83ff22543c441f5804a29820efc18724e504ce04c89be811f0bc404783590309023e1338301011d027e2e28c910b261ce40a386c30b29023e099809f03fe0bf46d48ee1011e2cac77185c525aa3b92099c09f03be04cc1338dc28267077c099809b03fe0bec17e808f04f209ec59581f50546098c7aa8f6d1e323c140ea845b01e21d4a151cfd70ba907d60fa826788ea335447c426388ea23c428041f59eda3dbc2e28f7083bf04cc04f8167034a0bf41c092d52586077c39b87390d6e40ec133903703aa074c1318dbe83bf0bf409992d5075e027c0b381a507024b0c39b87390d6e40ec0fa8267206e074c13181df1b1d098e0478b2b04c6060475142679b8e3df413c827b1e3a359c78441f582ce0cbc0fa90371b8e3df413c875b1e3907d619780cd03a6099c0fa808f04f22cac7918f1d04c7171415141f59b1e0cec6d541df8976098a099c09f057a0bec17e8dc51ee6023c5958f77001617143f38f78813f0af40ff8167034a0bec1c0807702660b048b7868f0d6e077c0f881d503a207d47628f57013e27343f384751ef212ec7b582d704c60cec78d41f582ce07fc160916f0d1e1adc1c081a503be07d429a81f103aa1a2438d907120ce04cc17882c924fa12a429684e50a0e37ca164c53500ee12ec131832f0a6211d47aa833b20863c643578f3283bf07fc15e8edf02ce07fc160916f0d16432c0d281df195e0b24168847911f2027470942d183fe3b92164c1a502ce07fc160916f0d16432c0ef8caf05923b747098475013a23e2164c16722de1a2483381ff075e2174771426391fe098a0efc1ff1dc104ce03b81ff05e20bec0c5813303be03a407080ed212a386a0efc1ff00ee062c15e8167034a0bec8b786890d16419c86582c903be027c0de88f90fce0b6423a8edf05a232bc77042d19c2e0ebc42e8e1c83bf0b240ef816722de1a2c8658689057a07fc0d282f105a2175417382ef05da0b92177ceb7195e380a176c2d900ce07645ea82d320863b646578e1085cf07fc76f42d183fe01dc0c5813305e20bec84a42c982ce45bc34786b7034a0e040f886e703a239ec0b3916f0d1e1adc0d283810dce1a2c865868920ce07fc03b818b057a0bec04f81bd11f21f9c23a8e9b059238046fe83af10ba37fa164c03d015e112474e41df82ce45bc34786b70d16432c344906700ee07fc0c582bd034a0bec1c088f10a0211d423c82c9134606f40ef86e703aa37ec7528caf1d4d077e16c82d103be3a1c172ce89195e37e2168cee91dce0ebc42e8eea85930bec47881ff0a0211e423a845902ce45bc34786b70d16432c344906700ee062c15e81a5070207c416481bd05b20b4477492c31dcd0b6677a8e1f007a32ac77b42d180ce0b646ea8bd51c310b2617d81ff06b20e7c03b818b02660bc416442cf8b8a1232164d09505a10b0607480ed1dc10af6051847111f10a9e272852c85470604750429785162f4a127c24f02250a4e5ed8c9905ed0a4602d8ac8851b17442238598851708c40894283816a2f82139c43d08e60f8a138c1051de509ae334807a84b3028c2d0866107c2175c23988f4842701b404d846321ad073e10992728397073c0e5810f256d)) (q (ReplayFast.packedGroup 6 0x18c78c800319ea33dc14a80fb1daa3c7422e824d01be46ac8e8853509ca122c3a4906f18c6432c12f8df31cb6001478d8e5f09ea043c0c3802b1d7a26a40cc4295884e015c25c84b10ed20f6c30441b5844238940318f191b5606d478e845d049a037c14a8e52857312a441f4295807a1a2c34990cb0da602bc140c509091506d600182211c4a3c742248f1b08a6454478b40c99c4a36ac78e845d049a037c0f280c900fa1b443a581b51e2e0a0424580e308920a4e75e8e591e350a0629e8f1c84bf037c72d80af1be6097a0dac1b50dd90886001824d01ea03dc6d58ed500fa45c478e800300c63c6407a8dab01ee3b54112845d049a037c06b86930da6088424885350a61089625484bb0cf23a3a110c0f91e26066e09a8f1c82030d8c1c1856101a2214a03eced5033636aa031c06300df01f4712406381ae000c79090231e2e12dc1268f1d01be114c0808f1301fe03f46d5806304123c8c03792b31e361afc2e185be84131184167406f9e2e3c742298003049a037c67a8cf70eda306478d845b091614d48d540639daa1d2c3a4868d2196018c03741018006408c78b8f1d08a6029467b8cf501ae3c8425b824d05b6172c11084251b56040410485410a561b742308f1b1e464acc278876c844332246c98b2b0af2176a104c24d1e3a037c7908e530b96328a001c00301273c7478f853b1daa03ec07f828480073c7c0018f1900fa38940498ed501f604760e7811d1e35073e07d8dab007a3c7422f824d1aca3c7406b845322563c5a049c09500da3c7422f824d01be075c049820921ae03246d580fd026a3c4a049c0931e3a117c12681cd1b5603f478982c71e220a043a58749219e318c86581cf1e360ebc224927d195210d42558ebd09ca40cc74741cf9e3a073c76690691df1073e229899307663c5a0e6cf1d08be093406f80c90e96115424540c980ee07941268f1d01a633d467b90cf0d1a110c0b38db702de00c472f810d005612a431484b5107e0f9478b83a700c220440e740939e3a117c12680df1e46032478980ff01fa3b546d581cd1e361124049848a839b3c8c0648f1301fa36ac07f8ed500da093478e8221039a1aec049c0930e9507360648f1301fe3b540eb80fd1b563c7422f824d01be035c2d781cd1e2e024c3b0851f09ca356a049c24d219e1a342358835088612a4747816702de024a110ced51e46025478e824d0412171479040c9812a01b478e845f049a037c06b8cf519ee0b342e4829504121d2c3a487471daa1a348658725112a1d9c07d803903c23c5475e8dab023a3a3c01e84431e360454064816708a6057495c8f17067a4b7c11288ba826b172c790407d81f203d414240399b5604d477c40039e3e000c01c8f1b077201f471280f9044101f678f800300723c6c1dc807d1b5603f4110cf13059a264c791407d819a3c7422f824d01be088478980ff1daa01f472f816f036217fc2214221849a0a043a5808d8d1a394a03ec0391e36033478e845f049a037c06b80630d121a4c3ae86d30916114c7f6808d1e2d018e03b824d00c6110a01ccf1d08be093403e874b0e921a3463190cb00723c4c07c80ff01fa389476a8dab0892396c2218e5f00c7059c6db84bd005500e61268f1d19ea33dc16682c71e463c441498e2508923b3477c822105723c5c0318e531b5603ec01c806f1da90ae67df888f09ca13bc0d290571d7900e606b80d30762108c01c84031fc215d490542939e223c7407a8dab1e421fc477c8257855e2faa03ec24d1e3a037c24584491c4a03e412b8f1280073c7478f845f049a01f471280f501f203dc78982571b56019c76a8f1d08be093406f874700061d9c0b38db71d7a12f495c400380ce1d2c3a3868d0a8e000c03d4281849a095c78e407d9e3a3c7c22f824d01be035c04a807d1d1e01a40f0872523621d1c36b848b08a6112478b8f1b1fda0236272851d09522e1a03ecf1d1e3e117c12680df01ae034c0468ed501f620ac6d58f13007a01f434982738da6095e3f18f20823b36ac01e8f1d08be093497f408d812a3c7478f845f049a095c25482730a8e019c0008dab01fa3c4c0468f1b023a0a74152827d85423be45f58f10811b019c6d5808d0d5109ce1268f1d01be035c3a3848b08a62e1c78b42579e3e075c04a8f1d08be093406f82730e4a1ae43a384e50916112412b4273849a019c6d5808d097a21e2133c0691d1d097e72f810f1e3509362058f1d01ae034c67a8cf704823c8420f84191b563c5c07e80f501f6015c1d88b8720463c4c7128ed5080612a425e84b31e3e172c29d81d71d1e01a412f82cd1e4615d4458824c84bf3c7422f809501be19f435c844909ca095e7f68f1a849b0b2c122c37f1e29090678e8f19047f104c79042359d7a1ff4747422f83023a3a116c4490453316478d4217883a3c82087c1a503523af40878f348337059c6db816f0976024a064c80d015d024e0158e5e810b12ec747406f9cb6397a018ced51b5636dc0b785b51cbd00860378a37004a1954010803104be02144aa90db0e0241f4381871f0e163edc14e822f060e2ec41b582b91ffe33947f8924d1ff240a416e82e103ae4242042c0250caa01bc51b8021053a021410b8bae810b0084018825f00de28dc064808505c612b416d865b07c10216018825f00de28dc01083850e3e1c4c75888b280df) (q (ReplayFast.packedGroup 6 0x3478f806f1daa075c78e853b0006037c25381f30706059c78a8339006100060068f1f00de3b5478e853b08be093406f8095026a122c3a487470e9a432c35b8005094e02bc0008047007a151c77c8dab04f63c4c16e80b2800b022472f806f1daa018c0d281a90009022678e800d1e3e01bc76a853b08be093406f80450362022c78b8089238202ba044c0631e3a035c224808880df000c06b87ff01fe389478981b500de1a6406b87ff1c4a03ec6d580631e3a1de46118f170113356c78d406f80de397c06b87ff1c4a03ec6d5800d1e3e000c12690cf0d1a110c0b58e8f022e217c05084a91e32024c93e808880df018c0068f1f1d923af40ee800301ae1ffc712809501f636ac01e80ff1e263c740068f1f08be093438882c702f5018e00680030c0e139427c8063034a2a64001406380de018a050c117097a217a037c00d0125018e0318ed501f601bc712800d023a3c7a044c1cf1e35018e0378e251e3a003478f845f0006093406f81e50a76075c0448f1500c63a3c0458f17014214743b086d721461b5489981f31cbe077c6db40a1801a3c7c06b84a909562e1c78c408b88a647044474089801a3c7c0eb8f1d0a7607940378e250006037c04481f3094e059c1c18f1301fa36ac6db811702be12f40e68f188113003478f81d71e3a14ec22f824d0d9a1b543ae86d30a3e1aec32885c315363c8a037cf1d001a3c7c22f8003049a037c07a80f901ee36ac7898ed500ce14ec0eb802700c63c5406883830596129c366875d020222543b3851d10c23af425484d52571018e08b81d70bd20ce4254815d0a3a059c36b86d503e5009e78e800d1e3e03dc76a853b01ea037c7478db71b421b44346813c801b000c1268f1d01be00341018ed502ca022478b80271b56082c0a780430d121a2c347818f21961adc0318ebd00de223c87e81f31c4a14d407c91411e2613941c181991e2a042c087406f811601ba031c0891e2e09341018027041636ac0a786890e3602840018f1d0236068479a80628117022478b824d0406009c1058dab029e1a2438d80a11daa000c78e81a901923af478d811b034213947df40278142080c76a800301ea38940ea80891e2e3c7407a8e250142000c00682031daa05944478695031e009c2f48a9923a23a3c41d8ebc804f3c7407a8e2501123c5c447869b0d6e03f478980a1000600341018ed502ca18142fd824d01be33d467b8f1501a2088c1c1808b131a07c401381831d1e05344bf40a181123c5c1018ed5049a3c740d280a11d7a02b407e80f51e2638940248453111e1a7c36981911e460a8c78a80d107060b2c42a8ad30b0e1174088c4251e3102b60508ebd034a022478b8003001a080c76a8165049a3c7406f8dab0416053c02186ed0d121a3c87e8e25031e1adc07c81f31e2614d41c191411e2a13942f4819902163a3a050c1a501123c5c78e80a11b56082c376806e814306940448f17000600341018ed502ca18142fd824d1e3a037c67a8cf701fa03d47898e250092114c44781610d361a7434f86b70dfa1b4c0c88f2305463c541c182cb03ee07c417581670902009c13381948113000c00682031daa05941268f1d01be02846d580fd01ea3c4c71280952046109c78c806d08ba088404481df1cbe071c0228161015a1a5408087251e2a0b342ea8f228113080c76a80a11b5603d47128221084e03f40068003049a088c2f48e8f0222022448942239e263b5478a80d1130d088600181a503ab06a454c8ebc82cb07540e98f15021f17a474740c98362043a050c00300ee080c76a90231e32032407c8f1300ce059474781d31e3a117406f820b01421a34488817b86e23c420b2c0770416019c1018ed5001a000c1268f1d01be17a408b81651e2a0c540bd8e5f007e408c03d8f190d12117406480f911023c4c78d809b0ac105ee001800d022e05ec0af420b8406003400186050bf633d467b8167004e36da101c00d01ae33320dac29d054a0a8477c8f1104460a62031c4e500c5058600185fb0c0e33d414e82a102c1018e7df8f1a801b06d400684b71e3100360068f1701ea38940248f1d08a612a441f873318c6432c03141b58952003478b8f1d1b5612dc78c80430655003678e800d08ba408c78c416184163c4209ecdab014309348b8400d8952000c78e80a1096e12ec78c8e8f022200346d581611a0e3b547ed8e471d7a2a64101837a801b044478c8003049a037c06b80fd01f63c4c76a81d3001a0b341638f231e2208ac14c837b197e16f2088c003022203ec1128ed48223059c0018dab00fa05ac72f811100c204f40a08203061e0dda050cf1501a6035c1108ed5103a3c4c16581b51c4a03ec6d5803d012a093406f84bb01423a3a110cf150952000c12680df03aa08846d580fd1e260b2c25b84bb1e323a3c006822582d2397c0efc0250222077a110c1611e3906d678e80f501ee36ac76a8161896e089478c413588aa3c72087c10f1cbd018e07a8e2501f63b5472d8e5f01be02bc12f81a503521394002cd111d79000e0018f1d01be018c78c82211c4a06d407e80fb1e263b540028f1708a6012479085cb02c21d2c3a490cf18c6432c41f825f095213948e84005836a08847128f1d00ae109c11681b501fa3c4c1108e251e3a018c78c845d049a037c0028ef91d9a1a7c3698135091900160da82211c4a) (ReplayFast.packedGroup 6 0x144205804900623a3c0218f171e4201bc29a85410a863c7c32784ab107e433c3a587e319063c4a037c1670002003476a82150093000c028800d1daa007467a8cf70076320c1cb403b9e423b5478c845d00da3c4c0dc8ebd012e07140e085cb00760e5478a81db0596032a01dc27f19ea33dc01d4031801a3b5400181671ac2102c02881b91d7a071400e8f1908ba01b40008cf519ee3bec02181eb0a82150c78b8f2102c63c7c32783a900b607740378089056a174c181401d8006059c00e84251ac10076001800d1daa007405d8e5e803b36ac00e8f17083603b40068ed502ce05ac74784bd10be4ae401a8ebd1e4200c43d492b3105e3c7c78d8f2309de11147df91d3041100c60b3800d1daa36ac0b58e8f097a007478b8031000602741fa8033903a0a12018d2b91d7a33d40b18cf7047a106c35486f9163e3c6c23a8f1f09fe13bc59d851504190076001800d1daa059c67a8cf7076202ec72f816b1d1e12f4210902302c64ae411e8a130d523ff478f8ebd09fe3c8c78d84ef1e42016c20f85c516724014595400380063c5c018801d00663a3c0068ed502ce000467a8cf7008636ac0b58e5f19863c54046820f1b76036c0e185431d7a0124327408d8002059c0068ed500063c5c018801d00663a3c0218dab02d6397c661808d11e2009a046c031001a3b541cc801d1d1e33d4000816700063c5c01980431b5605ac72f8cc31e2a33dc10881b71f863af4024c34b1e220ab48214033867e00348318ed4803b000c78b8031006602846d5808d00921a1c0068ed51c4a059c0af802d0126058c0008f2100b6007478d80ad1e46160c2e28b4918de2d1a050c00d0d4e3b52046c40b0092003476a80331c4a059c018815f005a024c0b180011e42016c00e8f1b015a160c5e084d3018e094200ec449003901260068ed5006605dc72f8e2502ce4ae475e81ad02be040c0018f170842130c3548f1f05f23c6a019c0490062003476a816724b63af40ae80331986023478a4049895200c40018f171c4a003476a81670c52094c0248e5f008a02a40d28f2100b6028406384c9097a02bc3ac8bc0814338940018f170062012405481a51cbe011412984a9001a3b540b38347062a0284057cf211e32104c7068f1b10b2015c6588daa815b11cc4e640a984a6003476a81670002083c1c98f15068e067418a8ebd011b0d2c14d8f1080ab36ac01e8061095233dc1da83b707660ec47498f1b1e321a1c8768b848093000c78b8167004a0434939403180063c5c0068ed50d4e0a1200ec03d0fd61a2c86580e7015e35940d285350421000e001801188323c82001ce2508a60124008801d000600c40518f1b07560f2a018cdab08a601240068ed5012621bc6b2868b219614244474003802236ac71286c7000500760088dab1e26389404684530d321cd4766829d04f900467128031003a015477c8f210abe02a4008811081533c842af84530092003476a8167000247a404980a90e5a0f42054c45301ce003476a81670d321d2c447848b034a14d4972409590be3a3a018c00d1daa3c8400581670002024401880931c4a09ec77c8453012a1cb47d783a90221025622980e70d321d2c140888e8127118422f8f23112e3c7a018cf21004a3894229804901ce003476a816700023c4c13f85cb00623af4049848d0e92432c44780b1034a0a741508211041e3c443328227206a0f8433d8e5e8127117422d845f1e323c6c6a98f1e8063172c22980e702ce00040188829091a3c6c22f804791d23c7a018c7492196223c0d281ad027e397a006c167000200346d580311d1e05a472f842d0086014c78c8f171e3a0ea4206802501e2245475e80931c4a06a4023409380623a3c0b381691cbe00346d580530002010c78b8f1d085a3c641d4840d004a245475e810b012e11740e98069009f3c840009095009e3c84789827f0b96032c1578a14809f09ec6638ef91e22013c2af821b079d022604b8f211e2609fc2e580cb058e095c788404788a636c2018cf2102ce00c40068dab1e3a03c495c84a9000235ac02187f51e323c5c78f8269081e20fc29d90cf0e961f8c35d848b1e2617142228f2310ca3c6a018c00d1b56059c000803100863c5c023802d003e024420584251e3a3c8478c83a900c601f600087ab00b61f9c037cf191e4632442e2882280c70004023801f0122109478c8f1d08ba03c420580431e2e3af472f81a703ca3c7c29d808b1c4a303c20440478002010c78b8ebd1cbe069c8ac8f1f008e102c2128f1d04d203c429d808b1c4a01440af81eb0041011e72f8001008633047908ef922b23c5c2af815f009a12a425e8f1904d20ea420786b51251010e213805712fa09ec8f44031801a36ac0b3810d004a4ada006c1e502ce01dc0b78db71cbe0434436800c804f009409f400d80ee079403e82691e3205bc72f8db7021a03a40b3815f095200949398f1718ae010c55e8928800b00940a040038d26394a000c0d3000617ec0378ed50002389407a8dab000a0694006816702de00c472f830f00b202a2006c0011c4a03d46d5806701f23c4c0068f1f00de3b540eb8f1d0a76018c22f8003049a037c8b886890d1e1a4c35b86d3194207e435d8ebd05be1d9a002c0011c4a03e4789800d1e3e01bc76a8f1d0a76117c126800504e61b52002c0011c4a009c07c8f1301ea)))) (q (q (ReplayFast.packedGroup 6 0x1472f8e511d7a025c083804f03ba076478f807d1d1d01360008051000a397c78b804d000641e472881a51d7a041c095406f80923c5c00180850d122acc6d5818900dd021625480491e2e419c845883f1e3212dc0448f1e80df12a400b8e2500923c5c0028e5f000601446b0840b084a3c6403683a908ba394475e8097020e02340278e8f03ba12ec78f401780923c5c00b84a9010a06240378f191e3a010c0738453107e117420681a5219e1d2c2bb92e480df11bc0028e5f008606b40378ebc810b005c05280491e2e000c6d580e1010a12dc78f80891fb61a3c05640859b5612a40248f17000a397c0018f1918ae09ac3449067211624a4067826924a6021200bc0051cbe005c75e81ad0085005e0588e8f10a23c7c0028e5f020a012478b800300023c740458f1908de005a045c40d08ba3c1c25586bd22aa24a2024c0051cbe000c0578e250092022c78c8f1d0086039c0d881ad1daa3af43538dab0d0e09ac34480b11d1e00544288f1e8163045442f40af876601741ef80010862091c440912b00ba000483c847123f22d32054c1a516d90116394807a80873c7407380051cbe011400180431b5602a478d8775195d02a60218dab015e3c740028e5f008a000c024808b0d0e02a2021c0af1e3a001472f80030002015c21386a700863b540c08e8f0452074c224853d0d9d02be78e80051cbe01140018f170dda223c6d58699219e1ac409580051cbe04140838e8f1d7a06046b592b905723c62054c4550151022e21086a88113001472f8003095212f49848e8e809312a40018049081610842138f191b563c74221845d011501268508f1d011201246d5408981123c6422e84a90006001472f804501ce01ec045c68920ce0fa2024c3b3009102261d9840b00921a1a037c001002d018625484ab00aa4ae474740599d1e04147834055895608ba024c05707b1007600e83b10092015c21183d8809300741d885351e3a001472f80031b5600fc076842108021164790841f0d660122029c44907b2017471240498016000424885c500630afc791401d9e2e14d478e801d0a8600c46d584250312138447280be8063000c01390a11e35007678e8ed501e2001472f8f17009a14d4001801d1e3e075c0188dab084a1aa478d84450d9e38946b081811d1e2a3401ec1a5081100c60788535000a397c00180011566009c3478f1b0d6e1aa40f984d309aa06940d8894d1c4a42f4025401d9e2e14d478e800308ea007474780311b56009c78d92f109a613544a687ab00b63c82018c42503021be2013cab32312067a00ec4751e3a3b5407880051cbe3c5c0268001151a069c67680dc800b00f4013800510ce3c5a002cf1d004e00f4002801d1b5600c422f845b1e3e4bc478d403d800a00746d58f19004e3c74343845d00623c5c0768005004214d4001800116da349c71283b308863c6c3498449108d009e010800509aa009a018c005004214d4001806f156646243a1401d830e009a002c0210a6a000c00081a5007a389402c81c1037a3b5475e809703a200c478b8f1d01e207cc368868d156636ac216801d000a3c64747806d0752117408580888063000402480311b55012601e8e2503823b540de8ebd03a2008429a8003034a3c7407881f30da21a348b88f1d083e3c8201ec021034a14d40248f17011636ac01e8ed51e3a014c20588670d0d014e07080030886014c3478f1f0d6e07ba01ec08b00923c5c03081a5004206dc75e803d1d1e17740bb8f1d00aa321201ecdab0a6a3c7479081d9007a0384001841f0152110c22486890d263c6c0c786d3258e13946ad8cfb08b23c8c2e284908117012478b80010061012602480e71e3901260d280210a6a0004057842d00923c7478c840b08ba022a057c1a5000636ac3768f1c815b42a479040a98886038436f405381e2000c221868b0d1e432c35b8caf01c60a4a002c10d00a605e400240a19b56000c3bb409380161174000874b0426037423c8f23041204cc16684491e223c4c6638e24811b245c41f408981e2022c0278e2480df000422985211c4901260c3911880731684869865b08f2239440d4031830e010a00ec001081a106c78c842d1b550036001852d12a23c7a001c0031e39001e012801302c5000e0038003001a3b546bb81670002001c0068ed50062083c02480c5019a19941c08cf719ea000c204801d1e320a7469c82b7056a3c4c8ba80388093001c001800d1daa35dc67b8cf50002059c0068ed50006001c01884091b5603b43328381003a3c6422e806d056e34e477c82b1056a0122018c007001a3b540b380010421001e00e8f1908ba01b4001800d1daa059c0008cf7038206e472f8ebd006236ac343816b007e3a3c0038215011201bc78b83a9007e071416a809d02ce058c0d180128113003476a816703ba3c7c40484bb0232092c296406f870236ac076809719ea33dc0378391072e3c5478982cb106501be02e80010eca3be42188c8305620126789902d1e21001e001800d1daa00c46d580ed03723af40e2801d1e321174036800119ea33dc2a085431e3e193c0ee80071e2e01743b28c83212a00e478982b10d1a244478840078006003476a81b91d7a070472f80311b5600fc00e8687020e025c78c83a901da117400385de8063000c0068ed5038a007478c845d02ce000467a8cf71ac2) (ReplayFast.packedGroup 6 0x442200acd61039500461aa813b1f0e105c6e8400d89a60082003c03700460972002c36704c1000e1b58cfc80030014205800d1b56001c00a8f1b000600042108f1d1e423c5c0768ab3088a002c34986d3041200c2002c00d1b56004478b8217003a3c7c00b80051cbe00346d5803f000e000c03f8088803b005c25b8006802f3c7400a8f1b00223c5c0068dab0006106c55980270d121a2c29a871b00c63efc2888f1e8023001c1d880170952100423a8f1f1e3a284c0068dab00223b5400a8f1b000633d467b801d02fe4ae40b1823d1d7a13fc2778f21083e24e200ec00708ea3c7c0068dab1e3a03b47918459000a397c01f80151e36026c0018e8f03c2007478982cd22cd007600384751e3e3a3c0f0800d1b5603b4791806700223b5400a8f1b0136001472f8003003a1a24346908b109a09c478a832f198500760068dab01da001472f803f000601e200bcf1d1e4200346d58007083e2c7c00b84bd1d1d005e001800d1b563c8420f80051cbe00fc076807b0d12422c005800700223b5492981e11e3e11d4019400d800e004476a8015000610940c486a71ac2113449f4007800e3c6400a8f1b000a397c0018f1d048249f48aa8693001a36ac01f8334801b00340d280431c4a004476a8241002a3c6c0038f1924fa1ccc82286a70099003600380171e32004476a80151e36001472f80031e3a00347e68dab0d0e00fc0768044801b3c740038f19002a3c6c29a800d081238940738449047e4c0a006cf1d002a3c6c78c84631b561a1c0088ed5002a3c6c0028e5f000600fc076802700f63c5c34986d30916112473f8e24800f003425480111daa005c002800119ee217c0bf802d0232045c003811e801b12a40088ed5002e005478d80051cbe000c0d2801d1b5600fc42f817f00a202c408c8ebd001a150478f8f1d0d0e077427780ed12c900361ce800c803b12a40088ed5002e0054002800119ea33dc0be81632572057c11e8c871d7a00b400f809100263bec26984fd00223b5400a8f1b0006150478f8f2109de016c4ac4017802a3c6c78c83af08c6004476a800119ee3a3c00b801d095212ac78f81890a820e6c10a81a5007a02746b0840b004a004c78e8f210076027c44b8f22807b010c712401d802a3c6c78c8e8f003a0ebc23183ea803b001472f80030e6e3f6c0a99301065e091200bcdab1e32198c0028e5f007e005478d8f1900063c74076807b0d12419c9614011800a397c0018001002e075c78e804701e214ec71280111e2e2db40d281f30da2428c01e8f19003a016201ecf1d00223c5c01e8049002a3c6c1d88052807b011c7128049007a01a40338e8f00ba36aa01ec0171e3a14ec07880151e3611940eb809b000a397c001803d036620e201ec0111e2e012401e8e8f009e007402b8f23059a0154789401d8092011c7128f19003a1a1c02ec1811ac1007600a8f1b075e1a348678f1d01e2001472f800307ca00749208daa80af0ec425e8a12809f011c71280111e2e017404e80171e3a14ec07881d70a1e005478d80051cbe000c00086d10e9607cc0fc8fcf034a069c16f80b91d7a3c4c15582b3022a41dc0618d6d09ed00f600b8f1d0a7603c40eb80051cbe000c0278f1300aa3c8c01e90a30da23cfa01ec0051cbe04140088f170092005c001803c80ab011c71280111e2e01741698056809f001472f810500223c5c02480171e3a14ec07880151e3611940eb809b0006050c791819b091e1d2c851803da2663c1c25481251e3100460238e25002e3c7429d80151e3611940eb8003088a009c6d5801101e2122c3a686b7007a07ca024c0171e3a14ec00a8f1b0006013c78c80491e2e009c2128daa809f102c02780491e2d013e00a8f1b075e005c78e853b01e211940018445004e122c6d5874b003a433c1f240498816011c71280171e3a14ec07881d70006000421380a10da202a40f9401d802e143c00280610956015402740179e3e005c78c801d047e3c7200ecf1f002e3c6400a8f1b08c60ebc00180051cbe012400e4057998e3c42024cf1d01e201240378057002a3c6c00b8f1900da3c8496190cf0125011e00280471cbd012600a8f1b002e3c6423183af1e2e01241f3406f83a2074c11a40498092005478d80171e32118c39990cf0e9601bc29a8f1d01e21114245406f802a3c6c78e806398c60a9c7df4049802e3c6400a8f1b000a397c25484bb24fa018c747401d9e3a36ac078803f1571005e25b801d096e11d42984015800a397c00b8ed5002a3894023c1b10085005600b8ed500923c5c0018f1d01e2011c22c846f08e23c6478f801503ae14ec0f981a508122aec6d540639fba44ca023c0a30002037200ac0491e2e000c36886cd0d1a02145598dab002a3c6421286a8802b1b3404280470006012478b86d10d1a2acc6d590cf1e3e005c76a8005107e018402a8015009f018c747404780923c5c205840d0d523c6200bc0a31e3a013c00b8f1908de00ca00bc00300923c5c0278dab15661a34076806700de005c71280471d1e217c058801f1d7a025c03e81dd1e3e11c4666407d88ba028c00090d701ba11cc7918133059a3c446638f12808f01bc028800300923c5c0278dab15661a2484580011e0e011a028c0051cbe040c0828094809f062400080171c4a014404884251e3211740248f17075201b4790840b0146)) (q (ReplayFast.packedGroup 6 0x2c30590950aa2008c47d84e1002e002c321860b184100be00b860d18ce00bc1eb8c60805f005c00d841918d900ae14e80170036183401583d7005e01d40308c3c80eb107420c8c42805f183400b800b014a0a74020802b00920f5c00d85ef0bd6192c30582791a6200bc09b8bdd009613840c383fb0439012600d860d1ac610646ab402b802e006c005860d0c96182c6bc83d71aba106c09b8c470056012a020cd41002e006c306840f082600f61eb8d588057061427040178112182c03a807b0c1601f46648d410816002c0208c37005603a44a6916f00b61a3c0b180170d6e325c0d2803d1b4101062f785eb04f24724407402b9992192c3218649186e01040b7802b009101ee2f785eb01fe350406e807b07ea34cc2c290ff04ea09e42398ce1186e34ec2198d3680fb1354010400b801601f403d85ef0bd612f42c2400b80fa002c2f585f3068901f6005826f00f5010603e8c968017020403d82fb0116021413a8ce1186e3504020800b241e12a41ff8d33196234ea042c07b0bde17ac04282050101022e040807b0bde17ac13c85851a820ffc00588f8810f106469840178c1a192c321860b0c92183c00b408181020df4043408980163502043c081078e34b2040c07b0bde17ac2f9864b0c1e020407f826f2026083c8ea80dd010b0ffc2c240818042190c2a2807b04de17bc2f591e280ff16e44878d4480fb30dc0b68cc880f7182c03acd41016a2f02037c4c70035018620f8d5880372c9c037801a80270094009403381e6020200dcb2d004a02d400d8b25048600dc3ce876b006629840308d3480672cb400d8b25006601d405a907523be27c43098231164a090c01b87a30d021e743be876b016a2ca469a8b17250e112c59587cf0b3d01d605a81fc80672c9412180370f3a1dac05a8b51018234d200dcb2d0042006c2ad80b5052e00ca00dc0031656009440c8a6100ea25cc00d8a4e80eb00945308003165602d403a866506b2081c0a84075804a093c4ea8a6100062cac51c82e30506293a039c1ed03ca0d9c0ac406d99b2475202fd02f00be37c2008c0112259013e0478156805b2bc4027889b00422bbc571807300f62bdc01b87a30d021e743be805b005a2bd40368ae90c2a2bcc9438af880db2bbc012802d15ea2b8c039807b15ee00dc3cd8fb70f461a043ce872b0e261c0c3b5805b009e0a7442b8a3d15d6132c78589d3098e2be4497818d08562b5412d91ff0dd6048c0368bed1a5212141ad86ef08ad013e039803b00ea2bbc0168af513d62bdc409804e80eb01cc03d8af7006e1e74381802500ea044a03dc03b00e501e6144909e80e701cc5784075a54a28f2039c06f00322bda037cd8b004100b6578802502aa2bdc010800315de28f400c80b5006e1e742f3817313d5006e00d802c80db006c1c4406b803601aa034c01b2389019e00d866c80cb006c81540638d42062c4a64061948a0f24528405d94d628648ef8be680b302dc0324057804a441202ac4d70041014e30584e080a331a40438d808037006c028879d006e20f4028879d1f66006a028c0250e2640a440f401b917a008400d80250992135c32e881f10b61f2c45090290e2a1c3471790e31079006e01088bd09a6135c00d805100a60d6410380151006026402a8cad0d2e425c80c405586d2317443a88b5115e22e44438be907921634397405180a2014e3f4850b110d0146269801b0992228440f809b0132230c30c8051115e000c45a88b9133a1eda028c097013208dc828404f804a28f2026c58b008d005e09f8017009331f463f864e808f0094531404594c202d46804043804a297a01ec535004100b605a90c30b560a0c3d185091f7a3ee4165850b0d0200b42e6403395162c94019803b825e0082019cb2d006600da01cc113046247fa01bc05b0c6900ce3ce870300630a2c896402d81e6117c0ff401f988e00766b484111ab9005e4bc81091a910046118804a801f0084001c017026200448bd854f1d76108400185f904ea1612001c003001e04c433085450a4a255c47a4017801e1684622825909ee14944ab866111ea0f82008c00f0006168433085450a4a206a007c00f0cc2000c2a2400f8b4219840088073026211e42e0917b0a9e09d48b9800f01b214ca008d1e70b4219842eb85e124f611e417a803911ea04b440d8ded013a0064008400fa3a21f4a001c6610b42175c001847320fd000e00182550b422dd418e854114361f7418e8017000619842d085e104f610dc68a82fd0552175c00781bb0ff20dec2db8bc100b62cfa00bc6610b42178417e831d0bae003c00c80170ff216dc5e040178cc216842f0800304f610dc68a82a913f60bf401283608023002c40a87fb1206226405588da801f1684008856b0cc2434c2f0801720c6003c23992d8802f135c2d080110ad61a9c2a084d30cc2178407f90d30992000c3068d83043e1e0487188e502c6206c1be8075041e11cc18081a5037626540f340118cc20992001c5a10c1a198400b926309ae15042fe85e1043e03fc107801724c617f433085a11b06132426985410bc2183410f801d05b6434c2d491790d4e45ec6818603037613e40088b990c3a443c0018aea80230de458f83f9002100760978017802e080408990ba802f198497085a10cc204c40d588cf01fe45ec40d820f08f211cc0dd84fb017a) (q (ReplayFast.packedGroup 6 0x1400e81130462001c89686f70f4e18cc31a8ab70b2201ba001c005003a044c1188007000617b4567401d800a00dc3ce87030062001a00bc005000e02d401c40058002005c16280010f4a00dc3d387190f363edc3ce87130e06016c000801715de001c0028bba802f00045dd8a03000e0c24010801700b600dc804879d176a1c4c97b925d035e0d8c47889b0802f005c008c0010f49001e0a5802514ce00840128011049e275c0038a6314c216ac1418fbb05b60b8c1b183a100590046012800114b9001e000802100060072002c049225900061218007006e1e6c7db87a30d021e743be805b00020a740088b6511062da43098b6317c2413c8b685ab18d2357c163800503c601a2008c05b006e1e7438187130f363edc3d38719000e004401280010042266c016802720ea00cc118835f00da140c004803d0dd601cc09080370f461a043ce876b00b6000431f8bc91a6a0f14228814500b217348e585a900e1009e01b879d000e00943d1868100b6298c533802714c100f60088001007a266c010403d800200441af80370f3a1c4c381805b005a2f0c03980428067298c0248bcc8023012c11880250021001e01280068023016c0534007806e1e74003823100b61dac6808a6100b6049a003c011006e1e740038009005a0094000804b06be1c4c381805b0a0629440398b68800f0004025835f0b46001c0104011997e0006000803d028e00cc0108025006e1e7438181bf00222982019c021000200f417e814700b600dc3ce876b1a0208c40fd804a800300fc503803f141600cc01e8147006e1e74381912d047600fc37587130ed61e6c02d832f0c26014c02280011451011630980370f3a1df43cd85490b56413c90191eb0a1e139c249842b008313dc004400184de00040418bed11a2041c0354033807a051c012803f13be2774137800114c2051c01b87a30d021e743be805b065e0e048b68d5f00660a0a01fc03d028e00dc3ce877d0e261dac02d85e7007e01040128a61008a34d42d585ad047208cc4188a7104de00046b38bd1051e1b8422583ab18c6019c21a830d032e0d4a020c03d028e016c01b879d0bce011a01fc03d004a051c01b805b0f3a179c3be8b3714c100f6016803d0082013401e8025007d014e2a5877b24050136121805b20ea00dc3d387190f363edc3ce8713021201260d2836703da402484092311c0e44f407781071dfa1b2437986fd192617943f0403d80920084121802d007a282a024c24300b6013401085e7009101363ce8037048501260128a67005a090c01ec05b06ce00f2020c041006e1e9c38c802514c6299c01688ad13ad01060268379078e3d7201fca0b14ce204c5e6403d8f3e431c754402f8b560e1467e871f0e46178c3be8681051900ae6cf84ef1bb1008e269801b004623ec24c40278efa1dac2a481711a69001e0038148803f001c74f401d804a297200bc4ed0041002e24c801a80132e740108d8b174a002c88480192212002400b829100ad005e00b800f0012007c147910900b6002c57f8025210229a2004c0250012009c1af8a59221200dc3ce805b0e261c0c00e8008804f002c4f6910900b607b401b87a70e3244f407788070f363edc70381d7002e170c00282cd003e16c4032401f803e442401b87a70e321e6c7db879d0e261c0c02d80170b86002c00481a51606285c0f6913d000a381c0eb82dd08da00940138a61053e44b200fc01f03e9009e1b3895306a20c340cc86c90d8a16ca00fc00906be442401b879d0e261c0c02d801d801601cc5754017a212005c127801d003e0094534401fa2122e94309800b003a006401b87a30d021e743be80b5003e0094535928714a5007e0fa801d9a9e44245d286130016002400b835f003200dc3d186810f3a1df43898703016a01cc57f8b03250e2b9200bd1090016006400b801f004e00744f68a17174a16ac002401da212002c4098aff003a2f92013c0272212002c00c80370f3a1c0c896801e804f0a2c884401f802e44240058025147e29844ec801d85c60a0c5d24017802e00945354017a21202d418d805d0516002c88480191a0a00da005c00906b200844cd813880132d6c28589ac800f0084004860d1a76001c00d8d410832104c698876f1a65001e6a080071a3634ec00585350012183430585cb084a109c6998d31087e000413b8ce10abe02d460940098012002e003930c8013001c14280091a8202d4305807e801335040038d1b0012172c69d4009803a0b3461b800b081634ec00b8d450ee61b642be90670d2634cc3f580090e75007661b800b081609b4307800701d6183469d8287002e1c9c36c86fb0d260ba43f58e53053a00fc02f4017881602d42ca400b8c1a006c03a841f0079001e69d80170016001c00e847710ee3504043801a803b350400b80410091001e00e8007002e006c306860b1a82222c17a8bc10b1e288200ec5ef0bd6160400b801d0c1a182c13c8c47016a0f5c09b8c3c803b183400b83d70016007435480770036182c029816709b614d400f841f00ea356200fcd711af2009c6ae401d802e006c30683d700ee00bc00e4007802e006c005860d0bde17ac307829d0056001c13d910304ea2f74202801f005f00bc7778c3e805f103c20b8c3c805734ec015802f053a005c00d802900c21592029c0170016014a030c0f9002e) (ReplayFast.packedGroup 5 0x11004200240018001001e004c00480050016004c00b80d4800b002400685410002003c0098017002a00142fc86a9080a006c01a803d000d002600480130032003c00080bf001a0dfc7aa80531eb9002600080088007003c00c8013002e015c001401b8d523224020400980121cfa000cd8b0001006626b8000802f197400040158c720002006c001001a000402a80010012008432e801521c60dec39f8f58802b000426480e48027134c000401180760002007c4c900010026010800109ae004a001c03914e6000a002c005009201140298dd6800b00146ee801b1bbd001e0038009001e004402180231b4500467cb84ef1d9d003e0248045005500260048049008a376a004cde700863e6a003c05d0662012c0144005809601347ca40039b8600e47b780491ed9000601380010042199400a804f1c1d00060138003004a001c00f8001001216ac00c800f0022005c002801d06be0084023803f098e00b430c8050803f006400780090022005c002801d06120d7c2d2802f05b601e40c9400f803200240198367061207a40034009806e006401280270022002400780048013005c01085030012007a007c003053a003c000823700623fe2023c549008e173482f878d089647d2023c4510f9100e601c804700a6371a01cc0591b9100ce012801080533b4c7d584ef1f51008e6f084ef1bcd005600a801303f6009a00ac013002a0bf417d8027007223c40c6802906fd0056009805b0cca1512009c4c909a60094011820706b233e400a88f1086e004c1bf40238992134c4558025004604fc73880331cce29cc73480531cd900ce0228e6c8047008c012803309ae22ac6bf4033804e008e33282070a8a06fc090820706b207240c6802300531994027899b19f207ec47c84710a4e004c09488eb214e42b2011c121040e0d640e480230cca013c92d899b071a00a401940238cca013c4cd838d09a613247168d61212a10c4011405d9bd619d46d3405b840e009a02cc04d1ef5015e27082630c71006e206801a80a7104c00d404d882a006a025c41b0035012620f801a808f105c00d40458832006a021c41d003500fe2c6801a807b139480b40098c76002201cc99b02b500060008bb8806f00045e540338002018a018c001049100b60008b94804f000485d401d800248e200cc00115ed005e0008b6680230004532400780022f1a002c0011411000e5e780018002093c001400180022eec0028003000e0004016801106be1e4c00b80370031005e3ce87a702ea1c6410c40058042000c000899b0f49000e01080170006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35739 : (runProg 6 (evenMask 217) (s35739,get4 s35739 0) p35739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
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
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h42 h46 h51 h64 h79 h84 h87 h92 h93 h102 h104 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s35739 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4204,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z797,(R (R Z5270 u42 42) u106 106),Z797,Z797⟩,⟨Z1813,(R (R Z5849 u117 117) u127 127),Z1813,Z1813⟩,⟨(R u121 Z2960 121),Z6916,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z166 u20 20),Z4508,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5438 u51 51),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2038,Z6136,Z2038,Z2038⟩,⟨Z3335,Z7189,Z3335,Z3335⟩⟩,⟨⟨(R Z386 u104 104),(R Z4712 u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1228,(R Z5627 u51 51),Z1228,Z1228⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6440,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3563,(R Z7520 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u108 Z581 108),(R (R Z4956 u42 42) u106 106),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1606,(R (R Z5742 u102 102) u127 127),Z1606,Z1606⟩,⟨(R Z2661 u116 116),Z6708,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3806,Z7769,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4276 u42 42) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z5298 u51 51),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z1846 108),(R (R Z5868 u51 51) u127 127),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z3047 121),Z6950,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4555 u42 42) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R (R Z5463 u102 102) u127 127),Z1079,Z1079⟩,⟨(R u121 Z2125 121),(R Z6216 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3382,(R (R (R Z7255 u28 28) u92 92) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z440,(R (R Z4789 u42 42) u106 106),Z440,Z440⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5664 u42 42) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2427,Z6508,Z2427,Z2427⟩,⟨Z3616,(R (R (R Z7595 u28 28) u92 92) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R Z650 u93 93),(R Z5006 u102 102),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1656,(R (R Z5765 u42 42) u106 106),Z1656,Z1656⟩,⟨(R u126 Z2809 126),Z6772,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3861,(R Z7817 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4334,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z891 84),Z5345,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1922 u102 102) u117 117),Z6008,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u126 Z3199 126),(R Z7020 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4586 u42 42) u106 106) u127 127),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1126,(R Z5490 u117 117),Z1126,Z1126⟩,⟨Z2230,Z6292,Z2230,Z2230⟩,⟨Z3437,Z7334,Z3437,Z3437⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4859 u42 42) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1389 u92 92),(R Z5694 u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u108 Z2487 108),(R (R (R Z6562 u28 28) u92 92) u116 116),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3665,(R Z7671 u116 116),Z3665,Z3665⟩⟩,⟨⟨Z689,Z5036,Z689,Z689⟩,⟨(R u65 Z1704 65),(R (R (R Z5781 u42 42) u51 51) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z6840 u28 28) u92 92),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4443,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5378 u42 42) u106 106) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1987 7),Z6070,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3304 126),(R (R Z7108 u28 28) u92 92),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4660 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1196,(R Z5597 u127 127),Z1196,Z1196⟩,⟨(R u108 (R Z2292 u106 106) 108),(R (R Z6362 u28 28) u92 92),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3500,(R (R (R Z7448 u28 28) u92 92) u104 104),Z3500,Z3500⟩⟩,⟨⟨Z543,(R Z4896 u51 51),Z543,Z543⟩,⟨(R Z1547 u93 93),(R (R (R (R Z5712 u42 42) u51 51) u102 102) u106 106),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6632,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3753,(R (R Z7741 u28 28) u92 92),Z3753,Z3753⟩⟩,⟨⟨(R u7 Z723 7),Z5209,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5821,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z6869 u104 104),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4224,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z801,(R (R Z5275 u42 42) u106 106),Z801,Z801⟩,⟨Z1817,(R Z5855 u51 51),Z1817,Z1817⟩,⟨(R u121 Z2964 121),Z6920,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u84 Z184 84),(R (R (R Z4516 u42 42) u102 102) u106 106),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1023,(R Z5443 u102 102),Z1023,Z1023⟩,⟨Z2049,Z6168,Z2049,Z2049⟩,⟨Z3351,(R Z7197 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z396 1),Z4724,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5640,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z6456 u28 28) u92 92),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3570,(R (R (R Z7526 u28 28) u92 92) u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u108 Z590 108),(R Z4980 u102 102),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5747 u102 102) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2665,(R (R Z6738 u28 28) u92 92),Z2665,Z2665⟩,⟨Z3824,(R Z7780 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4296 u51 51),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R (R Z5303 u51 51) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5960,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z3060 121),Z6973,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z265,(R (R Z4563 u42 42) u106 106),Z265,Z265⟩,⟨Z1103,(R (R Z5467 u42 42) u106 106),Z1103,Z1103⟩,⟨Z2189,Z6240,Z2189,Z2189⟩,⟨Z3388,Z7262,Z3388,Z3388⟩⟩,⟨⟨Z461,Z4801,Z461,Z461⟩,⟨(R Z1338 u92 92),(R (R (R Z5668 u42 42) u106 106) u117 117),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2438,Z6524,Z2438,Z2438⟩,⟨Z3632,(R (R Z7625 u104 104) u116 116),Z3632,Z3632⟩⟩,⟨⟨Z654,(R (R Z5011 u102 102) u127 127),Z654,Z654⟩,⟨(R u1 Z1663 1),(R (R (R Z5769 u42 42) u51 51) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2825,(R (R Z6783 u28 28) u92 92),Z2825,Z2825⟩,⟨Z3866,(R (R Z7835 u104 104) u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4356 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z899,(R Z5358 u51 51),Z899,Z899⟩,⟨Z1928,(R Z6024 u116 116),Z1928,Z1928⟩,⟨(R u126 Z3204 126),(R (R Z7043 u28 28) u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4603 u51 51),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R (R Z5499 u51 51) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2274 108),(R (R Z6310 u28 28) u92 92),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3447,(R (R (R Z7360 u28 28) u92 92) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z496,(R (R (R Z4864 u42 42) u106 106) u117 117),Z496,Z496⟩,⟨Z1393,(R Z5700 u51 51),Z1393,Z1393⟩,⟨(R u57 Z2512 57),Z6572,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3690,(R (R (R Z7695 u28 28) u92 92) u116 116),Z3690,Z3690⟩⟩,⟨⟨(R Z701 u110 110),(R Z5042 u51 51),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1724,(R (R (R (R Z5785 u42 42) u106 106) u117 117) u127 127),Z1724,Z1724⟩,⟨Z2888,(R (R (R Z6846 u28 28) u92 92) u116 116),Z2888,Z2888⟩,(R (R Z4010 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4456 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z943 u51 51),Z5391,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u7 Z1995 7),(R Z6084 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3317,(R (R Z7130 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z339 7),Z4686,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1205 u20 20),(R (R Z5608 u42 42) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u46 Z2299 46),Z6380,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3506,Z7455,Z3506,Z3506⟩⟩,⟨⟨Z547,(R Z4903 u127 127),Z547,Z547⟩,⟨Z1559,(R (R (R (R Z5716 u42 42) u102 102) u106 106) u127 127),Z1559,Z1559⟩,⟨Z2596,(R Z6646 u116 116),Z2596,Z2596⟩,⟨Z3763,(R (R (R Z7746 u28 28) u92 92) u116 116),Z3763,Z3763⟩⟩,⟨⟨Z770,(R Z5221 u127 127),Z770,Z770⟩,⟨(R Z1790 u51 51),(R (R Z5828 u51 51) u117 117),(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6876 u104 104) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4083 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4244,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z806 u79 79),(R Z5284 u127 127),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1822,(R (R Z5859 u117 117) u127 127),Z1822,Z1822⟩,⟨Z3018,Z6934,Z3018,Z3018⟩⟩,⟨⟨Z189,(R Z4532 u102 102),Z189,Z189⟩,⟨(R u29 Z1038 29),Z5451,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z2055,Z6184,Z2055,Z2055⟩,⟨Z3357,(R (R Z7228 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z421 65),Z4738,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R (R Z5646 u51 51) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2402,Z6472,Z2402,Z2402⟩,⟨Z3589,(R (R Z7568 u28 28) u92 92),Z3589,Z3589⟩⟩,⟨⟨Z606,Z4989,Z606,Z606⟩,⟨Z1635,(R (R (R Z5757 u42 42) u106 106) u117 117),Z1635,Z1635⟩,⟨Z2683,Z6755,Z2683,Z2683⟩,⟨Z3830,(R Z7796 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4309 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,(R Z5312 u127 127),Z864,Z864⟩,⟨Z1885,Z5980,Z1885,Z1885⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6992 u28 28) u92 92),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z270,(R (R (R Z4570 u42 42) u51 51) u106 106),Z270,Z270⟩,⟨Z1112,(R (R (R Z5472 u42 42) u106 106) u127 127),Z1112,Z1112⟩,⟨(R u108 Z2216 108),(R (R Z6256 u28 28) u92 92),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3415,Z7295,Z3415,Z3415⟩⟩,⟨⟨Z472,(R Z4834 u117 117),Z472,Z472⟩,⟨Z1358,Z5674,Z1358,Z1358⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z6538 u28 28) u92 92),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3642,(R (R Z7643 u28 28) u92 92),Z3642,Z3642⟩⟩,⟨⟨Z663,(R (R Z5015 u42 42) u106 106),Z663,Z663⟩,⟨(R u65 Z1689 65),(R (R (R Z5773 u42 42) u106 106) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2839,Z6815,Z2839,Z2839⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4368 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z904 84),(R (R (R Z5363 u42 42) u102 102) u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u46 Z1935 46),Z6040,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z3231,Z7059,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z317 7),(R Z4630 u51 51),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R Z5508 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2278 108),Z6328,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3471,(R Z7375 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z515,Z4868,Z515,Z515⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R Z5704 u117 117) u127 127),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u121 Z2541 121),Z6592,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3696,(R Z7732 u116 116),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z707 7),(R Z5051 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1738 u42 42),Z5789,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6851 u104 104),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4030 u51 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4472 u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,(R (R Z5411 u51 51) u127 127),Z958,Z958⟩,⟨(R u71 Z2018 71),Z6104,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3321,(R (R (R Z7135 u28 28) u92 92) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z343 7),(R Z4699 u51 51),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1219 84),(R (R (R Z5612 u42 42) u51 51) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2332,Z6404,Z2332,Z2332⟩,⟨Z3522,Z7476,Z3522,Z3522⟩⟩,⟨⟨(R Z567 u28 28),Z4939,(R Z567 u28 28),(R Z567 u28 28)⟩,⟨(R u29 Z1569 29),(R Z5730 u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2611,(R Z6666 u116 116),Z2611,Z2611⟩,⟨Z3783,(R (R Z7753 u28 28) u92 92),Z3783,Z3783⟩⟩,⟨⟨Z779,(R (R Z5248 u42 42) u106 106),Z779,Z779⟩,⟨Z1794,(R (R Z5834 u117 117) u127 127),Z1794,Z1794⟩,⟨(R u121 Z2952 121),(R (R Z6891 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4265,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z5289,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1830,(R (R Z5864 u51 51) u117 117),Z1830,Z1830⟩,⟨(R u57 Z3030 57),Z6940,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4548 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5455 u102 102),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2099 57),(R (R Z6196 u28 28) u92 92),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3375,(R (R Z7250 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4774 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1282 u93 93),(R Z5654 u102 102),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2418,Z6492,Z2418,Z2418⟩,⟨Z3596,(R (R Z7590 u28 28) u92 92),Z3596,Z3596⟩⟩,⟨⟨Z621,Z4994,Z621,Z621⟩,⟨Z1652,(R (R Z5761 u42 42) u106 106),Z1652,Z1652⟩,⟨(R (R Z2740 u54 54) u61 61),Z6766,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3854,(R Z7806 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4328 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z883,Z5340,Z883,Z883⟩,⟨Z1897,(R (R Z5992 u28 28) u92 92),Z1897,Z1897⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z6998 u28 28) u92 92),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z294,(R (R Z4579 u42 42) u106 106),Z294,Z294⟩,⟨Z1121,(R Z5483 u51 51),Z1121,Z1121⟩,⟨(R u108 Z2221 108),Z6272,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3427,Z7308,Z3427,Z3427⟩⟩,⟨⟨Z483,Z4841,Z483,Z483⟩,⟨Z1379,Z5685,Z1379,Z1379⟩,⟨(R u46 Z2458 46),(R (R Z6548 u28 28) u92 92),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3649,Z7653,Z3649,Z3649⟩⟩,⟨⟨Z680,(R (R Z5019 u42 42) u106 106),Z680,Z680⟩,⟨(R u65 Z1698 65),(R (R Z5777 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6823,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4430 u42 42) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z909,(R (R Z5374 u42 42) u106 106),Z909,Z909⟩,⟨Z1977,Z6056,Z1977,Z1977⟩,⟨(R (R Z3235 u61 61) u64 64),Z7073,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4640,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),Z5590,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2288 108),Z6348,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3489,(R Z7429 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z529,Z4881,Z529,Z529⟩,⟨(R u126 Z1542 126),(R (R (R Z5708 u42 42) u102 102) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2556 u117 117),(R Z6610 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3722,(R (R (R Z7736 u28 28) u92 92) u104 104),Z3722,Z3722⟩⟩,⟨⟨(R u7 Z716 7),Z5200,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5815 u127 127),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2926 u116 116),Z6857,(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R Z4048 u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4477,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1002 84),(R (R Z5433 u42 42) u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2023 71),Z6124,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3326,Z7176,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4706 u51 51) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1224,(R (R (R Z5616 u42 42) u106 106) u127 127),Z1224,Z1224⟩,⟨(R Z2344 u110 110),Z6416,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3546,(R (R Z7491 u28 28) u92 92),Z3546,Z3546⟩⟩,⟨⟨Z574,Z4945,Z574,Z574⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5736 u102 102),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2656,(R (R Z6682 u104 104) u116 116),Z2656,Z2656⟩,⟨Z3800,(R (R Z7758 u28 28) u92 92),Z3800,Z3800⟩⟩,⟨⟨Z783,(R Z5260 u102 102),Z783,Z783⟩,⟨Z1802,Z5841,Z1802,Z1802⟩,⟨(R u121 Z2956 121),Z6902,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4215 u42 42) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z798,(R (R Z5271 u42 42) u106 106),Z798,Z798⟩,⟨Z1814,(R Z5851 u127 127),Z1814,Z1814⟩,⟨(R u121 Z2961 121),Z6917,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u84 Z179 84),(R (R (R Z4513 u42 42) u102 102) u106 106),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z5439 u117 117),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z2041,Z6144,Z2041,Z2041⟩,⟨Z3337,(R (R Z7192 u28 28) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z387,(R Z4716 u117 117),Z387,Z387⟩,⟨(R Z1232 u87 87),(R Z5628 u117 117),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6444 u116 116),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3564,(R (R Z7522 u28 28) u92 92),Z3564,Z3564⟩⟩,⟨⟨Z583,(R Z4962 u117 117),Z583,Z583⟩,⟨Z1614,(R (R Z5744 u51 51) u102 102),Z1614,Z1614⟩,⟨(R Z2662 u116 116),(R Z6712 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3818,(R Z7771 u104 104),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4284,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z5299 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1848,(R Z5869 u117 117),Z1848,Z1848⟩,⟨(R u121 Z3048 121),(R Z6957 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4556 u42 42) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R (R Z5464 u42 42) u106 106),Z1082,Z1082⟩,⟨(R u121 Z2126 121),Z6224,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3384,(R (R Z7256 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨Z443,Z4797,Z443,Z443⟩,⟨Z1322,(R (R Z5665 u42 42) u106 106),Z1322,Z1322⟩,⟨Z2428,Z6512,Z2428,Z2428⟩,⟨Z3617,(R (R Z7596 u28 28) u92 92),Z3617,Z3617⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z5007 u51 51) u102 102),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R Z1657 u92 92),(R (R Z5766 u42 42) u106 106),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u126 Z2813 126),(R Z6774 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3862,(R Z7821 u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4340,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z892 84),Z5346,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1923 u117 117),(R Z6010 u104 104),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z3200 126),(R Z7025 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R Z4587 u42 42) u106 106) u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1127,Z5491,Z1127,Z1127⟩,⟨Z2233,Z6300,Z2233,Z2233⟩,⟨Z3441,(R (R Z7353 u28 28) u92 92),Z3441,Z3441⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z4860 u42 42) u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R Z1390 u92 92),(R Z5697 u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u108 Z2499 108),(R (R (R Z6564 u28 28) u92 92) u116 116),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3670,(R Z7687 u116 116),Z3670,Z3670⟩⟩,⟨⟨Z690,(R Z5038 u117 117),Z690,Z690⟩,⟨Z1706,(R (R (R (R Z5782 u42 42) u51 51) u106 106) u127 127),Z1706,Z1706⟩,⟨Z2878,(R (R Z6841 u28 28) u92 92),Z2878,Z2878⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4450 u51 51),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z940 u20 20) u51 51),(R (R Z5379 u42 42) u106 106),(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨(R u7 Z1990 7),Z6076,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3305 126),(R (R Z7118 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4664,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1197,(R (R (R Z5598 u42 42) u102 102) u106 106),Z1197,Z1197⟩,⟨(R u108 (R Z2294 u106 106) 108),(R (R Z6364 u28 28) u92 92),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨Z3501,(R (R (R Z7451 u28 28) u92 92) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R Z544 u79 79),(R Z4899 u117 117),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1553,(R (R (R (R Z5713 u42 42) u102 102) u106 106) u117 117),Z1553,Z1553⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6634 u104 104),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3754,(R (R Z7742 u28 28) u92 92),Z3754,Z3754⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5212 u42 42) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R Z5822 u127 127),Z1765,Z1765⟩,⟨(R u57 Z2939 57),Z6871,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4228,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z803,(R (R (R Z5276 u42 42) u106 106) u127 127),Z803,Z803⟩,⟨Z1818,(R (R Z5856 u51 51) u127 127),Z1818,Z1818⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6921,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z185,(R Z4520 u102 102),Z185,Z185⟩,⟨(R u29 Z1025 29),(R (R Z5444 u42 42) u106 106),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z2052,Z6172,Z2052,Z2052⟩,⟨Z3352,Z7199,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z398 1),(R Z4728 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5642 u127 127),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6460,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3572,(R (R (R Z7529 u28 28) u92 92) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4981 u42 42) u106 106),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5753 u42 42) u106 106),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2677,Z6748,Z2677,Z2677⟩,⟨Z3825,(R Z7785 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4300 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z854 65),(R Z5304 u51 51),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z5964,Z1871,Z1871⟩,⟨(R Z3069 u127 127),(R Z6980 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z267,(R (R Z4564 u42 42) u106 106),Z267,Z267⟩,⟨Z1105,(R (R (R Z5468 u42 42) u51 51) u106 106),Z1105,Z1105⟩,⟨Z2207,Z6244,Z2207,Z2207⟩,⟨Z3390,(R Z7263 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4803 u42 42) u106 106),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1339,(R (R Z5669 u42 42) u106 106),Z1339,Z1339⟩,⟨(R Z2449 u79 79),Z6532,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3633,(R Z7632 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z5012 u42 42) u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u1 Z1666 1),(R (R (R Z5770 u42 42) u106 106) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2827,(R (R Z6808 u28 28) u92 92),Z2827,Z2827⟩,⟨Z3868,(R (R Z7846 u104 104) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4362,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z901 84),Z5360,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u46 Z1929 46),Z6028,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u126 Z3206 126),Z7055,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4614,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),(R (R Z5502 u51 51) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2275 108),(R (R Z6312 u28 28) u92 92),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3449,Z7367,Z3449,Z3449⟩⟩,⟨⟨Z499,(R (R Z4865 u42 42) u106 106),Z499,Z499⟩,⟨(R u29 Z1461 29),(R (R Z5701 u51 51) u127 127),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u57 Z2515 57),Z6576,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3691,Z7702,Z3691,Z3691⟩⟩,⟨⟨(R Z702 u110 110),Z5044,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1734 u42 42),(R (R Z5786 u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2897,Z6848,Z2897,Z2897⟩,(R (R Z4011 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4460,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z945 84),Z5394,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1996 7),Z6092,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3318,(R (R Z7131 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z340 7),Z4688,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1206,(R (R Z5609 u42 42) u106 106),Z1206,Z1206⟩,⟨(R u46 Z2302 46),(R Z6384 u104 104),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3517,(R Z7459 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z548,(R Z4926 u102 102),Z548,Z548⟩,⟨Z1560,(R Z5717 u102 102),Z1560,Z1560⟩,⟨(R Z2607 u116 116),Z6652,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3776,(R (R Z7748 u28 28) u92 92),Z3776,Z3776⟩⟩,⟨⟨Z771,(R (R Z5237 u42 42) u106 106),Z771,Z771⟩,⟨(R Z1791 u51 51),(R Z5829 u51 51),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u121 Z2949 121),(R Z6881 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4084 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4246,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z808 u79 79),Z5285,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1824,Z5860,Z1824,Z1824⟩,⟨(R u57 Z3019 57),(R (R Z6936 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z194,(R (R Z4540 u102 102) u117 117),Z194,Z194⟩,⟨(R u29 Z1041 29),Z5452,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨Z2083,Z6188,Z2083,Z2083⟩,⟨Z3359,Z7229,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z422 65),Z4739,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R (R Z5649 u117 117) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2404,(R Z6476 u104 104),Z2404,Z2404⟩,⟨Z3591,(R (R Z7578 u28 28) u92 92),Z3591,Z3591⟩⟩,⟨⟨(R u29 Z609 29),(R Z4990 u127 127),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1640,(R (R Z5758 u42 42) u106 106),Z1640,Z1640⟩,⟨(R (R Z2689 u20 20) u51 51),Z6756,(R (R Z2689 u20 20) u51 51),(R (R Z2689 u20 20) u51 51)⟩,⟨Z3833,(R Z7798 u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4312 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z871,Z5314,Z871,Z871⟩,⟨Z1888,Z5984,Z1888,Z1888⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z6993 u28 28) u92 92),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z271,(R (R (R Z4571 u42 42) u51 51) u106 106),Z271,Z271⟩,⟨Z1114,Z5473,Z1114,Z1114⟩,⟨(R u108 Z2217 108),Z6260,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3417,(R (R Z7297 u28 28) u92 92),Z3417,Z3417⟩⟩,⟨⟨Z477,Z4836,Z477,Z477⟩,⟨(R Z1363 u28 28),(R Z5679 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2453 u79 79) u127 127),(R (R Z6542 u28 28) u92 92),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3644,(R (R Z7645 u28 28) u92 92),Z3644,Z3644⟩⟩,⟨⟨(R u46 Z665 46),(R (R (R Z5016 u42 42) u51 51) u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u65 Z1692 65),(R (R (R Z5774 u42 42) u51 51) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2848 u51 51),(R (R Z6819 u28 28) u92 92),(R Z2848 u51 51),(R Z2848 u51 51)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4423,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z905 84),(R Z5365 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1937,Z6044,Z1937,Z1937⟩,⟨(R (R Z3232 u61 61) u64 64),Z7069,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4632 u51 51),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R Z5587 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2285 108),(R Z6332 u104 104),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3472,(R (R Z7390 u104 104) u116 116),Z3472,Z3472⟩⟩,⟨⟨Z517,Z4869,Z517,Z517⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5705,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R u121 Z2542 121),(R Z6596 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3703,(R (R Z7733 u28 28) u92 92),Z3703,Z3703⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5053 u117 117) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1741,(R Z5792 u117 117),Z1741,Z1741⟩,⟨Z2908,(R Z6854 u116 116),Z2908,Z2908⟩,Z4042⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4474 u42 42) u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z969 u87 87),Z5415,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u71 Z2019 71),Z6108,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3322,(R (R Z7136 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z344 7),(R Z4700 u51 51),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1220 84),(R (R (R Z5613 u42 42) u106 106) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2334,Z6408,Z2334,Z2334⟩,⟨Z3524,(R Z7477 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4940,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1571,(R (R Z5731 u102 102) u127 127),Z1571,Z1571⟩,⟨(R Z2612 u116 116),(R Z6668 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3793,(R (R (R Z7754 u28 28) u92 92) u104 104),Z3793,Z3793⟩⟩,⟨⟨Z780,(R Z5253 u51 51),Z780,Z780⟩,⟨Z1796,(R Z5836 u127 127),Z1796,Z1796⟩,⟨(R u121 Z2953 121),Z6892,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4266,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),Z5290,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,(R (R (R Z5865 u51 51) u117 117) u127 127),Z1831,Z1831⟩,⟨(R u57 Z3031 57),(R Z6941 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4552 u102 102) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5456 u102 102),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R Z2105 u42 42),Z6200,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3376,(R (R Z7251 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z430 65),(R Z4780 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,(R Z5655 u102 102),Z1288,Z1288⟩,⟨Z2420,(R (R Z6494 u28 28) u92 92),Z2420,Z2420⟩,⟨Z3613,(R (R Z7591 u28 28) u92 92),Z3613,Z3613⟩⟩,⟨⟨Z632,Z4996,Z632,Z632⟩,⟨(R Z1653 u92 92),(R (R Z5762 u42 42) u106 106),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6767,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3858,(R Z7809 u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4330 u42 42) u106 106),Z35,Z35⟩,⟨Z884,(R Z5341 u102 102),Z884,Z884⟩,⟨Z1908,Z5996,Z1908,Z1908⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R (R Z6999 u28 28) u92 92) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4582 u42 42) u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1123,(R Z5484 u117 117),Z1123,Z1123⟩,⟨(R u108 Z2222 108),(R Z6276 u104 104),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3428,Z7309,Z3428,Z3428⟩⟩,⟨⟨Z487,Z4843,Z487,Z487⟩,⟨Z1384,(R Z5686 u127 127),Z1384,Z1384⟩,⟨Z2463,(R (R (R Z6550 u28 28) u92 92) u104 104),Z2463,Z2463⟩,⟨Z3651,Z7654,Z3651,Z3651⟩⟩,⟨⟨Z681,(R (R (R Z5020 u42 42) u106 106) u127 127),Z681,Z681⟩,⟨(R u65 Z1700 65),(R (R (R Z5778 u42 42) u106 106) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6826,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4431 u42 42) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z910,(R (R Z5375 u42 42) u106 106),Z910,Z910⟩,⟨(R u7 Z1981 7),Z6060,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3301 126),Z7076,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4644,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,Z5591,Z1182,Z1182⟩,⟨(R u108 (R Z2289 u106 106) 108),Z6352,(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3491,(R (R Z7444 u28 28) u92 92),Z3491,Z3491⟩⟩,⟨⟨Z535,(R Z4882 u127 127),Z535,Z535⟩,⟨(R u126 Z1544 126),(R (R (R Z5709 u42 42) u102 102) u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2560,(R Z6612 u104 104),Z2560,Z2560⟩,⟨Z3742,(R (R Z7738 u28 28) u92 92),Z3742,Z3742⟩⟩,⟨⟨(R u7 Z719 7),Z5202,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1761 u102 102),(R Z5818 u51 51),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2927 u104 104) u116 116),Z6860,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩,Z4056⟩⟩,⟨⟨⟨Z163,(R Z4494 u51 51),Z163,Z163⟩,⟨(R u84 Z1008 84),Z5434,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z2024 u104 104),Z6128,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3327,(R (R Z7178 u28 28) u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4707 u51 51) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1225 84),(R Z5621 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2345 u110 110),Z6424,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3547,Z7503,Z3547,Z3547⟩⟩,⟨⟨(R u108 Z576 108),Z4949,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R Z5737 u102 102) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2657,(R (R Z6684 u104 104) u116 116),Z2657,Z2657⟩,⟨Z3801,(R (R (R (R Z7761 u28 28) u92 92) u104 104) u116 116),Z3801,Z3801⟩⟩,⟨⟨Z784,(R Z5261 u102 102),Z784,Z784⟩,⟨Z1803,(R Z5842 u127 127),Z1803,Z1803⟩,⟨(R u121 Z2957 121),Z6908,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4216 u42 42) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z799,(R (R (R Z5272 u42 42) u51 51) u106 106),Z799,Z799⟩,⟨Z1815,(R (R Z5853 u51 51) u117 117),Z1815,Z1815⟩,⟨(R u121 Z2962 121),Z6918,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u84 Z181 84),(R (R (R Z4514 u42 42) u102 102) u106 106),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z5441,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨Z2042,Z6148,Z2042,Z2042⟩,⟨Z3339,Z7193,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4720 u117 117) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R Z5631 u127 127),Z1235,Z1235⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6448,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3566,(R (R Z7524 u28 28) u92 92),Z3566,Z3566⟩⟩,⟨⟨(R u108 Z585 108),(R Z4965 u127 127),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5745 u51 51) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2663 u116 116),Z6714,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3821,(R Z7774 u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4289,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z847 65),Z5300,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1853 108),(R (R Z5871 u117 117) u127 127),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z3058 121),(R (R Z6961 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z247,(R (R Z4560 u42 42) u106 106),Z247,Z247⟩,⟨Z1088,(R (R Z5465 u42 42) u106 106),Z1088,Z1088⟩,⟨(R u121 Z2128 121),Z6232,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3385,Z7259,Z3385,Z3385⟩⟩,⟨⟨Z452,(R Z4798 u127 127),Z452,Z452⟩,⟨(R Z1336 u92 92),(R (R Z5666 u42 42) u106 106),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2429,(R Z6514 u104 104),Z2429,Z2429⟩,⟨Z3619,(R Z7610 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z652,(R (R Z5008 u102 102) u117 117),Z652,Z652⟩,⟨(R Z1658 u92 92),(R (R (R Z5767 u42 42) u106 106) u127 127),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u126 Z2816 126),Z6776,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3863,(R (R Z7825 u104 104) u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4350 u51 51),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z894 84),(R (R Z5353 u42 42) u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1925,(R Z6012 u104 104),Z1925,Z1925⟩,⟨(R u126 Z3201 126),Z7037,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4588 u42 42) u106 106) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1128,Z5496,Z1128,Z1128⟩,⟨Z2241,Z6304,Z2241,Z2241⟩,⟨Z3443,(R (R Z7356 u28 28) u92 92),Z3443,Z3443⟩⟩,⟨⟨(R Z492 u106 106),(R (R Z4862 u42 42) u106 106),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R Z1391 u92 92),(R (R Z5698 u51 51) u117 117),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R Z6566 u28 28) u92 92),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3672,(R (R Z7688 u28 28) u92 92),Z3672,Z3672⟩⟩,⟨⟨Z692,Z5040,Z692,Z692⟩,⟨Z1712,(R (R (R Z5783 u42 42) u106 106) u117 117),Z1712,Z1712⟩,⟨Z2884,(R (R Z6842 u28 28) u92 92),Z2884,Z2884⟩,Z3990⟩⟩,⟨⟨⟨Z87,(R Z4452 u51 51),Z87,Z87⟩,⟨(R (R Z941 u20 20) u51 51),(R (R Z5380 u42 42) u106 106),(R (R Z941 u20 20) u51 51),(R (R Z941 u20 20) u51 51)⟩,⟨(R u7 Z1992 7),Z6080,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3306 126),(R (R Z7128 u28 28) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4672 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1198,(R Z5600 u102 102),Z1198,Z1198⟩,⟨Z2295,Z6368,Z2295,Z2295⟩,⟨Z3503,(R (R Z7452 u28 28) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4900 u117 117) u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u29 Z1554 29),(R (R (R Z5714 u42 42) u102 102) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6636 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3756,(R (R (R Z7743 u28 28) u92 92) u104 104),Z3756,Z3756⟩⟩,⟨⟨Z758,Z5216,Z758,Z758⟩,⟨Z1787,(R Z5824 u117 117),Z1787,Z1787⟩,⟨(R u57 Z2941 57),(R Z6872 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4081 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4236 u51 51),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z804,(R Z5281 u117 117),Z804,Z804⟩,⟨Z1819,(R Z5857 u117 117),Z1819,Z1819⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6922 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4524 u102 102),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1027,Z5448,Z1027,Z1027⟩,⟨Z2053,Z6176,Z2053,Z2053⟩,⟨Z3353,Z7209,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z415 65),(R Z4732 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R (R Z5643 u51 51) u117 117),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u46 (R Z2370 u42 42) 46),Z6464,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3575,Z7532,Z3575,Z3575⟩⟩,⟨⟨Z599,Z4982,Z599,Z599⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5755 u42 42) u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2678,Z6752,Z2678,Z2678⟩,⟨Z3827,(R (R Z7789 u104 104) u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4306,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),(R (R Z5306 u51 51) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,Z5968,Z1876,Z1876⟩,⟨Z3071,Z6983,Z3071,Z3071⟩⟩,⟨⟨Z268,(R (R Z4565 u42 42) u106 106),Z268,Z268⟩,⟨Z1106,(R (R (R Z5469 u42 42) u106 106) u117 117),Z1106,Z1106⟩,⟨(R Z2212 u44 44),Z6248,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3412,(R Z7276 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z467,(R Z4812 u127 127),Z467,Z467⟩,⟨(R Z1340 u92 92),(R (R Z5670 u42 42) u106 106),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R Z6534 u28 28) u92 92),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3635,Z7634,Z3635,Z3635⟩⟩,⟨⟨Z657,(R (R Z5013 u42 42) u106 106),Z657,Z657⟩,⟨(R u1 Z1668 1),(R (R Z5771 u42 42) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2828,Z6810,Z2828,Z2828⟩,⟨Z3875,(R (R Z7848 u104 104) u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4364,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z902 84),Z5361,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1931,Z6032,Z1931,Z1931⟩,⟨(R u126 Z3208 126),Z7056,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4616,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R (R Z5505 u117 117) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2276 108),Z6316,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3469,Z7369,Z3469,Z3469⟩⟩,⟨⟨Z503,(R (R Z4866 u42 42) u106 106),Z503,Z503⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5702 u117 117),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R u57 Z2524 57),Z6580,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3692,(R Z7703 u116 116),Z3692,Z3692⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5047 u51 51) u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1735,(R (R (R Z5787 u42 42) u106 106) u127 127),Z1735,Z1735⟩,⟨(R (R Z2899 u54 54) u64 64),Z6849,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4012 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4464,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z947 84),Z5395,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1997 7),(R Z6094 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3319,(R (R (R Z7132 u28 28) u92 92) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4696 u51 51) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1207 u20 20),(R (R Z5610 u42 42) u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u46 Z2304 46),Z6392,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3519,(R Z7472 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z551,(R (R Z4927 u42 42) u106 106),Z551,Z551⟩,⟨(R u29 Z1566 29),(R Z5725 u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2608 u116 116),(R Z6656 u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3778,(R (R (R Z7749 u28 28) u92 92) u104 104),Z3778,Z3778⟩⟩,⟨⟨Z775,Z5239,Z775,Z775⟩,⟨Z1792,(R (R Z5831 u51 51) u127 127),Z1792,Z1792⟩,⟨(R u121 Z2950 121),Z6888,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4248,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z809 u79 79),(R Z5287 u51 51),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1825,(R Z5861 u127 127),Z1825,Z1825⟩,⟨(R u57 Z3021 57),Z6937,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4544 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,(R Z5453 u127 127),Z1046,Z1046⟩,⟨(R u57 Z2095 57),Z6192,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3372,Z7235,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4741 u42 42) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R Z5652 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2407,Z6484,Z2407,Z2407⟩,⟨Z3593,(R (R Z7588 u28 28) u92 92),Z3593,Z3593⟩⟩,⟨⟨(R u29 Z615 29),(R Z4991 u102 102),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1642,(R (R Z5759 u42 42) u106 106),Z1642,Z1642⟩,⟨(R (R Z2691 u20 20) u51 51),Z6758,(R (R Z2691 u20 20) u51 51),(R (R Z2691 u20 20) u51 51)⟩,⟨Z3835,(R Z7801 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4320,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,(R (R Z5317 u42 42) u106 106),Z873,Z873⟩,⟨Z1893,Z5988,Z1893,Z1893⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z6995 u28 28) u92 92),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z287,(R (R (R Z4575 u42 42) u106 106) u117 117),Z287,Z287⟩,⟨Z1118,(R Z5476 u51 51),Z1118,Z1118⟩,⟨(R u108 Z2219 108),Z6264,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3422,Z7298,Z3422,Z3422⟩⟩,⟨⟨Z478,(R Z4837 u127 127),Z478,Z478⟩,⟨(R Z1364 u28 28),Z5681,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2454,(R (R Z6544 u28 28) u92 92),Z2454,Z2454⟩,⟨Z3645,(R (R Z7646 u28 28) u92 92),Z3645,Z3645⟩⟩,⟨⟨(R u46 Z667 46),(R (R (R Z5017 u42 42) u106 106) u117 117),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u65 Z1694 65),(R (R (R Z5775 u42 42) u106 106) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2850 u51 51),Z6820,(R Z2850 u51 51),(R Z2850 u51 51)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4425 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z906 84),(R Z5366 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u46 Z1939 46),Z6048,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7070,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4633 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R (R Z5588 u42 42) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2286 108),Z6340,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3475,(R (R Z7413 u28 28) u92 92),Z3475,Z3475⟩⟩,⟨⟨Z519,(R Z4875 u127 127),Z519,Z519⟩,⟨(R u126 Z1539 126),(R Z5706 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2547 121),Z6600,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3706,(R (R Z7734 u28 28) u92 92),Z3706,Z3706⟩⟩,⟨⟨(R u7 Z713 7),Z5196,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1754,(R Z5795 u127 127),Z1754,Z1754⟩,⟨Z2913,Z6855,Z2913,Z2913⟩,Z4044⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4475 u42 42) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z997 84),Z5431,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2021 71),Z6112,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3323,Z7173,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z361 71),(R Z4702 u51 51),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1221 84),(R (R Z5614 u42 42) u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2336,(R (R Z6410 u28 28) u92 92),Z2336,Z2336⟩,⟨Z3527,Z7478,Z3527,Z3527⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4941 u102 102),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1572,(R Z5732 u102 102),Z1572,Z1572⟩,⟨Z2651,Z6672,Z2651,Z2651⟩,⟨Z3795,(R (R Z7756 u28 28) u92 92),Z3795,Z3795⟩⟩,⟨⟨Z781,Z5255,Z781,Z781⟩,⟨Z1797,(R Z5839 u117 117),Z1797,Z1797⟩,⟨(R u121 Z2954 121),Z6895,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4104 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4274 u42 42) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),Z5292,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,(R Z5866 u51 51),Z1834,Z1834⟩,⟨(R u57 Z3034 57),(R Z6944 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4553 u42 42) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R (R Z5459 u51 51) u102 102),Z1076,Z1076⟩,⟨(R u121 Z2121 121),Z6208,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3378,(R (R (R Z7252 u28 28) u92 92) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z431 65),Z4782,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5662 u102 102) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2423,(R (R Z6496 u28 28) u92 92),Z2423,Z2423⟩,⟨Z3614,(R (R (R Z7592 u28 28) u92 92) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4999,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R Z1654 u92 92),(R (R (R Z5763 u42 42) u51 51) u106 106),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6770,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3859,(R (R Z7810 u104 104) u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4331 u42 42) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z885 u20 20),(R (R Z5342 u42 42) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1920 u102 102) u117 117),Z5998,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u126 Z3195 126),Z7001,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4583 u42 42) u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1124,(R Z5487 u127 127),Z1124,Z1124⟩,⟨(R u108 Z2224 108),Z6284,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3430,(R (R Z7322 u28 28) u92 92),Z3430,Z3430⟩⟩,⟨⟨(R Z488 u106 106),(R Z4848 u127 127),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1386,Z5687,Z1386,Z1386⟩,⟨(R u46 Z2469 46),(R (R (R Z6552 u28 28) u92 92) u104 104),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3661,(R Z7658 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z683,(R Z5031 u51 51),Z683,Z683⟩,⟨(R u65 Z1701 65),(R (R (R (R Z5779 u42 42) u51 51) u106 106) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6830,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,(R (R Z3935 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4432 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z915,(R (R Z5376 u42 42) u106 106),Z915,Z915⟩,⟨(R u7 Z1984 7),(R (R Z6064 u28 28) u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3302 126),(R (R Z7085 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z4648 u127 127),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1184,Z5592,Z1184,Z1184⟩,⟨(R u108 (R Z2290 u106 106) 108),Z6356,(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,⟨Z3493,(R (R Z7446 u28 28) u92 92),Z3493,Z3493⟩⟩,⟨⟨(R Z540 u79 79),(R Z4888 u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u126 Z1545 126),(R (R (R Z5710 u42 42) u102 102) u106 106),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2564,(R Z6622 u116 116),Z2564,Z2564⟩,⟨Z3750,(R (R (R Z7739 u28 28) u92 92) u116 116),Z3750,Z3750⟩⟩,⟨⟨(R u7 Z720 7),(R Z5203 u51 51),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1762 u106 106),(R Z5819 u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2928 u104 104),(R Z6861 u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩,Z4057⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4502,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5435,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2033,(R (R Z6130 u28 28) u92 92),Z2033,Z2033⟩,⟨Z3328,Z7179,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4708 u51 51) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1226 84),(R Z5624 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2346 u110 110),Z6428,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3550,(R Z7510 u116 116),Z3550,Z3550⟩⟩,⟨⟨Z577,(R Z4951 u127 127),Z577,Z577⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R Z5738 u51 51) u102 102),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2658,(R Z6688 u104 104),Z2658,Z2658⟩,⟨Z3803,(R (R (R Z7762 u28 28) u92 92) u104 104),Z3803,Z3803⟩⟩,⟨⟨Z795,(R Z5262 u102 102),Z795,Z795⟩,⟨Z1805,(R Z5844 u51 51),Z1805,Z1805⟩,⟨(R u121 Z2958 121),Z6910,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4120 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4221,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z800,(R (R Z5274 u42 42) u106 106),Z800,Z800⟩,⟨Z1816,(R Z5854 u51 51),Z1816,Z1816⟩,⟨(R u121 Z2963 121),Z6919,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u84 Z183 84),(R (R (R Z4515 u42 42) u102 102) u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z5442 u127 127),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z2044,(R Z6152 u104 104),Z2044,Z2044⟩,⟨Z3341,Z7196,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z392 1),Z4722,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),(R Z5638 u51 51),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6452,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3568,(R (R Z7525 u28 28) u92 92),Z3568,Z3568⟩⟩,⟨⟨(R u108 Z587 108),Z4979,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5746 u51 51) u102 102) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2664 u116 116),Z6722,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3823,(R Z7777 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4291,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R Z5302 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 Z1859 108),Z5956,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z3059 121),(R (R Z6972 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z262,(R (R Z4562 u42 42) u106 106),Z262,Z262⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5466 u42 42) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2131 u106 106),Z6236,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3386,(R Z7260 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z454,Z4800,Z454,Z454⟩,⟨(R Z1337 u92 92),(R (R (R Z5667 u42 42) u51 51) u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2432,(R Z6516 u104 104),Z2432,Z2432⟩,⟨Z3620,(R Z7616 u116 116),Z3620,Z3620⟩⟩,⟨⟨Z653,(R Z5010 u102 102),Z653,Z653⟩,⟨Z1659,(R (R Z5768 u42 42) u106 106),Z1659,Z1659⟩,⟨(R (R Z2821 u102 102) u117 117),(R Z6777 u116 116),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨Z3864,(R Z7832 u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4352 u51 51),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z897,Z5357,Z897,Z897⟩,⟨(R u46 Z1926 46),(R Z6022 u116 116),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u126 Z3203 126),Z7039,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4602 u51 51),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R Z5498 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2273 108),Z6308,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3446,(R (R Z7359 u28 28) u92 92),Z3446,Z3446⟩⟩,⟨⟨Z493,(R (R (R Z4863 u42 42) u51 51) u106 106),Z493,Z493⟩,⟨(R Z1392 u92 92),(R Z5699 u51 51),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2507,(R (R Z6568 u28 28) u92 92),Z2507,Z2507⟩,⟨Z3689,(R (R Z7691 u28 28) u92 92),Z3689,Z3689⟩⟩,⟨⟨(R Z700 u110 110),(R Z5041 u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1715,(R (R (R Z5784 u42 42) u106 106) u117 117),Z1715,Z1715⟩,⟨Z2885,(R (R (R Z6843 u28 28) u92 92) u104 104),Z2885,Z2885⟩,(R Z4008 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4453 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z942 u20 20) u51 51),(R (R (R Z5381 u42 42) u106 106) u127 127),(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,⟨(R u7 Z1993 7),(R Z6082 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3315 u127 127),(R (R Z7129 u28 28) u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4674 u51 51),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1203 u20 20),(R Z5601 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 Z2297 46),Z6376,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3505,Z7454,Z3505,Z3505⟩⟩,⟨⟨Z546,Z4901,Z546,Z546⟩,⟨(R u29 Z1557 29),(R (R (R Z5715 u42 42) u102 102) u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6644,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3757,(R (R Z7745 u28 28) u92 92),Z3757,Z3757⟩⟩,⟨⟨Z764,(R Z5218 u117 117),Z764,Z764⟩,⟨(R Z1788 u51 51),Z5825,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u57 Z2946 57),(R Z6875 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4082 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4240 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z805 u79 79),Z5283,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1821,(R Z5858 u117 117),Z1821,Z1821⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6923,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4528 u102 102),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u29 Z1032 29),(R Z5449 u51 51),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z2054,Z6180,Z2054,Z2054⟩,⟨Z3355,(R (R Z7217 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z418 65),Z4735,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),(R Z5644 u51 51),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2401,Z6468,Z2401,Z2401⟩,⟨Z3579,Z7533,Z3579,Z3579⟩⟩,⟨⟨(R u29 Z602 29),Z4984,(R u29 Z602 29),(R u29 Z602 29)⟩,⟨Z1634,(R (R (R Z5756 u42 42) u51 51) u106 106),Z1634,Z1634⟩,⟨Z2680,(R (R Z6754 u28 28) u92 92),Z2680,Z2680⟩,⟨Z3829,(R Z7794 u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4308,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z859,(R (R Z5309 u117 117) u127 127),Z859,Z859⟩,⟨Z1879,Z5976,Z1879,Z1879⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6990 u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z269,(R (R Z4567 u42 42) u106 106),Z269,Z269⟩,⟨Z1108,(R (R Z5470 u42 42) u106 106),Z1108,Z1108⟩,⟨(R Z2213 u44 44),Z6252,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3413,Z7294,Z3413,Z3413⟩⟩,⟨⟨Z469,(R (R Z4828 u42 42) u106 106),Z469,Z469⟩,⟨Z1341,(R (R (R Z5671 u42 42) u106 106) u127 127),Z1341,Z1341⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z6536 u28 28) u92 92),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3641,(R Z7641 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z5014 u42 42) u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u1 Z1672 1),(R (R Z5772 u42 42) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2834,Z6812,Z2834,Z2834⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4366 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z903 84),(R Z5362 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u46 Z1933 46),Z6036,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R Z7058 u28 28) u92 92),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4624,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R Z5507 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2277 108),Z6324,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3470,(R Z7372 u104 104),Z3470,Z3470⟩⟩,⟨⟨Z514,(R (R (R Z4867 u42 42) u106 106) u127 127),Z514,Z514⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z5703 u117 117),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R u121 Z2535 121),(R Z6584 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3694,(R Z7716 u116 116),Z3694,Z3694⟩⟩,⟨⟨(R Z704 u110 110),(R Z5048 u51 51),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1736 u42 42),(R (R (R Z5788 u42 42) u106 106) u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6850,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4014⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4468 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z952 84),(R (R Z5408 u51 51) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2016 71),Z6100,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3320,(R (R Z7134 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z342 7),(R Z4698 u51 51),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1208 u20 20),(R (R Z5611 u42 42) u106 106),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2310,Z6400,Z2310,Z2310⟩,⟨Z3521,(R Z7474 u104 104),Z3521,Z3521⟩⟩,⟨⟨Z557,Z4929,Z557,Z557⟩,⟨(R u29 Z1568 29),(R (R Z5728 u102 102) u117 117),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2610 u116 116),Z6664,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3780,(R (R (R Z7752 u28 28) u92 92) u116 116),Z3780,Z3780⟩⟩,⟨⟨Z777,(R Z5246 u127 127),Z777,Z777⟩,⟨Z1793,(R Z5832 u117 117),Z1793,Z1793⟩,⟨(R u121 Z2951 121),Z6889,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4252 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,(R Z5288 u117 117),Z811,Z811⟩,⟨Z1828,(R (R Z5863 u51 51) u117 117),Z1828,Z1828⟩,⟨(R u57 Z3022 57),Z6939,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4546 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z5454 u42 42) u102 102) u106 106),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u57 Z2097 57),(R (R Z6194 u28 28) u92 92),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3373,(R (R Z7248 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z427 65),(R Z4750 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5653 u42 42) u102 102) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2413,(R Z6488 u116 116),Z2413,Z2413⟩,⟨Z3594,(R (R Z7589 u28 28) u92 92),Z3594,Z3594⟩⟩,⟨⟨(R u29 Z618 29),(R (R Z4992 u42 42) u106 106),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1646,(R (R (R Z5760 u42 42) u106 106) u127 127),Z1646,Z1646⟩,⟨Z2735,Z6761,Z2735,Z2735⟩,⟨Z3837,(R Z7803 u104 104),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4322,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,Z5321,Z882,Z882⟩,⟨Z1895,(R (R Z5990 u28 28) u92 92),Z1895,Z1895⟩,⟨(R u108 Z3103 108),(R (R (R Z6996 u28 28) u92 92) u104 104),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z290,(R (R Z4577 u42 42) u106 106),Z290,Z290⟩,⟨Z1119,(R Z5480 u127 127),Z1119,Z1119⟩,⟨(R u108 Z2220 108),Z6268,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3425,(R Z7302 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z480,(R (R Z4839 u42 42) u106 106),Z480,Z480⟩,⟨(R Z1365 u28 28),Z5684,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2456 46),(R (R Z6546 u28 28) u92 92),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3647,(R (R (R Z7650 u28 28) u92 92) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z679,(R (R Z5018 u42 42) u106 106),Z679,Z679⟩,⟨(R u65 Z1695 65),(R (R Z5776 u42 42) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2857,Z6822,Z2857,Z2857⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4429 u42 42) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,(R (R Z5373 u42 42) u106 106),Z908,Z908⟩,⟨(R Z1947 u54 54),Z6052,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7072 u28 28) u92 92),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4636 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),Z5589,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2287 108),(R Z6344 u116 116),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3488,(R Z7418 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z522,Z4876,Z522,Z522⟩,⟨(R u126 Z1541 126),(R Z5707 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2548 121),Z6602,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3716,(R (R Z7735 u28 28) u92 92),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5198 u42 42) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5810 u51 51) u127 127),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R Z2925 u104 104) u116 116),Z6856,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z4476 u42 42) u106 106),Z141,Z141⟩,⟨(R u84 Z999 84),(R Z5432 u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2022 71),Z6120,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3325,Z7175,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z362 71),(R Z4704 u51 51),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1223,(R (R Z5615 u42 42) u106 106),Z1223,Z1223⟩,⟨(R Z2342 u110 110),(R (R Z6412 u28 28) u92 92),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3545,(R Z7482 u104 104),Z3545,Z3545⟩⟩,⟨⟨Z573,(R (R Z4942 u42 42) u106 106),Z573,Z573⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R Z5734 u102 102) u117 117),(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨Z2652,(R Z6680 u104 104),Z2652,Z2652⟩,⟨Z3799,(R (R (R Z7757 u28 28) u92 92) u116 116),Z3799,Z3799⟩⟩,⟨⟨Z782,(R (R (R Z5258 u42 42) u102 102) u106 106),Z782,Z782⟩,⟨Z1799,Z5840,Z1799,Z1799⟩,⟨(R u121 Z2955 121),Z6901,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4275 u42 42) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z5295,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1837,(R (R Z5867 u51 51) u127 127),Z1837,Z1837⟩,⟨(R u121 Z3046 121),Z6945,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4554 u42 42) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R (R Z5460 u102 102) u117 117),Z1077,Z1077⟩,⟨(R u121 Z2123 121),Z6212,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3380,(R (R Z7254 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨Z436,(R Z4783 u127 127),Z436,Z436⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5663 u42 42) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2425,Z6500,Z2425,Z2425⟩,⟨Z3615,(R (R Z7594 u28 28) u92 92),Z3615,Z3615⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R (R Z5002 u42 42) u102 102) u106 106),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R Z1655 u92 92),(R (R (R Z5764 u42 42) u106 106) u117 117),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6771,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3860,(R Z7815 u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4332 u42 42) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z887 u20 20),Z5344,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1921 u102 102) u117 117),Z6002,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u126 Z3197 126),(R Z7007 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4584 u42 42) u106 106),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1125,Z5488,Z1125,Z1125⟩,⟨(R u108 Z2225 108),(R Z6288 u116 116),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3434,(R (R Z7333 u28 28) u92 92),Z3434,Z3434⟩⟩,⟨⟨(R Z489 u106 106),(R (R (R Z4849 u42 42) u102 102) u106 106),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R Z1388 u92 92),(R Z5693 u51 51),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u108 Z2486 108),(R (R Z6560 u28 28) u92 92),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3663,Z7659,Z3663,Z3663⟩⟩,⟨⟨Z684,(R Z5035 u127 127),Z684,Z684⟩,⟨(R u65 Z1703 65),(R (R (R Z5780 u42 42) u51 51) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2876 u87 87) u127 127),(R (R Z6839 u28 28) u92 92),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z3966⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4436,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,(R (R (R Z5377 u42 42) u51 51) u106 106),Z917,Z917⟩,⟨(R u7 Z1986 7),Z6068,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3303 126),(R (R Z7097 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z334,(R Z4656 u51 51),Z334,Z334⟩,⟨Z1191,(R Z5593 u51 51),Z1191,Z1191⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6360,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3498,(R (R Z7447 u28 28) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R Z541 u79 79),(R Z4893 u127 127),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u126 Z1546 126),(R (R (R Z5711 u42 42) u102 102) u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2576,Z6628,Z2576,Z2576⟩,⟨Z3752,(R (R Z7740 u28 28) u92 92),Z3752,Z3752⟩⟩,⟨⟨(R u7 Z722 7),(R Z5207 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5820,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z6867 u116 116),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩,Z4059⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4506,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5437,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z2036,(R (R Z6132 u28 28) u92 92),Z2036,Z2036⟩,⟨Z3333,Z7185,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z368 71),(R Z4709 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1227 84),Z5626,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2347,(R Z6432 u104 104),Z2347,Z2347⟩,⟨Z3551,Z7513,Z3551,Z3551⟩⟩,⟨⟨(R u108 Z579 108),Z4953,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R Z5740 u102 102),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R Z2660 u116 116),(R Z6704 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3805,(R (R (R Z7768 u28 28) u92 92) u116 116),Z3805,Z3805⟩⟩,⟨⟨Z796,(R (R Z5269 u42 42) u106 106),Z796,Z796⟩,⟨Z1808,(R Z5847 u117 117),Z1808,Z1808⟩,⟨(R u121 Z2959 121),(R Z6915 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4194⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35739 ok35739)
