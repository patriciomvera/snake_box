import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s15504 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130514566540247052) (lf 155653) (lf 155653)) (lf 13758931139) (lf 1859795) (lf 105565196386356)) (node (node (lf 954848892909928580) (lf 1130517868833275972) (lf 954848892909928580) (lf 954848892909928580)) (lf 5302214727) (lf 3309863) (lf 6862999537914772619308)) (node (node (lf 58827831877675) (lf 7674512144379207122956) (lf 58827831877675) (lf 58827831877675)) (lf 53332287332377) (lf 3383707) (lf 98963160776756)) (node (lf 4228309031) (lf 135805324288199) (lf 1035944469373550616) (lf 9150539935839179931724))) (node (node (node (lf 2483134469) (lf 138004279394326) (lf 2483134469) (lf 2483134469)) (lf 5973270597) (lf 16712130791) (lf 123157516910646)) (node (node (lf 10404224881745549475850) (lf 1130534362313244752) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 5839167571) (lf 3375445) (lf 7822338316140471222316)) (node (node (lf 97318390292621) (lf 972868784883023894) (lf 97318390292621) (lf 97318390292621)) (lf 52232909840411) (lf 11543085080) (lf 864791190053584950)) (node (lf 4362510361) (lf 136905372803303) (lf 100066027552796) (lf 1080980466318393428))) (node (node (node (lf 42334217805837) (lf 1130514568150859812) (lf 42334217805837) (lf 42334217805837)) (lf 5973352457) (lf 2056379) (lf 126456722931776)) (node (node (lf 2885984291) (lf 972867685371379720) (lf 2885984291) (lf 2885984291)) (lf 121510599237781) (lf 3408225) (lf 7084369478396991160372)) (node (node (lf 62126769446957) (lf 972886377069330494) (lf 62126769446957) (lf 62126769446957)) (lf 6376087631) (lf 954857684640038936) (lf 954863183674900534)) (node (lf 4094124085) (lf 62129856929895) (lf 7084360458003596869660) (lf 1080987063388209242))) (node (node (node (lf 14161191059) (lf 1130534359763107882) (lf 14161191059) (lf 14161191059)) (lf 12249124497688531386436) (lf 3178761) (lf 126458199326806)) (node (node (lf 12148056227) (lf 972891874627551240) (lf 12148056227) (lf 12148056227)) (lf 135254427492562) (lf 3252619) (lf 7822338320538517733428)) (node (node (lf 12550856883) (lf 1044943972181196870) (lf 12550856883) (lf 12550856883)) (lf 15504007363) (lf 100061598367768) (lf 864793390150582330)) (node (lf 1581232) (lf 132507191877809) (lf 8486511165991677591580) (lf 16844832776)))) (node (node (node (node (lf 548899) (lf 137998642167828) (lf 548899) (lf 548899)) (lf 13758931077) (lf 991349) (lf 12080332852)) (node (node (lf 47832447000599) (lf 1130517868967493702) (lf 47832447000599) (lf 47832447000599)) (lf 7449731143) (lf 3309873) (lf 810742498040643628)) (node (node (lf 90068884532267569981440010) (lf 882782497342144524) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 6510288921) (lf 3506559) (lf 9150593965840568942644)) (node (lf 12282380454) (lf 9076870068535266394310) (lf 1035945568885194776) (lf 1008918473831350348))) (node (node (node (lf 11074183301) (lf 138000520839194) (lf 11074183301) (lf 11074183301)) (lf 7047094343) (lf 16577781943) (lf 136351656640566)) (node (node (lf 1286173) (lf 138004682096734) (lf 1286173) (lf 1286173)) (lf 14295916739) (lf 3490133) (lf 9150503889449974857772)) (node (node (lf 95119165653132) (lf 972886377069330454) (lf 95119165653132) (lf 95119165653132)) (lf 1558295504352788506) (lf 12885426200) (lf 7822338321638029361206)) (node (lf 1531963) (lf 61030211084331) (lf 116558702215196) (lf 1035944469642133588))) (node (node (node (lf 112160656171140) (lf 1130500274633703462) (lf 112160656171140) (lf 112160656171140)) (lf 58829979623499) (lf 2048220) (lf 116561923440716)) (node (node (lf 11208532131) (lf 891820483057057800) (lf 11208532131) (lf 11208532131)) (lf 990910679573217428) (lf 3514795) (lf 8264961099116549947444)) (node (node (lf 11216124835161333678096) (lf 8560181070686570725444) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 193520556769360) (lf 1035922479140667416) (lf 8265105215404137693238)) (node (lf 4362575917) (lf 16108085478) (lf 7822239228152575868956) (lf 1117015860944126048))) (node (node (node (lf 29139004497941) (lf 138000521216048) (lf 29139004497941) (lf 29139004497941)) (lf 114912724082829) (lf 3244303) (lf 16107044954)) (node (node (lf 12148056197) (lf 1044953867785797640) (lf 12148056197) (lf 12148056197)) (lf 1777753) (lf 3449251) (lf 8855355988668131672116)) (node (node (lf 12550824083) (lf 972891875030270032) (lf 12550824083) (lf 12550824083)) (lf 15637979301) (lf 1080963973643681816) (lf 963872580879171642)) (node (lf 6644392003) (lf 974947) (lf 102266124582956) (lf 138002668584968)))) (node (node (node (node (lf 1597573) (lf 137999849668630) (lf 1597573) (lf 1597573)) (lf 6912925767) (lf 991351) (lf 131953475846196)) (node (node (lf 1677910037) (lf 138002266046538) (lf 1677910037) (lf 1677910037)) (lf 7583965261) (lf 3277119) (lf 7822239236948668891180)) (node (node (lf 12483657899) (lf 7969930265536739541004) (lf 12483657899) (lf 12483657899)) (lf 136904298930391) (lf 819740897712504856) (lf 7527109351664846848054)) (node (lf 16510279846) (lf 9076870068535266164902) (lf 136347495645208) (lf 9150621000632472748108))) (node (node (node (lf 188423) (lf 138002265882650) (lf 188423) (lf 188423)) (lf 7047012361) (lf 8121147497) (lf 12483117114)) (node (node (lf 14832345237) (lf 936825693675814920) (lf 14832345237) (lf 14832345237)) (lf 963886882651390098) (lf 3424599) (lf 94565114265644)) (node (node (lf 4228259887) (lf 7674737337554715590692) (lf 4228259887) (lf 4228259887)) (lf 14832804045) (lf 737304) (lf 8486421108292781178934)) (node (lf 34638576050203) (lf 13355929156955920744490) (lf 136349911810076) (lf 117654858448982))) (node (node (node (lf 9961593105863934033926) (lf 137999850127398) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 99740291233317385788735498) (lf 210014640652382) (lf 131955086458956)) (node (node (lf 11476983971) (lf 1044942872669356040) (lf 11476983971) (lf 11476983971)) (lf 1761367) (lf 3457387) (lf 8855274923874838855732)) (node (node (lf 16107700401) (lf 8560226106682844512324) (lf 16107700401) (lf 16107700401)) (lf 15101272273) (lf 963869282075574296) (lf 1035927976699183158)) (node (lf 4094009373) (lf 16108085478) (lf 8486421093999130017820) (lf 16845283422))) (node (node (node (lf 99516339626131) (lf 138001997414462) (lf 99516339626131) (lf 99516339626131)) (lf 121509793800333) (lf 3227927) (lf 131956428636256)) (node (node (lf 10847144912193109417990) (lf 666609712409772044) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 48934106603545) (lf 3219847) (lf 8486457135990288580660)) (node (node (lf 93091568025196665124454420) (lf 8781695128555888640080) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 15168209060) (lf 954875276826345496) (lf 8265096213702441074752)) (node (lf 15235326147) (lf 13651122103079349665842) (lf 11543461932) (lf 138004682096648)))) (node (node (node (node (lf 106663500726404) (lf 138001997414422) (lf 106663500726404) (lf 106663500726404)) (lf 15436669122) (lf 974903) (lf 112162400469046)) (node (node (lf 1677893641) (lf 1130522267685158992) (lf 1677893641) (lf 1677893641)) (lf 131956429430988) (lf 3195211) (lf 7084387488397454164012)) (node (node (lf 26941055131661) (lf 7969876226739257507860) (lf 26941055131661) (lf 26941055131661)) (lf 1117015867454570708) (lf 85767946993688) (lf 9150422830154240180278)) (node (lf 8120623157) (lf 8121032807) (lf 126450951569432) (lf 8265105231896812109908))) (node (node (node (lf 9739988966106397196292) (lf 138004682096666) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7047159877) (lf 16712122600) (lf 116561118134336)) (node (node (lf 15101075613) (lf 4160929800) (lf 15101075613) (lf 15101075613)) (lf 12544308436063486509076) (lf 3473755) (lf 1035922479409578028)) (node (node (lf 4228243495) (lf 972870983906476074) (lf 4228243495) (lf 4228243495)) (lf 53332690034775) (lf 16107044888) (lf 7896161326730020814902)) (node (lf 16778748082) (lf 7584194637) (lf 8855211860285916020764) (lf 8855446079352376918102))) (node (node (node (lf 5435957257) (lf 1130512369530224682) (lf 5435957257) (lf 5435957257)) (lf 44535388921925) (lf 3260675) (lf 123159530176596)) (node (node (lf 15235113123) (lf 108857959956488) (lf 15235113123) (lf 15235113123)) (lf 103367511432038939215151126) (lf 3457393) (lf 8265006135112823734324)) (node (node (lf 12282405043) (lf 936857580453101638) (lf 12282405043) (lf 12282405043)) (lf 7181459491) (lf 837769590141796376) (lf 1035927976967716918)) (node (lf 11732417495893935570990) (lf 13577312605488510992432) (lf 963856088204754972) (lf 137999715434504))) (node (node (node (lf 117108525670533) (lf 16845094974) (lf 117108525670533) (lf 117108525670533)) (lf 990904631520952460) (lf 3277083) (lf 136354877866086)) (node (node (lf 15436406946) (lf 6493920523659648335884) (lf 15436406946) (lf 15436406946)) (lf 5973401625) (lf 3441021) (lf 963869282344288308)) (node (lf 99517749035156) (lf 108203214782563847118798918) (lf 112157300195352) (lf 1116998268758081600)) (node (lf 8338874188302428700867) (lf 2023603) (lf 131952938975276) (lf 1130500272888872972))))) (node (node (node (node (node (lf 286725) (lf 137998105296908) (lf 286725) (lf 286725)) (lf 14295802051) (lf 1859763) (lf 112162266251316)) (node (node (lf 954862087519248530) (lf 138001863393348) (lf 954862087519248530) (lf 954862087519248530)) (lf 6375989323) (lf 3195179) (lf 7084360466799689891884)) (node (node (lf 90067113590792198824411146) (lf 666609716973174796) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 8120901717) (lf 3408255) (lf 8486511179185817124916)) (node (lf 4228309015) (lf 127008828350631) (lf 1117009263874179096) (lf 8486466156383682871372))) (node (node (node (lf 10000375941) (lf 138004682096662) (lf 10000375941) (lf 10000375941)) (lf 7047012421) (lf 16712130775) (lf 126456051843126)) (node (node (lf 10404368996933625331722) (lf 138003205570648) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 6107603027) (lf 3391829) (lf 8265060173910305767468)) (node (node (lf 95119232770189) (lf 118753161887766) (lf 95119232770189) (lf 95119232770189)) (lf 50033349713947) (lf 12080021528) (lf 8486367065097252634678)) (node (lf 8120705077) (lf 16712081641) (lf 102265050841116) (lf 1117009263874228308))) (node (node (node (lf 95118293049477) (lf 137999715909668) (lf 95118293049477) (lf 95118293049477)) (lf 7047094281) (lf 892989) (lf 12885770304)) (node (node (lf 2886000675) (lf 108856349278216) (lf 2886000675) (lf 2886000675)) (lf 119311307415701) (lf 3440993) (lf 7527091336166825705524)) (node (node (lf 11215908654132681342992) (lf 972891874627551294) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1585320401457315920) (lf 963864884028997656) (lf 8855392018564662329398)) (node (lf 4094124077) (lf 7584211051) (lf 810733700873879580) (lf 1117015860944044122))) (node (node (node (lf 115460667506835) (lf 138000520953904) (lf 115460667506835) (lf 115460667506835)) (lf 12249124496039062568972) (lf 3293449) (lf 136353804124246)) (node (node (lf 99517413499013) (lf 114355518177288) (lf 99517413499013) (lf 99517413499013)) (lf 1108004270019068102) (lf 3375481) (lf 8265060178308352278580)) (node (node (lf 12282388643) (lf 8781695123058330501190) (lf 12282388643) (lf 12282388643)) (lf 15504007331) (lf 1008906378532012056) (lf 9150449853951027707962)) (node (lf 1597507) (lf 132506789224625) (lf 8855473069064303984668) (lf 138001863180296)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1130534358286712852) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 14295801989) (lf 958549) (lf 123157382692916)) (node (node (lf 10256632912558071889926) (lf 138001997611078) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 7449862223) (lf 3522869) (lf 8855247897879028072492)) (node (node (lf 102815948431523) (lf 909804095509020684) (lf 102815948431523) (lf 102815948431523)) (lf 8120901657) (lf 1117015860944044039) (lf 8855473082258443518004)) (node (lf 135252212596902) (lf 9076870068535266394278) (lf 1117010363385823256) (lf 8855446073854818779212))) (node (node (node (lf 13221666949) (lf 16844832794) (lf 13221666949) (lf 13221666949)) (lf 5436399625) (lf 16577650871) (lf 105565599039546)) (node (node (lf 15944730714125) (lf 666609712007053320) (lf 15944730714125) (lf 15944730714125)) (lf 14295916691) (lf 3539285) (lf 954857685043019820)) (node (node (lf 96768634421388) (lf 936859778536783894) (lf 96768634421388) (lf 96768634421388)) (lf 15101305045) (lf 13690830872) (lf 7896125297933001785398)) (node (lf 34638710399003) (lf 61030076801099) (lf 123155772080156) (lf 1080980466318524500))) (node (node (node (lf 112161729912964) (lf 137999849865254) (lf 112161729912964) (lf 112161729912964)) (lf 58829979607107) (lf 7986864223) (lf 123158993305676)) (node (node (lf 11476967587) (lf 909834881834975240) (lf 11476967587) (lf 11476967587)) (lf 972894631594852500) (lf 3539303) (lf 8486322028001467220020)) (node (node (lf 132504104607917) (lf 8781541999571487998020) (lf 132504104607917) (lf 132504104607917)) (lf 123709890961617) (lf 1116987273641295896) (lf 8486466144289054965814)) (node (lf 4362575901) (lf 16108085478) (lf 8486322014807327686684) (lf 9150666047623862812768))) (node (node (node (lf 46731190542357) (lf 1130531061630828592) (lf 46731190542357) (lf 46731190542357)) (lf 112713566560397) (lf 3260687) (lf 16643981402)) (node (node (lf 810742502000967812) (lf 1071975465952673800) (lf 810742502000967812) (lf 810742502000967812)) (lf 53332287348821) (lf 3473785) (lf 9150503893848021368884)) (node (node (lf 1482805) (lf 8560262142076933308496) (lf 1482805) (lf 1482805)) (lf 15571108036) (lf 1116992771199516696) (lf 1008908577555562554)) (node (lf 13356277955) (lf 974931) (lf 105564659515436) (lf 138003205521416)))) (node (node (node (node (lf 1335443) (lf 138000118136854) (lf 1335443) (lf 1335443)) (lf 98531217821735768159698950) (lf 8121147447) (lf 136351522422836)) (node (node (lf 1677910025) (lf 1130531063375659082) (lf 1677910025) (lf 1677910025)) (lf 62128917192781) (lf 3547567) (lf 819749696221659180)) (node (node (lf 102266125508770) (lf 8560226075896518934540) (lf 102266125508770) (lf 102266125508770)) (lf 136904298930389) (lf 918820090991050776) (lf 7896044233139708969014)) (node (lf 135252212596902) (lf 9076870067985174806694) (lf 1035951066443415576) (lf 1080976068272013388))) (node (node (node (lf 319495) (lf 138002668584986) (lf 319495) (lf 319495)) (lf 5973352517) (lf 8121032793) (lf 131953878499386)) (node (node (lf 121506572181645) (lf 81365337014280) (lf 121506572181645) (lf 121506572181645)) (lf 12544308436063486623812) (lf 3490135) (lf 1116987273641672748)) (node (node (lf 3154468903) (lf 7969885242734605287460) (lf 3154468903) (lf 3154468903)) (lf 14832803997) (lf 15033171992) (lf 918834386655871030)) (node (lf 32439015923739) (lf 7584194667) (lf 6641602571436743295004) (lf 1080981565830021206))) (node (node (node (lf 1140957193) (lf 1130534359494672422) (lf 1140957193) (lf 1140957193)) (lf 13691871426) (lf 210014640652350) (lf 136353133035596)) (node (node (lf 12013854883) (lf 1071964470836232200) (lf 12013854883) (lf 12013854883)) (lf 52232775720983) (lf 3285391) (lf 7527136372163099492404)) (node (node (lf 3691421747) (lf 8560262135479863541828) (lf 3691421747) (lf 3691421747)) (lf 123709823844560) (lf 1008905279020367896) (lf 1080963973643976758)) (node (lf 4362592315) (lf 1958118) (lf 9150503880653881835548) (lf 137998104625160))) (node (node (node (lf 117108525670547) (lf 138002265882686) (lf 117108525670547) (lf 117108525670547)) (lf 990906280989769924) (lf 3293463) (lf 136354475212896)) (node (node (lf 88859811120685952352403462) (lf 6051198665889813790732) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6510288983) (lf 3375485) (lf 954862084163272756)) (node (node (lf 99517816152213) (lf 1044953867785846872) (lf 99517816152213) (lf 99517816152213)) (lf 15570862244) (lf 963882476215304216) (lf 9150539929242110165056)) (node (lf 13624729795) (lf 2056439) (lf 123156845821996) (lf 137998104707084)))) (node (node (node (node (lf 1409359877) (lf 138002265882646) (lf 1409359877) (lf 1409359877)) (lf 15436792007) (lf 7986798679) (lf 116560447045686)) (node (node (lf 5972893717) (lf 114357061795920) (lf 5972893717) (lf 5972893717)) (lf 15034097868) (lf 3391821) (lf 837764095804915756)) (node (node (lf 59926672416811) (lf 7969885233938512265236) (lf 59926672416811) (lf 59926672416811)) (lf 136354006221012) (lf 1035913683047514136) (lf 7527136373262611120182)) (node (lf 4362526745) (lf 8121098345) (lf 1080990361923141656) (lf 8486466160781729382484))) (node (node (node (lf 221195) (lf 137999715647524) (lf 221195) (lf 221195)) (lf 5973254153) (lf 16712122584) (lf 117660629778496)) (node (node (lf 15033958556) (lf 118753161560072) (lf 15033958556) (lf 15033958556)) (lf 121510330785989) (lf 3490139) (lf 8855473077860397006892)) (node (node (lf 7449468967) (lf 7969930282029413957674) (lf 7449468967) (lf 7449468967)) (lf 6510338139) (lf 16643981336) (lf 954863182601158710)) (node (lf 16778748074) (lf 7584194605) (lf 9150359765465805717532) (lf 9150593984532266614870))) (node (node (node (lf 1812111379) (lf 1130514568553513002) (lf 1812111379) (lf 1812111379)) (lf 44535388921869) (lf 3293443) (lf 126458065109076)) (node (node (lf 8338730055520019054755) (lf 1044943972181000200) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103367511405016791359471638) (lf 3482023) (lf 8486367063997741006900)) (node (node (lf 12550840499) (lf 8560226107782356140102) (lf 12550840499) (lf 12550840499)) (lf 1892579) (lf 918834384642424856) (lf 8855473083357955145782)) (node (lf 1581121) (lf 13577312604388730732592) (lf 8486466129995403804700) (lf 137999849668616))) (node (node (node (lf 117110136348821) (lf 138004279394366) (lf 117110136348821) (lf 117110136348821)) (lf 990906280989720716) (lf 3391773) (lf 16107044970)) (node (node (lf 15436529831) (lf 666609714825691148) (lf 15436529831) (lf 15436529831)) (lf 66526426882073) (lf 3473789) (lf 8486466143189543338036)) (node (lf 12148048020) (lf 128108608643239) (lf 1080976068271767576) (lf 8486457149184428113996)) (node (lf 1613893) (lf 2056419) (lf 136350985551916) (lf 137998105034764))))) (node (node (node (node (node (lf 286739) (lf 1130534357749841932) (lf 286739) (lf 286739)) (lf 14295867589) (lf 1728691) (lf 116560312827956)) (node (node (lf 7822230220957683957892) (lf 1130534361507938372) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7449731147) (lf 3309867) (lf 7527082324569524437036)) (node (node (lf 90068884478223274941366282) (lf 8559955859918876213260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 5973385241) (lf 3441023) (lf 1008905279691817012)) (node (lf 3691307031) (lf 135805726941383) (lf 117653784674328) (lf 1080976068271882316))) (node (node (node (lf 11074117765) (lf 137999849668634) (lf 11074117765) (lf 11074117765)) (lf 4765294601) (lf 16712130743) (lf 12214681654)) (node (node (lf 10404369013426366930954) (lf 1130534362850115672) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 6107619411) (lf 3424597) (lf 918828889097732140)) (node (node (lf 97318390243469) (lf 909834881834975254) (lf 97318390243469) (lf 97318390243469)) (lf 1558297154224275530) (lf 12214255640) (lf 864791191127326774)) (node (lf 8120606745) (lf 136355549880550) (lf 105563585773596) (lf 8855446078252865290324))) (node (node (node (lf 112711552966797) (lf 1130534359360454692) (lf 112711552966797) (lf 112711552966797)) (lf 7047159817) (lf 208914994790460) (lf 131954281152576)) (node (node (lf 3422904355) (lf 114354578505736) (lf 3422904355) (lf 3422904355)) (lf 121510330671253) (lf 3473761) (lf 7822239241346715402292)) (node (node (lf 11216124826914795126800) (lf 7674737355146901635140) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 193520556818520) (lf 94564040146968) (lf 9150539923744552026166)) (node (lf 4094124061) (lf 7584211047) (lf 8486313007608072929308) (lf 8855473106447699329120))) (node (node (node (lf 1220629) (lf 1130512369932877872) (lf 1220629) (lf 1220629)) (lf 12249124497688531337228) (lf 3162383) (lf 15033172058)) (node (node (lf 12148121765) (lf 1044949469739221000) (lf 12148121765) (lf 12148121765)) (lf 135254427492550) (lf 3408249) (lf 8486421107193269551156)) (node (node (lf 12282388627) (lf 7969930299621600002122) (lf 12282388627) (lf 12282388627)) (lf 15638225093) (lf 1035927976698888216) (lf 918836584605384762)) (node (lf 5033746499) (lf 132507124957392) (lf 98967589650476) (lf 138001997414408)))) (node (node (node (node (lf 1204357) (lf 16844537878) (lf 1204357) (lf 1204357)) (lf 954875284410613892) (lf 958517) (lf 126455917625396)) (node (node (lf 10256777027746147745798) (lf 1130531063107223622) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1712209) (lf 3359035) (lf 9150395803058917769260)) (node (node (lf 102266125508770) (lf 936825693675896844) (lf 102266125508770) (lf 102266125508770)) (lf 123709622509781) (lf 1117015860944044043) (lf 1116991671688314932)) (node (lf 16510279858) (lf 8781695141208057757862) (lf 123151745499160) (lf 9150593979034708475980))) (node (node (node (lf 13221798021) (lf 138001863180314) (lf 13221798021) (lf 13221798021)) (lf 7047159879) (lf 1117028512710705334) (lf 116560715481146)) (node (node (lf 1279055281468424212) (lf 882782497342062600) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 14430134467) (lf 3359063) (lf 954857686116761644)) (node (node (lf 3288719403) (lf 118753564753942) (lf 3288719403) (lf 3288719403)) (lf 15101305037) (lf 14227767320) (lf 918834385582129206)) (node (lf 33539064422427) (lf 61030076604459) (lf 126454307012636) (lf 1117009263874359380))) (node (node (node (lf 112161730035853) (lf 1130512369261789222) (lf 112161730035853) (lf 112161730035853)) (lf 99740291179273090748661770) (lf 7986864191) (lf 126457528238156)) (node (node (lf 12013838499) (lf 936856480001851400) (lf 12013838499) (lf 12013838499)) (lf 990909030104334484) (lf 3359083) (lf 8855256909476329340980)) (node (node (lf 12886352044) (lf 7969903274725300846660) (lf 12886352044) (lf 12886352044)) (lf 15101305049) (lf 918833285130780696) (lf 8855401025763917086774)) (node (lf 4094074925) (lf 16108085478) (lf 8855256896282189807644) (lf 138000521404464))) (node (node (node (lf 46732801155093) (lf 1130534360165761072) (lf 46732801155093) (lf 46732801155093)) (lf 121510062301381) (lf 3293455) (lf 126458870415456)) (node (node (lf 10846928735012479320070) (lf 127550328913928) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 5973401685) (lf 3506553) (lf 954862083089530932)) (node (node (lf 4094074901) (lf 8781623070961850581072) (lf 4094074901) (lf 4094074901)) (lf 15571108004) (lf 102261695397912) (lf 102261695660090)) (node (lf 13624713411) (lf 811091) (lf 112161729380396) (lf 16845094920)))) (node (node (node (node (lf 1597587) (lf 138000520839190) (lf 1597587) (lf 1597587)) (lf 127008023044291) (lf 974951) (lf 102266795671606)) (node (node (lf 48929945346057) (lf 1130534361910591562) (lf 48929945346057) (lf 48929945346057)) (lf 7584096337) (lf 3211591) (lf 8264961094718503436332)) (node (node (lf 12483649698) (lf 81368021385236) (lf 12483649698) (lf 12483649698)) (lf 1117015867454570708) (lf 954848888546885656) (lf 837769592289312822)) (node (lf 4362526773) (lf 1908841) (lf 1080987063388209176) (lf 1117004865827848268))) (node (node (node (lf 581639) (lf 16845094938) (lf 581639) (lf 581639)) (lf 7047094341) (lf 13872496543863466164312) (lf 136351925076026)) (node (node (lf 1581213) (lf 81368021368840) (lf 1581213) (lf 1581213)) (lf 12544308436063486623764) (lf 3359067) (lf 1008900881645305900)) (node (node (lf 4228243499) (lf 7969930278730879074340) (lf 4228243499) (lf 4228243499)) (lf 14832738461) (lf 15435874328) (lf 8855355989767643299894)) (node (lf 11584834534455804051498) (lf 7315742797) (lf 6862963500321660567580) (lf 1117010363385856086))) (node (node (node (lf 5435957261) (lf 1130500274902138922) (lf 5435957261) (lf 5435957261)) (lf 1671371) (lf 210014640521278) (lf 117661971955796)) (node (node (lf 15235080355) (lf 936857579513495560) (lf 15235080355) (lf 15235080355)) (lf 52232641372183) (lf 3375473) (lf 7822284277342989189172)) (node (node (lf 3959857203) (lf 8781623064364780814404) (lf 3959857203) (lf 3959857203)) (lf 7181492323) (lf 1035926877187244056) (lf 8486511180285328752694)) (node (lf 4362592311) (lf 1974385) (lf 8486457122796149047324) (lf 16844505096))) (node (node (node (lf 117110136283283) (lf 138002668585022) (lf 117110136283283) (lf 117110136283283)) (lf 936861435992506508) (lf 3195163) (lf 15435907174)) (node (node (lf 127005875298467) (lf 6124985642184786214924) (lf 127005875298467) (lf 127005875298467)) (lf 53332287348761) (lf 3391869) (lf 8855392017465150701620)) (node (lf 12148162724) (lf 1892455) (lf 1008918473160097816) (lf 1116998268757950528)) (node (lf 14161600707) (lf 2023651) (lf 126455380754476) (lf 137998104739852)))) (node (node (node (node (lf 2483101701) (lf 138002668584982) (lf 2483101701) (lf 2483101701)) (lf 126458200121538) (lf 7986798647) (lf 117659958689846)) (node (node (lf 5972893705) (lf 138002668699728) (lf 5972893705) (lf 5972893705)) (lf 16107839692) (lf 3457357) (lf 8855274919476792344620)) (node (node (lf 24741897609229) (lf 7969930269934786052116) (lf 24741897609229) (lf 24741897609229)) (lf 136354476007638) (lf 1080949679992307736) (lf 7822284278442500816950)) (node (lf 8120705079) (lf 16175145191) (lf 94568469331996) (lf 9150548947436481200212))) (node (node (node (lf 352267) (lf 1130511269615927332) (lf 352267) (lf 352267)) (lf 7046995977) (lf 136905708339416) (lf 12885639232)) (node (node (lf 1335331) (lf 891802890870751240) (lf 1335331) (lf 1335331)) (lf 117112149942421) (lf 3318163) (lf 1080958476085968940)) (node (node (lf 7449600047) (lf 8560226092389193351210) (lf 7449600047) (lf 7449600047)) (lf 6510338135) (lf 819749693805658136) (lf 8265096208204882935862)) (node (lf 137451504287914) (lf 7315497005) (lf 6715425576528734748700) (lf 8855473100950141190230))) (node (node (node (lf 1812127763) (lf 1130517867088445482) (lf 1812127763) (lf 1812127763)) (lf 42336231399437) (lf 3318163) (lf 14227947604)) (node (node (lf 1351717) (lf 1071965570347876360) (lf 1351717) (lf 1351717)) (lf 1108004270019068102) (lf 3506545) (lf 864790091615698996)) (node (node (lf 12148170915) (lf 8560262136579375169606) (lf 12148170915) (lf 12148170915)) (lf 1859779) (lf 954863182198259736) (lf 1080963973644107830)) (node (lf 4362592317) (lf 132507192074449) (lf 1035913683048022044) (lf 138000118136840))) (node (node (node (lf 117110136283269) (lf 138004682096702) (lf 117110136283269) (lf 117110136283269)) (lf 5436465227) (lf 3162407) (lf 16643981418)) (node (node (lf 126456052375714) (lf 7231790286609372577804) (lf 126456052375714) (lf 126456052375714)) (lf 6510288981) (lf 3506557) (lf 1008905279020679220)) (node (lf 1499191) (lf 131407277777095) (lf 963886874261880856) (lf 954875278302806092)) (node (lf 5704884293) (lf 2056403) (lf 100067638165556) (lf 1130511268005314572))))) (node (node (node (node (node (lf 548883) (lf 137998641578004) (lf 548883) (lf 548883)) (lf 117111747289221) (lf 1126035161941164210) (lf 117659824472116)) (node (node (lf 954862087519248516) (lf 1130514570432561222) (lf 954862087519248516) (lf 954862087519248516)) (lf 6375989319) (lf 3178801) (lf 7822230229749414133804)) (node (node (lf 90068884532267570048622602) (lf 8781316788803793485836) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 8120967257) (lf 3473791) (lf 8855446060660679245876)) (node (lf 34638307581975) (lf 131407143297191) (lf 1008923970718318616) (lf 1117004865827717196))) (node (node (node (lf 13221601413) (lf 138000118136858) (lf 13221601413) (lf 13221601413)) (lf 5973352519) (lf 16577781975) (lf 131953610063926)) (node (node (lf 10404369013426299748362) (lf 138004279394398) (lf 10404369013426299748362) (lf 10404369013426299748362)) (lf 14430150867) (lf 3473749) (lf 8855355984270085161004)) (node (node (lf 96768634470540) (lf 936856480001851414) (lf 96768634470540) (lf 96768634470540)) (lf 1558297154224275482) (lf 12482723864) (lf 9150449851752004452406)) (node (lf 8120705049) (lf 61030211084363) (lf 112160655638556) (lf 9150593983432754987092))) (node (node (node (lf 94568470126724) (lf 1130496976098770982) (lf 94568470126724) (lf 94568470126724)) (lf 1663051) (lf 2056413) (lf 136352327729216)) (node (node (lf 6644129827) (lf 118753161887752) (lf 6644129827) (lf 6644129827)) (lf 990910679573217476) (lf 3490145) (lf 7896026217641687826484)) (node (node (lf 91882494649641645491191824) (lf 7969885260326791331908) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 193520556818512) (lf 1008900880973791256) (lf 963870381855916086)) (node (lf 4362575925) (lf 7449960551) (lf 9150395794262824747036) (lf 1080987063388291168))) (node (node (node (lf 46732801122323) (lf 1130514568956166192) (lf 46732801122323) (lf 46732801122323)) (lf 114912724082885) (lf 3211535) (lf 868442)) (node (node (lf 11611185285) (lf 118753564753928) (lf 11611185285) (lf 11611185285)) (lf 135254360342726) (lf 3424633) (lf 918833287144243252)) (node (node (lf 12550824099) (lf 8560226109981379395658) (lf 12550824099) (lf 12550824099)) (lf 15638225061) (lf 100062672109592) (lf 918836585679126586)) (node (lf 5570650179) (lf 132506722107568) (lf 100067101294636) (lf 138002265882632)))) (node (node (node (node (lf 1335429) (lf 137999715434518) (lf 1335429) (lf 1335429)) (lf 1630279) (lf 2023543) (lf 12080463924)) (node (node (lf 10256777044238822162438) (lf 1130534361642156102) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 6510223437) (lf 3391803) (lf 7527091331768779194412)) (node (node (lf 11544125602) (lf 7969876222341210996748) (lf 11544125602) (lf 11544125602)) (lf 136903762043093) (lf 10469212184) (lf 7084387493895012302902)) (node (lf 135252212596902) (lf 9076843046387410583718) (lf 126450683035672) (lf 8855473095452583051340))) (node (node (node (lf 73735) (lf 138001997414426) (lf 73735) (lf 73735)) (lf 5973270537) (lf 2039929) (lf 12482986042)) (node (node (lf 10537312397) (lf 909804095508938760) (lf 10537312397) (lf 10537312397)) (lf 14430134419) (lf 3408215) (lf 9150539918246993887276)) (node (node (lf 3288719399) (lf 118753564753946) (lf 3288719399) (lf 3288719399)) (lf 15101304989) (lf 14362001432) (lf 8265060179407863906358)) (node (lf 34638576115739) (lf 13355938164705535475786) (lf 10469851164) (lf 1035945568885227606))) (node (node (node (lf 385041) (lf 1130514568285077542) (lf 385041) (lf 385041)) (lf 99740291233317385855918090) (lf 7449862207) (lf 13691076684)) (node (node (lf 15235063971) (lf 972885277557686280) (lf 15235063971) (lf 15235063971)) (lf 990910679573102740) (lf 3391851) (lf 7084387492795500675124)) (node (node (lf 16107577516) (lf 7969930296323065118788) (lf 16107577516) (lf 16107577516)) (lf 15101305041) (lf 954862082686615576) (lf 1008906378532306998)) (node (lf 4094074909) (lf 1966319) (lf 9150449837458353291292) (lf 16845283390))) (node (node (node (lf 46732801187861) (lf 138001863180350) (lf 46732801187861) (lf 46732801187861)) (lf 114912724033677) (lf 3162391) (lf 15033253984)) (node (node (lf 10847144907794593103878) (lf 666609712141336588) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 66526426882133) (lf 3187075) (lf 8265096207105371308084)) (node (node (lf 3557072917) (lf 1044949469739335760) (lf 3557072917) (lf 3557072917)) (lf 127558517031076) (lf 954868679756480536) (lf 9150503900445091135552)) (node (lf 14161584323) (lf 679987) (lf 116559775957036) (lf 138004279394312)))) (node (node (node (node (lf 1597603) (lf 16844832790) (lf 1597603) (lf 1597603)) (lf 14362927298) (lf 974935) (lf 105565330604086)) (node (node (lf 5972893719) (lf 972891876573773904) (lf 5972893719) (lf 5972893719)) (lf 132506252353741) (lf 3227975) (lf 819749697295401004)) (node (node (lf 1417261) (lf 972858889278242836) (lf 1417261) (lf 1417261)) (lf 123159866687700) (lf 963856087935844376) (lf 837769593363054646)) (node (lf 3691421721) (lf 7584161895) (lf 1117015860944044056) (lf 9150666036628746534988))) (node (node (node (lf 1677860873) (lf 138004279394330) (lf 1677860873) (lf 1677860873)) (lf 5436383241) (lf 136905708339416) (lf 112163071557696)) (node (node (lf 1843393) (lf 972858889278226440) (lf 1843393) (lf 1843393)) (lf 12544308434414017740820) (lf 3391835) (lf 9150593961442522431532)) (node (node (lf 7449468971) (lf 972868784883220518) (lf 7449468971) (lf 7449468971)) (lf 1008927826794610844) (lf 868376) (lf 9150503894947532996662)) (node (lf 11584834534455804051482) (lf 7315742765) (lf 7084324429206577840156) (lf 8486511197877514797142))) (node (node (node (lf 3288473609) (lf 138000118300714) (lf 3288473609) (lf 3288473609)) (lf 1663170) (lf 3195139) (lf 14227816532)) (node (node (lf 12013887651) (lf 972886377069330440) (lf 12013887651) (lf 12013887651)) (lf 103367511432038939215151174) (lf 3408241) (lf 864790090541957172)) (node (node (lf 3959873587) (lf 7969930297422576746566) (lf 3959873587) (lf 3959873587)) (lf 7181459523) (lf 1116991671687872536) (lf 9150593966940080570422)) (node (lf 4228341815) (lf 13577312605488510992464) (lf 9150539909450900865052) (lf 16844537864))) (node (node (node (lf 99516339626117) (lf 138003205521470) (lf 99516339626117) (lf 99516339626117)) (lf 990906280989769868) (lf 3244315) (lf 131956831289446)) (node (node (lf 12215181474) (lf 6272559594774731063308) (lf 12215181474) (lf 12215181474)) (lf 8120901719) (lf 3416479) (lf 9150539922645040398388)) (node (lf 12148162708) (lf 61029808136231) (lf 1035940071326973976) (lf 9150593972437638709312)) (node (lf 15235342531) (lf 2023635) (lf 11543593004) (lf 1130496974353940492)))) (node (node (node (node (lf 1409392645) (lf 16845094934) (lf 1409392645) (lf 1409392645)) (lf 5436399685) (lf 7986667575) (lf 12214550582)) (node (node (lf 50031738724379) (lf 1130531063778312272) (lf 50031738724379) (lf 50031738724379)) (lf 16107962577) (lf 3490125) (lf 9150449846254446313516)) (node (node (lf 97318390292645) (lf 972858889681436692) (lf 97318390292645) (lf 97318390292645)) (lf 136354476007636) (lf 1116978477548142616) (lf 7896071254737473241142)) (node (lf 8120623129) (lf 16712016103) (lf 98966515908636) (lf 116555346821204))) (node (node (node (lf 1155085) (lf 1130512369127571492) (lf 1155085) (lf 1155085)) (lf 7047159889) (lf 16712007896) (lf 123158187999296)) (node (node (lf 2617548835) (lf 936838887815544840) (lf 2617548835) (lf 2617548835)) (lf 121510599237829) (lf 3375457) (lf 1116987273641803820)) (node (node (lf 1450033) (lf 936857579513495614) (lf 1450033) (lf 1450033)) (lf 6376087639) (lf 918828887084204056) (lf 8486457137089800208438)) (node (lf 4362575931) (lf 1957999) (lf 6862999529118679597084) (lf 1035951066443415642))) (node (node (node (lf 12013707411) (lf 138000118562858) (lf 12013707411) (lf 12013707411)) (lf 44535388872717) (lf 3482023) (lf 136353669906516)) (node (node (lf 11611185315) (lf 936859778536783880) (lf 11611185315) (lf 11611185315)) (lf 118761685926086) (lf 3359091) (lf 9150449850652492824628)) (node (node (lf 12148170899) (lf 8781623065464292442182) (lf 12148170899) (lf 12148170899)) (lf 1859747) (lf 963870381587218456) (lf 864793389076840506)) (node (lf 4362592305) (lf 132507192074417) (lf 1116978477548650524) (lf 138000520839176))) (node (node (node (lf 810733704834072708) (lf 1130512371275055172) (lf 810733704834072708) (lf 810733704834072708)) (lf 6376005711) (lf 3227943) (lf 136355548954736)) (node (node (lf 1400875) (lf 7305577262904345001996) (lf 1400875) (lf 1400875)) (lf 66526963769429) (lf 3359103) (lf 1035926877187555380)) (node (lf 4228309043) (lf 131407277777063) (lf 116554273030168) (lf 8855392030659290234956)) (node (lf 117111747289283) (lf 2056371) (lf 102266661453876) (lf 1130512367516958732))))))
set_option maxRecDepth 524288 in
private def p15504 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf3c1e983fb07e6281c1f0838f113a267413e889088db0a0c1438873133a21c21a0c83f1121051e112888282870c84433413b875a1db2097c12f005e11044068811103e00ec0a18a0d028e204c08a801708da208c09d84ef0682015c0298a0f102913be1ba837704322062236c12f101a207c4088a0d028600ec01783d3079e0dd40a483410272205a1a0c9d701dd051e097881f141a20440a1880d007600bc099814710460f4c1e7837501de120425e846d00a2052602b8059102a0f8440e4147825e207c22788168287110405e80c3022a204a097c3ff07e6051c412812f030e064c0a4814308fa014c0c38139005e0d044348803012628244fe89db10bd0d0602e8187027200bc22083410362121c07880ed06ea02f41e98115089e2182243c481097a11cc047833d067e1c8405b874e88fb061c09c80930001050e0a38825025e061c1ff83f30326052409c802f00ae11f424388a9007604e4220814310be06c430a4143888204540888017022e095c0a182851121121e0178139030e015c23e814900760d04227844113be282c08b811088fb0f4c1e7837507aa21340784149827220d4413847d09de121c2278839079e0f5441b882900ae052241bc3cf07c20f7c4198243106d0d0622083410e2904be097882a909b26640a44825904a20ac412812f90f2051c1ff83f3032606144f0805d007600bc09780ed090212f4236847313fa023c04a82d510ee21c44ce887305060c840288059067a21d41a8874e825f111c220812f026604ec431885710fa045450483cf002e1fec1f0825710ea09dc439825b0c3120960a383ff07e6061c0c98713888215660e986148683017401d844106820cfc24480370ab1051e1ff83f308820ff44128193109621440a387590642213c4ce8257109a0b9c00b82d5022a211c0d881d50e251d660ea8a12828f21443ac884b07fe0fcc0c98825007600bc22089e710a60f3c1ea8a17108e04540888017022e095c42783210e42052c42480570262051a390c4410e42075c3af4a17904a212c0d883ff07e6064c2208183012615624f3c851089e212a4f0c441017a030c4f3412d826a04b4431484185020a1444588a90fb30e1c1e9413d827a2182237c841133a095c0f687d881fb21cc4ce825710e2005c0f182d513c203f2231c18310f905460ed815080070dfc1e94001805e000425e848101da0014001846e800300bc23184730001285614589d088bb11740784a138882074c38a4a1187c6053a507ca090fe5283614182871036267440c43cb87be0f2a505ca0b107127fe06589fe941706c44304a09888204840884a0787be0f3a502c0250246280e06580ea940321540d8886293ff110408f811293fb0174045448588821212247c4f7091d27ee1ff83f3031527e6092814c88ff049423f448581a2045222dc485001612f422d49f7903e113c41149f5888a139427b84f493e70f841e744e789ce0d1225bc4f7096d27c6220863107fe0fcc41581d7031a1892251c4f70945279e08a88568ec311044f88760904f00cc22089d501da279c41349f183ae074c39249ef882e0cf422a44f389e6111227fc50109fe2702418c827075a20c24f6c98b0fad1d6614382830eb125f642d899d10b11ffe3f3899d0fc91d66427899d1099122601880510912023a246c5010919137e0c2875884d3267412a87ff04d22222232c2d30f610516232814487e30fc4222897d09bd27ae222897d09fd13e627c844488ff0094023445d88ba11fa4f4c2850512221a01ac033006a21324f3c0bd022927960f282d50425278e142828910ce2674432483f933a222a319c67b020218ca000c0390002022a0a3c14700a11226238845d89c211a20a3c46d028e1174244403d807600f4413483d84020daa057c0af13a511e626984788fb320f43ec8225107d27861ba821293bf050c4e888a888df022c01c846188de13bc23049dd84d209524edc473018603b44ecc45d0901133e28184f7099d275e240805108ba11b24eac0c301d9050e0a1846580a2121c277846493a7008c02349d1850e0a0c4e7c88f133a22524d3c0c901ed13664d3845288bf117c26c49cd8822114c4bcc9790869272e00889c9802e03aa4e3c30b05ee150a4e2c331058d270e187843a81ab034c06a8406815b027c05649c18822115220dc41b04220b5a4dac15902ed0d1e2228347136a13d24dfc4250875033e0678018937b106422a49bb82b605da4dcc343136f128c4dac4f70981129627484a487430e844d9c421087126c625084b58a0212d221bc3a1086d26be16b89ad894212b628084ac9357107c17a808905b126a622889a787ae13fc28084d4934b0d0c273c4e709d2130a4d1c40b05da0a8415949a1801a0054106499f83e6094a4cec1f304ad266e4cd88e10452235a4cdc99711ca08b446a499988fa13bc24341bd888206f24cbc23f044e236a4cac219084e085a4c9c15b02e9033e06680cf080d0ac603082b093230fd420082e0931f108421e42e5865a09ea16fc2e507ee0b7a4c6c34f0891262e3f383210fd9261e0f68986931307ac10c498784ce094a4c2c2ad055e10140ba898381d2038400c4981866a11224bfc249076a0c9422284b512fb1404279497b865a1122194c249065125e627189778a0213fa155c2a90556006221ac409086925d614882950f19) (q (ReplayFast.packedGroup 6 0x6c402d844106420eb400488a3012a15b2004c00300b22274029880300ae21a41a8829b053e09bc1f18883047a229a003c3cf0fb20024444400580060164029812f090a0fcc22083fd041e0b9c0038005027a028c0d8876d0ed202941d6804f0039029645482d51045028e1fe83f3041e0b9c43c881710fa21d43fd82d513ba02ac3d84005800e000c02c805300ae028c027801d06420014434404f809e113c40189dd1139013e40289dd114100760838894800b04bc242800300a6016400e80a30362016c02e8007009e00f40f283211152200c1d68005108611fc05a89f8814721e443a87fb064213ba02dc1370fe6277440e401d90be1fdc42e832113ba216a003c3fd07e6083c173800300b2015c097848508820f3c0a48007003a028c1f08a0100b621a2051c44110ea22740d8805b85aa1da200ec00300ae0f3c029811900130f843fc886913ba050a003c85507c22172002c02f003a030422d8108800704bc0028003105e26743ec81e28007001407e812f090a00f40178003023a046c028846709e211d42418499025a1f6400380a3014a016a003c12d133a04f4062800700ba029c0e281b103661f3c43c8873075a06b4127800903ce07a422582130209031641180c510f904f60a88856825b206442c8871018b01740d880a6814b028c052805d0362205a003c8171036001c0d64003800a03f40978485007a00bc081811d018e046c0d8805108ce13c423a84830932000c096899d026a04dc062805d014103160628107889e2242062c1b1075a0c841918007020e042412687d1089a07440624137903e0c8440d413591520c844e7412d911e113c4454003825e001407e83cf00061f641f0888d0486222208ec11d026a04dc43887d910f90476242885710b21f6409e411b8236285444588410911046e1e787d907c2222c13f8888820721c443c899d064221ca063c97d0642217a002c00504a102ae1d6887280b701744094005800a046c107812f090a0fcc1fe887910ae21f402d881705ce0b5443983ad06421ec202dc00504ae08940f6886e800b04b408d812f090a00f4017813d00a2119c27884750906051412880c70156051c0508151000a016c02e8103100e045c13380af101e04743f94147825e12140d8822b10b9031e01e80c7014e01744fb40c7941606c40a340ab815204bc242803d025a00bc08d813d00a209440a2846709e2120c23a80fd013e05440ed80ab0496031c141811705090a0e2238047009a0044013825704e5092e23f80c7818e113c40240ab807e02ac063844f1015076e0978485007a04b408d813d005e01441288151044a051423384f10906111c133828303b6092c142811713a61ff40ec8276850b04bc242803d0206041c0608845075a11ba141c12f01fa1214133803f02520a0c05b814c8507083c11283fd07e60b9c0a2822f0456226444082c3062d099e1ff83f3031a269a128c11b03c6095c11281ed1059092e12a804910020c8440141db8056008c11287fc83b307b412b4145825e121408d814502a3051c4304145823605140f1812f090a00f4096802f027a014423384f1090606c40a88103022e076a0a8c11b028a078c0d8812f090a00f4096802f027a014423584d30922083c07e80bd090a04f41fd83f301f203dc1c4817d07c605440ec41db823605140f181b1025e121401e812d005e04f4028846b09a6124410780fd07f60fcc0a781db07c60e220edc0fb029a05f40ed81d8818f207c404880300ba02ac05040c5818e0314109c3bd07e1078e097848513e220c441c41ad875a09420a3c44f10bd04f609a813c828b091c12a82670236051c112844f110904b608d8289050e22a208dc0fd079e0f8408cc12f000608c4115889e81fb03f4431812f01fa04644f1886d0fb221941438868823304bc24280fd10aa04d441481b10f9a00f4017844100a2119c27884750906126408c8865133a219c00387d910da0eb43b68109020e09342268323000a031c06283bd014207441f84007826a06c40038009014e092c084411981fa0464118886a823303f4097800310da113c43440fd825e121401e802f01fa0f4c1e7800306ea0e1c1ea83e7051a046c098812d00a211a42708497023208c4453882113ca0b54449821303c6095a08cc12f090a00f4098802f00a2119c2788475105e222c42c8819036201740538145064204641348886825b0f9c096888b111a0a0c4438987047a21fa096c2870462229a08dc0fd025e0f4c1c3800310f608c443840fd825e121401e802f025a0a2c41587cf10fa215c43c8285102e014402e846701fa13c41d6832108ea120c24c80a704a206cc0d6844b001207a40f3811b02090a2e1a0812f090a04b4231846d050b0a14145446d825e1214096834108c600f4017805108d6134c248844f106a217c40f81b103060762231c12f090a00f40178a0b104622a44e8805108d6134c248846303b10d06017812f090a04b40ef846c828f22444ce8257111607b40a3428b85160a241a04489933a2242236c485007a20ac3e7887d10ae21e4236881700a2017423384f108ea120c24c80fd075a0c8412881e70146002405381e90396112c08281b30237046c1f840fd88da014423484e1092e21cc07e899d02fa21c416a8488850327a44478281112913be4ee8872825b04b4098885684fb) (ReplayFast.packedGroup 6 0x1256234834489270c44168410183ae0402248c40302e91236195830d0511122e151813289130a841788132890f0e8c21e448580ba117c1eb410183860402241c33b064d09a613484f889030b4c098447b81a203e223bc159031911c6013804a83130edc1e3808b0a0611c2080c3b70202062206bc0d701b2101a23ac0c901f111c620a845288df047c236c0cb021911ae1ec845f09d511a608c80c688cf00b400c446586c2118e214840687d3042428484b901fa0f0c1d783e908a111860b081bc88bb25dc228445b87e606ea22cc2951351115e14989a8889b0fcc22441838306248221bc2a1086d112e1a284458232142221bc2eb13de04cc252850484cf0cac224408786560b1a041c42504cd0036043800d01050f2e0fd8130874f10041b541f383e608621bbc02704d60d060f6820c864710f41fa836c86430e8c21f42d588060dc2169c105018d0b46211843a85730cec1a242b781ca05e215ac42b05cd0ace15382ca851710041b6836b005a07bc1064289854e0b22143c20506e10a16220844885070d741b5428189460cf413fc4c1068509f61af801884d3129409941f586be07d2133c3a3087109464fa8434849f056c0de424d8196043a125c1fb06d5084e00680ea841f009c02441f784aa095c0f682e483eb0d7400c41f1866611220f4c1f703ea101a0f3c0b1089107960a4820c83c70a9c16341df87ea10e20edc15902e906ee197844883730f7c0a741b5931a0a6a0d9c0b3089106be1988448835b0204043805f02e906ae016820c831306240da419383d6085a0c8c3310591062624684f282e307ac106415183d608720a4c1f103de101a017c02f08c200c20a3c9eb08a10516063814382320d0a09ec2a303fa04c2076c18907f20642050c395133500e61208996805f00bc01c403b80760282019c03301d903c601980f0827710340b8413788160ae209ac40b056d04ce20582b48263102c159412f89d212c2045c4f7011504b627b849a823b13dc23d411b8926122a08cc4c9098d042626484ba820f13242594105899212a2081c4c9093d03f626d84d081e7136c24e40ef8a021332063c4fd0889022e27a844480bb13ec222400b88b2002a027c033009d00c602e80310115031621189c2818711040dc40c1888206ea05ec2470009000e00187fe8157108421b40a783e6085a052c0030fe1028e00187ec812b000c3f5408f80061fa202dc0030fc9015600187e280a7000c3e9405180061fba01ac01504310016002803c803b05bc3094005800a001e00187e0800b00740d88005000611043ef81e1000e077c3af40078006262a002c007003a06c400187e7000600143f8400780061f9c003801d0362014402983fb006a27e41b6405386fe0f2a028c00313e61fa422384410fa609dc12d89ed0ec9007600384850041001e01e8003000e1f82004c32307e1001e003801d011e001c00483ff07e6014c02a805110a21f440c581df0302016a047c00903c1016e02d832308821d841d583a7014e1c3a029c0511151001e00480530882045405e800707fe0fcc1e9819306ea000c3ed89ed0fda1f54019875901de01740c3848680a7014c010408d872e26a202ac86900a30c840464009801200f600187d68013000c3f080a507fe0fcc1e983cf06ea002442781931036061c028803d11210146220885b0222052c3898616807b061c02e8139006611040d880c30e2a03cc19f808f090100261e783ff07e611040c98009141204440a5805b06420f4c1ba89f30076028c401809504fa214444e803102720154028402180061f72004c3ff07e6064c4f98009041e000c010803513da016a01ac3cf13e602d40a582828043111c0518277006a06c40c18020806b217442387f7018e096c0c3872c8043110438b871504921c42004c03b006a002414080ab10e6212c43e887113c207941bb881700ba03041d68857007a27fc41d80210016115c278849513ca21e2060c81707fe0fcc0c9884b001221f4438837707f60e4c26f40ab80120292053c1af035611341f840a580061fc422787ec8147111c13b8441026e20743f9825b0eca075c396408f897a11cc0474095864204dc0c3885080a70ffc1f98193000611043ed87d50fc227b4029408d93f6078402dc7590e41014e0d881870e29014622e8050809f04cc4ea403d8ff6282442b40378cee0f1c33d400987f60fcc0044005875a0012004c3cf07a60f7c1c74001830e0002003c13102722122002c4410c61000e001805700a6016400288290fea20cc4ee89f303c50016001805900a6015c0978441000a09a40038009009e00dc43c8891115206c409d4037809e001c001805300b20014134844100b61db401b844f015500de003844100b604bc001805700b200140048823114200dc3b482d3067a22941a8876a806f04bc242803d000e013c001805700b2001400480c508ee1384238882300ba00bc16880370119016e027812f0006015c02c80050012001c029826907e60ff40d8881710fa21cc1d6805b05c2119443b405b825e000c02b8059009e06c402987fb10ea1214500835105360a7c13783e310de08f443d404f825e000c02b8059000a0024242813c80130f3c3ec886507c22222003c00300a60164002826900ae04bc0818007026a041c002812f0006015c0298059000e04d424280c70206))) (q (ReplayFast.packedGroup 6 0x1acc35f86a900cf0a8c12482fd03fa1f3200fc1cd0d26007c15182ff067604cc2618816803f07343fc4009881a007c27780090f0e017617e87e8801310342798977018e0424241800905fa00ee0fe880c801310343ca873700ba106419d815300120eac228401f803e066401d83bd076a1a5a01dc733076e1a3a00fc1990c3e1034063811905fe20343af833b0fc1002e410868901521a8c00581cd0d2a1ada005c40d0352031c0818105021204f43ab878d0a1a142c41d87c30f920ca40a981fd08320fc4124826310720d641ab801f00ce00ec23c800a827b1cf420680c7020a0664397813d0e9d1a2634486910e7606643d146918d421ca40e686910d5d1ca620687290f5a20a43c04729881a1ca40cc88290e811a8635083bd076a1ab2350c77d076e1a82344c7d10f4d1a1634288230d110ca63c6883b0f860ca43e4478987860f5a36fc00f002e0832231c35b08c5120e15184828d471b7c1da83b70d451b7e3c483bd0d691a3640d86df03921a3241fc305105d1eae2fe819d0c011e4e3c987aa8e7b066417f873c8ee30c1c3b8483b8f860a8c3d34839826a1e9a384c8390e120bf437b4839860e0c0c377473d86061cf241bc629032a191a41ac1a30332185a419c1a30a5120be2cb82fd0b051e661cd853885e31e6417e83070b060bc43ce47998f320c0c41747998f320bdc3d34831842e0e32417c2ed0f7520b619d87008827104c128482b86120bcc2a846f9867a0cec37c482984920172413c60103921792412c39b0c21208e1de86e690230c2c17b858682d3059c0b480188f5314a40cb86168d77081425e46a78882059c1af840687d309241f446a58d4a0ed41db83b30d4d13be27783b5076e1aa2277c6bf077a1e5225ac39f131d0fb64f584ee87630f144d4432586b6086207fc2a7061e0b1a07ec217071d030619d83e90d4e204435d405d89e612d402e80fd064a0fb41d880ff01811e7e183839b0ebd1e4e3cf88230f511a963528793077a1af2352c3b907761a92411c33b0fb120861998284903f07342dd481d8676203a40dc1c7039a1a7a1b1c42906c6101a40cc33f06761eea40bc28f068509462048250902b0d6c1ce836a9027109c203471588521c52343c6ed0d0e1bbc37883b70676133a408c3b5099d1fde4d284a8899f0ebc267880e8b831fdc2d981c90b8116de0e381cf039a16da3ffc4510ffe0d0a230c4b501de1182407c3c7082a1142406c2a30901201e0fe84808d2b066434a469383321a4a3e9c29704a91c0e196880688c30ebc37f87d30e05043e0b08461084a043c0c5480b867a1142404c425031509f61b9836d041209f23e8c1990e79041e08c8107020a105c150833d0fa113a61d184e8890f108c243448188161202401c80308c1201e14b8352900b0a5c1f24803821e1c82400c3c70e051ffe14683bf07c91ca60cc87288d23066434847fd87f210e23fdc3a307c91fe60cc868e875f0d541e383ae8d0b0edc1da86848fef07440e586828feb058406147f38082031c08182628093009402447f1834619ca36dc3c70db51fbe0ca87368fdb068c32147eb86b60e741b642d385a604da3f4c28f08d11f9e220816108c91f9619e84948ef30ff4224476d8eda1de22b7c1a3034a15ba3f1c335050903661f9897a81970364065836c8deb1bb437a86f28fc308d41a144a5839e071c2e7416d8b8e072c36f4133894a05b409947df852a11a23eec29507ad1f6e1cf89b28fb310541e284508deb1bd41f486ee8faf0f0c1e387c48fab0f0c1e3870a8fa70a8c19247d182620b5c10f83428f9f00640b480a1855e101a01cc0a100711f3619289b102611ec619f87b68edb068c33e476b834a14da3b4c2090ecb039c1b847618812102c37b475f811613942544759834a1492280c14b03c10e261468388815b071405644f5846213d227ec4fd0a010fa61e183e88973069c25c472d85260d0a390c16103151c5e202818e89f7056c06144f7839e0744346409b813622ca1c4c22b0a1102fe214835b0711028605f80a0807302fc472803911d102fe27d84f6806702fc09c80328e2b101c0a4871386c60062388c41112f21142387c37d0431043e068810e808f009c02342fb916e024c48b42f185e20bd417d87a68adb0a8c098446988d20d22284c509046e08f44ad4509928a090c4a444f5845213d2116c22d04722322280c501128e09144a44501847608f44ae44fd844a08c4117895289f708bc115823112d513e646d822111a1097646f825d116113de27b82410486257227bc957048a256a27ac223119913c61ad836c880310041fa82e287230e941ad8370800304e4000438d87220fd41c644ef8822114220dc2a10835016e02d844889d708ac11488ec89d3108c21c44e1854204c222ec45d097d050e0a1850889bf109421c44db899226aa269c0e509a30b540ba44cd86b60e3a264c4ad097d131e008801705560b2a25ec1ed04a5035606a80f68977017c007815d00fd12e60d086128967082c014837089630a9c1f5c42b080d0fa61d9833b07d20fb41f583af099e11421f4c33b07660fa419244a9882210d224fc1d1093d0d061b6836b005a0d0224fc3bd008201740798264893b057c03a8178864b0cec192448980d6122224dc41d09330d541f84157881604060ab8100892f125c48682591211125e12d825d124d) (q (ReplayFast.packedGroup 6 0x33620180cd01e50bee17d8099012222ea109c01304251a5e0f6801885031a8c0b0c30702c106ce129835d03da0dc20b0c3030cb1005e05a801680cf197c033867c81671044128402584ae001200bc0b3002e0ccc012807b02470b34022c40502ed00960598815004a120c0b0812302c228140de4025802e02cc40a8025066606ec1fe82c705d21a4a012c4a70166205425c83070d25005e00b8441004a056c0d9817680771adc0e4803a807b011401e403b8f1a1e9c3e183bd0075011625e8280804b005c0598815004a120c0b0804502470dc40de83f508f61c82022c48302c2048c0de4025888206ec00440178166011400b869703760ffc13f8025011e0154197804b04e6091c001c21f00051a5e34b86d789720c0c2b744cf8bf60edc26786788c6f163431b4691881a1d82012c2970095005e0598017004a135c2c384d10d661a42012c01701661a5c26880250d611ace36b89b48d2f02cc40a869389721634271c4c30c010fae18f809482270724359403d82b20faa00bc017008a0044059835d06e203ac08984e305e20ab426b803d0d23142c2bec19d0606186a01ec2f102b210ac3518407034e0084003803d036306c429343c7834e273429a83c70a6d138e00886910095075625484e312ee15f438889c103aa1a4a348c31f01df02544c04045808a1a4407781bb04a60012077c0b309a601140598815094e03bc36d81a30e121632111c22311ad1a46022869103760954002469186ba02cc1b880e506d620542c38395008a13fa31bc4a90e22138c34889770fda203c320458d8346163430783c70c1913fe25384ff01df129c264856f0c7a18dc2be80ee89ff1b6c2c684a903461a5c27186d903a613fa36dc65f08b2019e33580670ca51b66416833b078e1bfa2bec57d0c7d1b5e03889828dab0fe40ac847101aa07ac1c746b1930611c435846a98852049420344db89b61aa22c6c58d0d2e074c4e646bf88161aca35ec1eb08e115660ea85590c2d1ae618388108adf15bc30246b383a60622358c07102ed124624885fa8d572584275896e897b10ac0504491873217d20ecc49106d902ce0ec80b288e305740af801886ef080c35540b381660cd4350412582c61ac2059c47101661aec1bb40b3816604941b48045097a19a2358c165003107560ea81d70c5512f600281ba8167011425e80b28d5701ec34a40b38d5602ca357c09508911aae19986a08d531d8c0eb8726816702cc350410f867a1ed2059c045065e02cc0bd84b90986143408746a3907e20bc18487a68d4300142244697834617fa34ac49d02f2057400c46938e4a0f1c39146918db61b72253c4a70c151a3e21582af02ca101a344c61f06761882343c3330556006403982c88cd30a6c1f344c989921dda301c3990c8116360d183990c19161e26b870903461c2432f82fd094d135e26b877305fa1dda26bc3030ee1132626b84c88afb0cec31e435786ae163419f85868973191c25c853a8a1b12e4291450b8c8e18a40cd853a89e7069c277c19d0a49136e0ea81d30e31135e3ba833b0eed01860ca85fd0c02066c291405f80be0184203418b82ca062a26ac6f90c1513263b7877501de1dca261c1a51065129e3f8863e821f1b6436b86d3021e1b52241c46b106e184a235c8350f55115e1dc845688c311ac182846088f30c0c185857c8717109c1c5446b8f3a0be42c1446185da162a22ec1970a7511663b6870c88ab10a41c54451878611ac254441986660b221f7c427080e0d84389436386c60062193c3ef064d0fc631c819d0c350f663b787ef0dd50ec6187843c875f112c22a40ff866603fa13cc1fb04f10eae22e834486b30cec19e87b286af0cec19e8584832b1ea40d081950a4908760f4821c865307f44a7894d04b6243a079c0f306d50a061568982818303041a1413d89b60d0a02ec4c90689007e260850300b9002e15684068013002c27d80088017007c410813d072a0e7c1d187e30d4a13ec140800b0dc61c1437e870704922004148846109aa0f5a140c6e10dda1bcc12486f48017002c41686e701de1c02005c6a50c121f5419d800b0dca1ba420a845884ff01dc074817884c30bf414089a2835301940bb413d904204c2005c2fd001504c621c843f08460c5a087c33b01df07f414782fd137215b202ec417067a1ffa00fc16b001204c400480ef07461f8c1cf810f104201740e6801f0bd9030608c84dc803f1a941ca813d0182007c2f840c18d560924060413d851e1ac435e86970d720cec20c83b080bb20843f183a3073e0e54352840d0116135c281813d00ba06a414987888353103413082fd0351098641487a083530a3c206808b09820d0c0d481fd101a19a20d4c33b0f410176206808b0a0601743c9413d8c9e04f43c2881d0f1d04f61e187dc826705041ec40ef801204c407781cd0be503be004839f072a04cc3f186a3081a022c27984d701de19bc3eb813d07ae059e148864a827b1a8c3e0878b0f8a09241d74133874604c63fe80c2821307f44d1410386b60dba004c0090fc62084305870902061824342860300170a8c0fe828f001615b412484a3105a09fa081c0090fc6208437686e10de6092437a80c30d0e1fac0b3881501e700b407540098fea1f8c004401f8546092417e800b83fa0a3c098826101e6129a004c8210d12002c00481cd003e) (ReplayFast.packedGroup 6 0x125c2aa890b04be24aa14bc31106a509de15e82b08123024c04888b48133245404c88b884e707042da4047865a0a5c13b804704e5153e2a78309060a1bba2a7c55305fa153a33dc30f01c502164d080848b070a9c04345518b06154403580690ded160e2c1851f00de155a334c40b081a1812271c6450a72068430843d9852e0f9a0d1c2d103460f6216bc2a5067e0b5a099c3bb0265041e17681068923105c4054229845219a2164c32b0591045e08b867a86c3109c1b04479854e138a1fdc3f307f60f24248838e88c311e423045c583321172192c35d0649033e01480ce843f0fdc38b40f181e2087c117822704422332078c0f10b8a08ec11988d48b8b251412088c881e303c44a3421d87ea100c1fd821c89cf139c25443b188460ec226cc3c509b1036e07a80da84d3102c13442c986260b22143c35b050d170e18289188b0f26b416d40f181e2255a281c39f09bd11461d98450896f109c171448f877a161a23cc2f708f10ce6189843e807b056401e432785e60ce40a241b78a06123c25b8327036d0b4e20582d284b7233412d88ca8aab125c49244c383d2085a007c00f002602021e3c5c5078e01ac0378554878f160403486f086c7095c13a42d582b20f1c1b1417983ea03941b840d381ca034c16a817887570cec1d5447d852a0a3c3c242ff85fe0942239c1f506dd119e0a583e6889f0dbc2018178870f130c0ed437f8772201a03fc015002201fa1bac06b00da170a17dc7af067a1efa118c3590f81047e1fb8405031903c610f823711ad038e15382c681a7080c10582c50d2903460e883bd0fe5026e071807d02f1015e17d8097013a026a027c0c908cd00ce1ce8474806307ac38740018002240401880d111ea22ac477847d11f500c602c88aa800322ac47d88ef0d1a034447a8187006211cc4ec80d111ea061c0698905000200cc027805711e623dc47c811f1421034e06888f511de23ec0c3868d006211cc4ec80d306ea03c20d8c3e1053d034e11e823111fa262447f403191de00c447840d191de22ac04988fb120603441bf844f120d034647d88f101a6034447b81bd03610dfe07c837f070e23fc482823111551a3604988ee88cf0524233421f843e233c115894e843f087c11288e08cf717540e181c90d9d17560e381cd03821a62042c02b010911ee23d8475025111a60e58468869f0d3c14d45c58a36175403685c48cd308ac10f88d08c87238c11889588c6f0a9c409462b879e02fa2ebc2930691170621780708a130e5411885088b6f082c3b2458d86be037c143458783a2022a2bec1cf0bad09be137820e8aa3175c03685c68a1b22fc11789308663039427842c786620814163427984f2006227fc02503da0012271c48d06560c3401582c6859b138415089ae82730ccc16640f1827203c226bc3130879133e0168203003113262a9833d0aa1130e0ac802902ed068e261871b03461b0a261c19d03321b4a1b0c361042a0e3a25ec40507f20b8213dc33104f512e60168696894f129c33d83b90c9d129e1d983b50ca11296112895083ef1f4c0fb4387870e03e20b6c4a502d911662118458893316dc2e04491933a0012241c02b1342020222cc311087910de015820c87d70f4c1f242e58a5a069430242a3867626f2111c4fd119e088c474428584320b8a13cc1250979091e1ae820306d50556201813587ea063201dc2a30269005e00b803b02aa03944c9817502ba048a0eac35f01be0db2065c0cb0229043e40c810f0f85074e15681f8801710ac0054123822a04a201dc03b0246055605a80718972138c261850c807702d400b803b102a055403881d303aa080413c850a83ab1fac40a802d06b60e744d0828b048e0c7c28586a3012a1c520e9c0b50076055440a81d503a6080413c84f283a707540d38017016a00ec0aa80710fd62054016835b073a0a2c004824702ee0c7c03285270a6614b426481d3086e14ba123c3ff0da9075600b80b5007605540388815048e0804004827903a9091e05a80170076055403884d70fd62054016839d13420a2c123815907d61c520aac7eb102a00b41ce8483019a03ac089c42901ea063a01dc03b002e055403881130d460a1213fc0e90d61044e00b80b502aa01c413f84d7034e102400b815500e2002429a85370a42044c293427f802e055422c807183760ffc13f817702ea01c407080050fa6095434b82e488b300ec142c31f0d5d09e635981da848f00240eac1d50bd5055605a86d702aa0ddc05a869282ab02d401d8017094e0554142866b08b2197c346833b0bf6133c1db824704f22032142c0b502aa1b6c2534155816a1a442b782850b1a18f42c684a708220a8c19d86370922180431581c30fda055432083b709310a1601d82848993109c3f58815005a0e74106846585160b7610a82dc878f0564232438b837e1a021bbc4410375048e01d807b02460cd410586b106ed0cd610182a90599028621380a083ab190c31c862b02ae185a0a6c35d107902c6129835d0681019e1c58830807702d4199832f016200ec26b8587136a15f4351403b816a0cbc19a8333007602c419a832f066602d40a6800900ce26d4264832f066a19a41ca83c703a9053605a814c89930e74334406780ce205435b87ea80cf19a41ca84fe80771324033803a878f069c1e381d30a4d1ade01689c90419)))) (q (q (ReplayFast.packedGroup 6 0xe6c023809f801e189c0cf8538800301bc0004047801e0e540618047066211aa023c0c3008e003c1f8404788661fac06880c3102a07ec2178017001e0e54218849701ea027c023819d01920bbc1df84a112ee02fc126824e808f0e543f580e101ee20541ad8361008e069a07ac1d1039617aa04fc0d109f6003c061842f0fd610c440a81fb08da027c18a819d05420bbc24084a112ee156405f893913de0ea433740bf8ab2114a04fc00f0fd6034440a802d03f602fc04f80fd0c4a0edc2f340d18186003c23540c9934e064c1c640c38a02032422080c30fd620540fd842f002e003c20483950b52055c32e85ef03a219541db808b05ee007c32c897b0c92195c12480d08193003c06184090c3619742f781010c59030e28080c90fd60e5427d80cd018503ce0cc868481930c0c07a87eb102a00b4217800f072a032407080f700b203cc1f9897b041a07ac4c6831b007103ce18a8095089203cc1368039070a0f92079c20d03d60d3c01c40c9801e20540fd80f3019103d628087eb102a003c07a81578882109c016835b02ae038405f81490f9d055e1ca8a03019a06f20aac1d1039a16fa07ac39506b6109c3f58815005a07ec2178017001e032404f80f5017e011c27f81e4808f080402340f59396069c023c257008d027e3f58815005a07ec2178017001e03cc05f80f50cde18c42d7809f0ccd03d607a812701fa0edc2ce85f3013e17c2093c1c50386167207ec1a905a503d62f485a30c5e0edc0e8880c81e7066430785e502ae17fa064c6250bce18541db81c3101a187a05fc3950712085423840b186b60e5412380c880bf017c040405986b613340f580fc809f0abc0d5402f840a0daa010c1cd03820e3c004869c801f02c402780b1001e008402c8395005d0166153830d08f2013c043835b0406180c35440218162013c2148059072a13c40ac835b06d60cc4058842f0042118c01e814905620c6c02b8798804311042368021073618cc2fc4059816220940d28798801f02c4007804f87360e6433b400f81620e54027800f005f091c093400f809e0e541ad836b017e10bc18a800f003707ac01c400f885e013c18a82f1072a003c04a835b06da039c19881d5017e10a40be801900be015c22a8357125e24b4473896900360164017404f801e0e541ad836d01ce0dac349800f072a0d6c1b680e706d60754217831f05021a4404a820104f1003e0278159001e1ae4217831d0852025423181ef029209dc4da40c981fa03d40aa836a809f003c1ad8429072a06d44e580fd01ea03ca007c42f072a003c02782470589013e1ad831f0502076c04a803c801f0d6c0588395036a084c4e5804f054e07b401684cf0d520324007404f836a10bc18f8281012a272c109835b08520e540f7802d019a1aa4027821e83df0d6c0f6c39506d506d61ad839506d905561ad820b0545049e10b862a81d70c1c20040bf853e02c607580b106560e541238025089102c6075839501620554217801703da02fc1f540b181d60e540f680b1000a06d205fc3950516075440a835b034e0d043f38115017e0f9c1378126817f0e5440a81eb017e0f840028449069a00e20f6c80507a62054100802512f505561ca815506ba0dac0fd81ef01d610bc00b81ed07d60a3420483990bea16b424f864c82ab07bc1ca8155034d07be075842f002e07b41ca858283db20543f5802d03ee00540f781ed1396001416a41f78fd60d6c1ca81a707b2011c23f81f6835710ac14241a786d606ac1b640eb81d61a340d342c583b626d403a898281d71a34163869501d60e54123805702aa12cc1b58125058903ae217801701d61a542178281012a0cda34ac42f063a10ac1ca8501031a0e9c0ac80cc8c0710cc04a42c5858a11340c642bf86d60afc22443a782aa0db2075c68d01d6069e16381a70c050b1e1cc8534841308141d382c681d71a34075813583b611d407640eb8a020e5409a8201041204940c683f506da03ac06480ec826b0dcc1b580cd026909f61b9820104f91a36217868d002e02ea346c8150fd600b41ad8429072a1a3434a824701fa03d427f82a28d2b1a5440a87eb005a0e5414589a1062a0bc404a846305aa14040664695902a1fac016835b08520e541028201062a0bc407e80f50032025402f89b501d6119c13684488d1b20543f5802d06b60e5434686910d27091c15384ff0d511a46214820d05160c7c16e468d902a081418f8281012a20543f5802d040204941ad84290d1e013c0c7458387a6201224ac1d1092911561fd891e86230c440e681c10bd10fee1ab81a509a90c462ff81c30bc90a8e15586a884bf01f412f400f87f61152005c00f0015097e03a8018836f0ab41f7409f838a075c151833b013e06da12ec30d0b05096e15383ee84b30c44049825b04ba096412f88ae8b7301ec02241ff83fe271222ac0f508a9096e12d88ac8b6b0d342244269854209a20ecc0e503b113861d2836a866f0cdc22444a580f616d224dc3b7093504e603d804502710f5e195835287830ecc1e083d685df0bbc270438f8b72073c345422984522394252895a8713100c1fc83ff080a03541c74229871208a446d45b586660b3a2aac4410d4e1f3a064c35f01920db2200c7cb06061e92005c42b05c610041fe8405001609e20cec61d0c76067433144978b4216c40ce85a48623) (q (ReplayFast.packedGroup 6 0x29c0ae899305320c7c14081ad01a603d40088023021a1c3c129804512da244449d896501370eb408b4055814e026c1d2805502f605dc0af81708137078407b81b702f605dc0af817102ee05ec001809b01d206e40b441b78006029c0db8173032506de0ba815d000606dc10a825e836f05d42018003084e03dc1e7839282fb057c0ae840507f2000c18f82e3042a03a400c407d842a0e2202ac07d02e605741fc8075014e000c12f817d074a06dc0f58054836f0e9403a82a705c60b0c02a417d88060fe4153821505c60b0c12a81d280fb05d403a807d0006029c12d83a502e3091c4c140a7814e049e2748002814f000c05381db136a0e1c215812702cf0c7c4c8805e80170c7c005412782b212c41b3819305360faa066c17b02ee057c4c140bd863e0b7a053c33703c2000c153829b0296013405e89bb02ee0fe420182e7133e02fc15982e906d620541ca80a6817f087c35e40bd83c2052c001829b009a01f403a84fb04aa02f406682a7097a264417083ef132a07ac1b583950036029a05ec0cd05bd029e05f8127049e029c12c83b5082614ea053c64d0bda194c20e83b704a102861618482809700e40b88033809600cc1228239047e2332047c22309fa08b41094087814206dc00c404b8066012c11d823311c9012e468824112a10116022828f052a1942022c1670ce1006e00d853b060e14ca00dc30b061219ca001c0030172000c00d8139062d006e001801b08760fcc1fc81e702ed006e00180450036080403b401b808a000c0be804b010e02e410f801a8097000c022836902f602e40c2809503cd01160228003094a118404380b900ee00540e28032808b000c2528461008a26d404a81e70005011600184a501720bc404a89810006134c03b808f01e2129405c82f10022021c1d2837d01e2029c05c804b008a096405e879703ee1e5205ec19f0c31023e00180b9000612941788095010e260414c40338066023c11a823711d1023e470823d12d5021e0018087074604e421c845b0261021e00b800280ab113c03e8472808b00ac1ab8968805708142ca82910ae9000e0228003005605d41ff8266800700ac136804500560cac0018779010d000e022802b06a20cac2248055011e02f400140bf817e14920f6c04703da19fa05fc2590c310116015804502ea05ec05f804509a103361608448808b00ac13681ef0056033418e804483df00ac066831d030a02541b481f9035e0e7414d831d03dd03360fc83210056033421c83f907ea05dc161836a819b0e8c0fc4045808a01f40708283019907e601580e101d2095c106802b04360a7c06480e901c20d9c0f0847f019a0aac0fc827b04a90836015820d049a0da4101829f042e00e2126c35b06d60834015804502e60a7c126426d805a038412bc2030199093607880a7000a0932106c7db0639081614782950af5061635c8204808b0114165403392a6253c12188ce805700cc0154181918224d41158932806706140198181045200e410b821b03d620520c2c033030210fc2308095045211244c6829b04da2054106418186360c5c02bc439069a1132019c1e1072a08a40a5803301da06141d18461012a060412b805700520e741b3842d00bd095e2b585670a2214f40e883b7016506161d1831a819f101c1ae80ce8303095c0c281811245095e0c18936843b08740a8836a849f14dc12c864e841b086c111401b841a0a6400d41c5838a0a62126c381098508c607084b8845308a4015c17b035a00ac268422981ca053c0f040c9819208a210fc02b005a05ea109c4fd09f10816102830905e6162a102c59705f21eea0fbc29912ea0f0c4b641ef843603c207bc9a701ee05d425d817a838f0d640e341ed872e19e20f2c28f0f2d071e3dc833f0461030606083da83330e0c0c740d389a603940cc817a8137034c072809b056e0cd41058470838b05344c1827c83870bdc2b941bd85ee145a0dac39106e504e609c820300ed06a61da85ec82f30a541e0409b893a05e41b88403013503ce0798498834f105c16b4155838605520cec4090f3d01de13f8076833300ac0d6419386b618da0bec07b0b7210620b4c427080605a42384149880e052415e843681d710bc0754169842a0e4a093c1270b4607442f44157904e07340e385ea81e7002407940218012008436881c30d15034606885b3038616fa08bc5af0bee0104327410185f60cec3d840fd8b4e0ed42d740f5880a0b8a03bc17502f601dc23840f38baa045c1c5868281a307440e28680813f0edc3274047813e011c0cf82c6813f0e64023800f0c45011e023839b013d02fe101815d04bd011e023800f072a0cc405f846a8193142427a88c9046a235205fc501008d016602c84f3033e185a02cc4ef0a51011e02380bf001e03241958395048e1fac40a80e1089203dc12f83f3091a0162064c00f0187030c0cc819f0a4502fe40a81fb072a011c1ad802f085e005c20480bf061608fc18385470aea127c2d540bf808e20541058395048e1fac05f8169049a06f205fc0c9008e20541058395048e1fac05f80e1019b11c412f8176817f1fac1ca804706b600bc40a800f01e602fc023881504161fac1ca82a70d760334109800507dd03262178017001e102431086250bce168434483b70929030e3ac85fc817f03241df83110812066426a83ec808f) (ReplayFast.packedGroup 6 0x139a00dc01b014e19ca04bc551001a025a00dc0a70c26035c053867f002e16c4335833b003614ec1a280690982047405687f50c69015602a86aa81af035c05380eb8ce6038630581a50a65035e06b8307001e0a5407083bb0fee0cec2f840e181ae06743fa831081b70fec3fb40d7814e184c2fd81cd0776103400d87de81ab0a5406a40b3868611143ec408d878a0232053c0a70166031405780c90cd2020c2718295019e0eec066833b02ae0512060c33b019902ce053808301e602bc05984e3052a033c2128439072a030419e80be81830eec06081450282103430040d5872e01ca064c54f05fa0322053c0a703c1034e27b881e819f14842f281a10bd50336298863d03421822065c0c90c0902f605e8640819318e40d0852c817f181c29781a10c7502f629a81a10c1902ce41580b303420bcc29740b3861214a2057c5330c16068431f40a7884a053c0c680ed0742033a04fc425013e028607c80ec813f058c0c6409d823e0ad204bc10f123d01e6087829900c6061418e89688027004c343820700f20b3a03ac57d0ded01ce1e2848480cf0a3c130406392ea07943e540538bca069429040518992154c396854c809f1f54307404d855e018a023c42908ed010e29c81a50c21010614a834880430cf42ec4015802a013a009c2a903fd001600280970b8100263b5860e800b0014174809d085e07840108017017200240da82811042082c101807502421a1c0098042801300141748021085e005c05c809d008e0024088816106661ae4033842b0512082c1018073024a1a1c0fa80d300a100860f08005013a10bc010814b036a083c02082810192036a020c1e1004210bc0a581b5041e02740208267088201d2020c09d03c200840a5842f036a083c36f80ea80430784010814e807f0a9c10181aa8043027401f80050d7210ac01082a705d21fac4c882e313120dc201fc021000a0ba401f829d07ad00fe04b809d0656013400282e90fd6033405f89c7017a01040298448804302bc002c09f03c2027421780170042035401f8821036a082c10181b300ea0484092804300261a1c18e80a1000a064a050c3a5074d010e021801906da034c1d24075825203241d280ca807f10bc04f81e1002e053a010c42f013e005c0f0813f012e011c01081b503f61b7c05c80a1024600fc05380750165029e217809f002e129a03ac4a909ca04b4251807508a2029a050c7f501390086217809f002e1a940f0813f012e011c06a80b30012008422884110c1e073405040d58172027e04e80f506b6027c1b8820f01c20326094835b06e210a42db820301aa048c0d980050192035a070c09f01ea0d6c1b8820f0252027436f80e081eb078404e842f013e052c0da83a5041e0754075c12901c31fd408a409f812e027402387f5013d036e1d2812908f60db406583f50e41027e208843509ca034404f825081ab110408582a281a303440aa81cf04e5034e0b180da819f058c07c409f8812027a066c2a7051201fc0d540c98576112205fc30b037902f618581c2815f025c18182e481230b9425484e5094615b409b83750121029e221860f014e07043b340a78522099203ac0eb00ea098c13280a7049211f43e040a7851e1f1a03ac0750f09010e1af81f50086048a050c6ad0d6a1a6c0e082fe813f03f404f81a90bed027e247809e813b025c0614051874a01440a4409783b6025a047c08f07ba03c204dc5b10ca601042fd409980b2142a04bc00300b1024e28e85d70a2502462c282ef0afd020618989be80fb0cfc0a340758ada1dfa022c29308d100d601a869f006a0112033c2e903c6061202fc09101310156321824309d62362022c1cb0b7500d60e881c90b9d00a601489230126231a014c097013a22e2011c943118e08ac4a04011882a1362001c0b50005002e4c48038800702dc005800307e60ff4002899d05cd002e00581270016000c06282288017000c0058387136a076c215815902ce0a9c03a80ce8017078401a8029001600440f9802302f605dc23f80bf008a09d2011c011006a052c005802913a6008c022c3e3029a0862011c1f3008900460088003084e008c0bb8405063e0b82011c035029600a400184270022002c4e98023000608542138175080a100c05f80d506c60f8c0d88066806b00a40058035053e01540bb8403017e138202ac05503e6262413a80e5015d01561d28175080602fc1b540358052000c10a8035019901164c48274806b00a40088003006a109c011403582ea02fc0da4029802202f4001402382e62614203831f132100460d7800b800600440ed89b5070e0564215800b018a137c02f818f06f611d2005c003002210ac0ac800b03d208640018011136a0e1c0058023085605640cc805e8047056419284b08017029c14c8011001626d41d28022801700440018387136a002c0ac81928023004400180c5066d008e06480a1007100460f080a70022008c0bd89bb02ee11fc237815f005203941e881f3006900a6237847f01ca00a411883d1006b0e9414c804503da244c49e8967013625c2014c3a505320322011c011014e0154011802900fa00d4040407d85320c7c24180f080470e940ba840309060dba008c055002205ec0be81768023000c1ad8011005205cc07080868023015400181750022040c03e84368023000c213817500aa))) (q (q (ReplayFast.packedGroup 6 0xd601a803988720fcc210843f08b200540ec8079089208741a58055006f0cfc29840358046005401a854b08b210fc19c84390842150c1748541081e152410881fd059a0cfc2a24035806a008c00a840b0a760ce42964035877a07440118015018e041429d8459067214bc084852c804710bc0138003085e006c00ac01508b2008c018c0090186011a011c01508b2000c01340158062008c0048015018618a200ac003002900c60118015032e067c00186128047006400480230b420ce401189b3087e0ba400480310c3900ce03580690d89008e00c8339002a000c21c840f087e0ba44d981970b3e183403c80230c09005600c8009004e10fc19c843908420ba420780330336169431d86410c72005424482110542161a019c0090c3a1684018c623005b186c2448211094212b40d3861e80470a8424480890422161a00dc0090186155c2e2856a8033006400d401d8012018200dc0b9004d006622d8438802f00dc1e283c30ce9003e2268438801716a430280690a5900161dc804480030014000800f0fd6002c1d18017006205d4001815b02b2136c01180710031005e1b8808f06ba1c3a007c001000a0d4c1eb870301ca03a400b804b073a0cbc001803509f6003a002c00106a6111c1eb8703000a03a4025836700060da4047801d007a0162000c703000200141eb801b005a0da4025401b8e060d4c197800107ae00cc047801d133e00e41ef842f03c2006a01cc03307be001402483030652078400481a280030c8400040178156005c4c483690071005e0198017011d000630983d706a60cbc2a883d701061c0c1eb83530076018c0fd881500020cbc1df81fd0ba61e440e780810956132c245822104721e541aa841506f1018e3d181fd0f0d00ee0008353065e0f5c031803b0f46177c0378081095604dc182859080c705b403a8063039e119c28f800d0aa20da42e1403b87ae00041a9832f0076020c03785b080770204255803b010700242e287448103037408d813b0012054c314401785a20072000c0170e060f5c1a9832f01020f7c041820f010a04ac309865f0b62026c000408381020dc41ae870f01e102063f5800b80160dca03fc33d0286124203cc607032e14ba038c241045e24fa031c0d309ee171a028c2a7061e108c07f8203050901360c0850d0482089c45e40478c52117430940438d921b1401086c6804f002404c402585420bb41bf402185d60cf42258490803b0df410d40199186089c462401787460c8a00ac617011218ea009c1cf004100260048047026a0022007c65f0c8e18d433c85fb0d7e19f2004c00f0012137c009400980120e7c009800e8013003c0048013816e01c2004c00f0012004c04f80a08027020400986df0141004e028847b01d9003e009800f00e1004e009842b08720e7c00980c50106003c00c80ae801f02d40074013801e00540048017003a004c0128299062a009c27880e70095009e00780150026009400b839501d60bc405f84e700f10096178831501dd004e00780150012005c0758185063a02fc009829900f225a414a804280270ccc2c68012803b003c00a8009003a0bc418a8017004e0e9404a89810532012a00ec017074a07540138247063a1a1a00ac00f0a06020c4df831703e20f2400a80a5038e0f140804015814607c2007c015001e020c038401b8ade197a00cc0c909c60a5405e80c1016500560048501001f00240128015003a009400680630a060054007842b00120c7c00c81b501ce013415682dc80330c7c140842b0012268400d80e706d2119400c4063802a0094004801d014101360268018802b003c0128009002a140c004835b0ed20a0418f809500c6058c089406386b61a3c0438019080a085425b401580c60e9418f814d002a0272031c0a102c6027c028847b1011014613582710d41007636f809e801f024403f8503004a003a00dc299000a018c48e801d1269003e18a82f1001a03ac00d800f05ca010c25484ed023201440d281070c0d014614c802b00a2024c037891c812301fc0128503062a0bc405380eb029a0e5405f8091012e239c11b80da814f140c18a82f106b600243b48095023e1aa2010c33b0041009e1d281d501ce06d41b680f9004e0fd43908122813b075400c80e704f901fe0128317137e0e9410e807e803703ac331833d003502461788319012e003c048407f937e0e9414f8038804b002403f80c5014e02c41ad82a7013a0094354409d814e085404e40a7818a0e940ea82470162006407c80a68163039c10581b4813f0d7c06f837080ff027c00480bf019610a418e8185114602c44b9807f050e001403c407f86b616dc1b480df054601fc26340cb813e02fc06583a5030a08244b9800f00f1032e04f831c817f0fec087409f8a06027a056c2b9136e122a053c42b0315022e19e8053852a02ca004c0530012022c24980708117014c0048071019e109421d84390102020c1748395073e032c27180bd011602fc19f80cc81170f143ec85050a0e04bc22f841b026618ea026c1650099014e05b8008807f0c3401f825c80370c64178800d0aa2247a004c01b01c2014c00d8409001e0c1c25484e50856200c05680a7002e0344004808a815b006c06b804280a7006c05680a7002e1fd42088307001e0344128800980a60edc00440ad81ae006c18381c7001e) (ReplayFast.packedGroup 6 0x2c1f982668017002c25a843f074619da005c4b500160ee432680d90875002e05c800b000a12d4168865b0cc2004c0e785ac80270bb4134400b800612d4306400588760fe425a806502ee002c0098005003e1bc419080250172182c0278020804b002c21d83f900ca05dc25a8005078d007e002800b08760fe4032817707e612d41e38981000a002c25a801f0ef601b42bb401f800a002c21d83f900ca05dc25a83c70172004c00f81970b0200f42c94005887e0e8c00584b500ca10ec1fb82c903220fe40bb80050c161bfc372870b07d2183a002c06508760fdc00584b505920b4408081910832004c00f800500d2163c2cd85930aee0fa42cc40058bc217442ee85e30a360a4c15280048027002c21d83f900ca05dc1fb84b505a21bec20680130f36106416481910bb61edc3c18101039e0c843de82930055004e21d83f900ca05dc16884b500161bec036858880170c8416884b500ca10ec1fb843f07f205dc012800b0caa0b2c0a882c903220a641b4860702de0132005c02508760fe40328177002602a4005801300ca10ec1fb819105920fe40bb840f087e0e8c01c83c50022182c3258665081a073c1dc807c8027009c012843b07f201940bb843f072a103c1fb82d10b520b240c885ab0b3e169c00983210071009e012801f08760fe4032817707ee106430281970a5900960128027017210ec1fc806502ee167c0358000804b0b44012802708760fe403281770c0d0096012802780da0002012c43b07f201940bb860b067a0bac150801f0876103c25a89bf004a017416c4025875e061c07d8182803f26fc0138025003e01bc0368510803f009c01989bf003e1722013c03500660c8416889bf0172009c39c874300221962013c0b9064200d401282d1137e01b42af80270ac500d60198025096a26fc39f806d0ac900ce012840d0642019421d83f7096a0b444df841905920644019874b0b961cc43ad87550ea2073c1dc8293064d00ce21d83f700ca26fc0c882c908320094190840f087e0b44310840d00661d342e68735038e1d4c0e782a512fe1d72019c395002600443954013878a10341dc829300e6004c4d44025864210ec1fc806502ee10fc1ca840f07ee12d416889bf0d961b341e280250592064430586c309aa115a012c065003e0092015c3b9068d009e03689bf006a15a2012c43b07f205dc25a843f05a226fc2de86cb01720e8c36683c50085007e21d83f900ca05dc4df80330a4626fc21d83f900ca05dc019806f0ab90046179808a800b0bd409e40018002001429181c1002211042934005800200140018529039606fc28783770a4d00460008005039e06ec2874001802a007c29580110a5e00041cf853504360844002832d00b500063ed852f000a000401c8535043a08441cb83c50792258a00fc005000200e4008852f003e0094296401f800a000401c83b9082e0a4401b808d0a6a10841cf84d6802300140008039003e0a9c18680e304ba11e4295820305220ee4013853b084611641ca839f06ca14d42aa80110a4e075c01f8524804f10bc00a401f802a14b42058005000200e400f8005000200e4013828d052214ac1968296804f001422c839f0a6a0e5400080730071007e1d98536800b009c2998015000a0a541cf8535003e0e5417485370782137408c80470685001600281310029009e0028015004e00e200fc0050a5a0054299802b0072121c1d1852f087a0a8417583f5003e0dac25183ca805700ac2978015096a14d4002852d0a6600d6175808a80570b4400a4005802a14cc02480350a5e0c3c33d84870a560a6401580390772225c025850f000a14a40018523096a073c06a8534806b005402280490a660a5401a853680970c3c25a80508093005429982f30a5e19ec29582e9090e00e41dc802b096a14d420a808d008f0cec2984045807200661d18018807b07f4033403b872e05e201cc539007219140cd803a807314e401c803b8012189a01cc1970006184201ac3c300fd009e1d181308003009c00180010061009e0138001874600041a8843e80031fec00083a300ad00be00180090ab1005601380030061003e00a8009001e188200dc0090c35005600a80030062006621c83f507e6003c09882bf087d0056004802f002a053403b8060802b006400a840d081600bc013800f0012006c362803b067a0a3c14d889a8037002401a40198012186200ac02f004e006400d80390342005401dc009076204e43634015802a009a01cc027001e002438f83b10261006e017801905ea0cf41a284c10946002408480390e3a04e400d403985ea0cf41a284c10946042420b83af001206840ee87e5076a183c01ac1390c3500be00780ba804700240ca401b832a1b0200cc01b00120064011855b03be00ba011c009003210fc174800f0ac60ec42af833d051e205c03f84bf12ee159c00483c3101e15a41d085648033006c00ac131001f002400a8023001e15ac22c843f067210e4210855f05d215741fa840f0aca084412582cd067e1582007c0150032008c007851f08720fd41b581fb0842146c22c85170422103c19c8515087e0ba4166833f0a31003e00a80350076116419c84390842003c2bb85730ae2102c15080390a7e07442bc818902fe126a01cc0390075003e01d832d001d00d601a803b802a006e01380030035)) (q (ReplayFast.packedGroup 4 0x4e009805e801b003400d40158002004c00380030052017c05d807b062d001e0098003000200a400385b4802713ec0174007888200242ac8006801f0004310819b0c7d001600080050006002430f863d03360002006c19b0c71002e0008005800a065c00580150c1e004c01c800d098a117c01d800e8027006400a400b800a065c00a800b001f1f6c306400b800a065c00a860b0926181c00e800b0626181415082e9083e022410882db095e128c24480b90b3d0016002803100121f6c3114005802600c4007801f0926005c0048023000a0ba4016861c803f0c4c0058022802f0024007801d01721682007c031001e0e8c0188013003a001417484150012188401c83c50756187a009c0090bf900460628014801b0c24020400b800600144df85fd000a148c00584b505a201e4044821105f2086c4944005887e0e8c01c801f137e0b4421d80050016004c25a815100220fcc13380b902d6003430e821112360be40004011801626fc00b80110c41005e168800b137e157c3a4830900a60cec3a3401380160f541e284b505a2005c009401f832e000200bc4b50799004e10d801312be255411288ea8027004c4a5822f11a5004e110823b11b9002e25a800b0cda10fc25a83a30cee0b4425a8661052a10fc25a83a305e6005c03f400b8876) (ReplayFast.packedGroup 0 0xb001200040038003001e0054008800d0602004c03280ad0009)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15504 : (runProg 6 (evenMask 217) (s15504,get4 s15504 0) p15504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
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
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h76 h79 h80 h84 h94 h100 h103 h109 h114 h117 h118 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u15 := (R u79 Z705 79)
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u68 := (R (R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84) u100 100)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s15504 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6080,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u114 Z1744 114),(R u121 Z2961 121),(R (R Z5075 u20 20) u84 84)⟩,⟨⟨(R Z488 u76 76),Z6612,(R Z488 u76 76),(R Z488 u76 76)⟩,(R u7 Z1990 7),Z3505,Z5194⟩,⟨⟨Z1032,Z6896,Z1032,Z1032⟩,Z2255,Z3881,(R (R Z5393 u109 109) u117 117)⟩,⟨(R u28 Z1346 28),Z2647,(R Z4863 u76 76),Z5715⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6228 u75 75),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u36 Z1820 36),(R u121 Z3046 121),(R (R Z5095 u20 20) u84 84)⟩,⟨⟨(R Z620 u15 15),Z6688,(R Z620 u15 15),(R Z620 u15 15)⟩,(R u57 Z2086 57),Z3707,Z5258⟩,⟨⟨Z1105,(R Z7223 u75 75),Z1105,Z1105⟩,Z2310,(R (R (R Z4751 u20 20) u76 76) u84 84),(R Z5435 u109 109)⟩,⟨(R u28 Z1406 28),Z2697,(R (R Z4906 u20 20) u84 84),(R Z5765 u109 109)⟩⟩,⟨⟨⟨Z267,Z6380,Z267,Z267⟩,(R u36 Z1836 36),(R u126 (R u121 Z3157 121) 126),(R (R Z5122 u20 20) u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z6802 u68 68),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2175,Z3759,Z5314⟩,⟨⟨Z1197,(R Z7778 u95 95),Z1197,Z1197⟩,(R u63 Z2415 63),(R Z4774 u76 76),(R Z5469 u117 117)⟩,⟨(R u62 Z1507 62),Z2826,Z4939,(R Z5820 u109 109)⟩⟩,⟨⟨⟨(R u65 Z422 65),Z6492,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1945 u46 46),Z3351,(R (R Z5160 u20 20) u84 84)⟩,⟨⟨(R u114 Z899 114),(R Z6874 u68 68),(R u114 Z899 114),(R u114 Z899 114)⟩,(R (R Z2238 u75 75) u111 111),Z3854,Z5363⟩,⟨⟨(R u121 Z1274 121),(R Z7830 u111 111),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u121 Z2547 121),(R (R Z4805 u76 76) u109 109),(R Z5517 u117 117)⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z2914,Z5037,(R (R Z5996 u68 68) u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6160 u111 111),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u114 Z1757 114),(R u62 (R u57 Z2966 57) 62),(R (R (R Z5080 u20 20) u84 84) u109 109)⟩,⟨⟨Z503,Z6636,Z503,Z503⟩,(R u7 Z1996 7),Z3550,(R Z5204 u117 117)⟩,⟨⟨Z1049,(R Z6909 u75 75),Z1049,Z1049⟩,(R u36 Z2260 36),Z3885,Z5401⟩,⟨(R (R (R Z1388 u75 75) u92 92) u95 95),Z2660,(R Z4871 u76 76),(R Z5734 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6252 u77 77),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u36 Z1824 36),(R u121 Z3059 121),(R (R Z5100 u20 20) u84 84)⟩,⟨⟨Z652,(R Z6708 u111 111),Z652,Z652⟩,(R u121 Z2117 121),Z3713,Z5266⟩,⟨⟨(R (R Z1127 u94 94) u118 118),(R Z7274 u75 75),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R (R Z2320 u46 46) u61 61),(R (R (R Z4755 u20 20) u76 76) u84 84),Z5454⟩,⟨Z1447,Z2723,(R (R Z4911 u20 20) u84 84),(R Z5779 u117 117)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z6408,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,Z1879,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R Z5138 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z6856 u68 68),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2185 u122 122),Z3763,Z5320⟩,⟨⟨(R Z1207 u20 20),Z7801,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z4779 u76 76),Z5474⟩,⟨(R u62 Z1515 62),(R (R (R Z2872 u103 103) u117 117) u127 127),Z4956,(R Z5848 u117 117)⟩⟩,⟨⟨⟨Z452,(R Z6524 u111 111),Z452,Z452⟩,Z1954,Z3385,(R (R (R Z5169 u20 20) u84 84) u109 109)⟩,⟨⟨(R u114 Z910 114),(R Z6879 u68 68),(R u114 Z910 114),(R u114 Z910 114)⟩,Z2242,Z3861,Z5370⟩,⟨⟨(R u121 Z1280 121),(R Z7843 u111 111),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u114 Z2602 114),(R Z4810 u76 76),(R Z5551 u109 109)⟩,⟨(R u1 Z1678 1),(R u57 Z2939 57),(R (R Z5059 u20 20) u84 84),(R Z6012 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6184 u75 75),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u36 Z1773 36),(R u63 (R u57 Z3019 57) 63),(R (R Z5085 u20 20) u84 84)⟩,⟨⟨(R u28 Z549 28),(R Z6664 u111 111),(R u28 Z549 28),(R u28 Z549 28)⟩,(R u36 Z2042 36),Z3610,Z5212⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z7027,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,Z2274,(R Z4736 u76 76),Z5420⟩,⟨(R (R (R Z1392 u75 75) u92 92) u95 95),Z2664,(R (R Z4881 u76 76) u109 109),Z5745⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6272 u77 77),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u36 Z1828 36),(R u28 Z3080 28),(R (R (R Z5111 u20 20) u84 84) u117 117)⟩,⟨⟨(R u80 Z691 80),(R Z6726 u68 68),(R u80 Z691 80),(R u80 Z691 80)⟩,(R Z2131 u109 109),Z3719,(R (R Z5288 u109 109) u117 117)⟩,⟨⟨(R u7 Z1137 7),Z7547,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u126 Z2391 126),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),Z5459⟩,⟨Z1461,(R Z2744 u61 61),(R (R Z4919 u20 20) u84 84),(R (R Z5792 u109 109) u117 117)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R Z6440 u111 111),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,Z1897,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5145 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z6861 u68 68),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2189,Z3806,Z5337⟩,⟨⟨(R (R (R Z1233 u72 72) u84 84) u87 87),Z7810,(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,(R u80 Z2498 80),(R Z4790 u76 76),(R Z5483 u109 109)⟩,⟨(R u62 Z1520 62),(R (R (R Z2876 u87 87) u103 103) u127 127),Z5007,(R Z5942 u111 111)⟩⟩,⟨⟨⟨Z472,(R Z6576 u95 95),Z472,Z472⟩,Z1968,Z3425,(R (R Z5175 u20 20) u84 84)⟩,⟨⟨(R Z942 u20 20),(R Z6885 u77 77),(R Z942 u20 20),(R Z942 u20 20)⟩,Z2246,Z3868,Z5377⟩,⟨⟨Z1313,Z7848,Z1313,Z1313⟩,(R (R (R u114 Z2611 114) u118 118) u122 122),(R Z4849 u76 76),Z5610⟩,⟨(R u65 Z1695 65),(R (R u57 Z2948 57) u61 61),(R (R (R Z5065 u20 20) u84 84) u109 109),(R Z6028 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6208 u75 75),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R (R Z1814 u67 67) u100 100) u103 103),(R u63 (R u57 Z3031 57) 63),(R (R Z5091 u20 20) u84 84)⟩,⟨⟨(R u28 Z560 28),Z6676,(R u28 Z560 28),(R u28 Z560 28)⟩,(R (R Z2077 u100 100) u103 103),Z3663,Z5222⟩,⟨⟨Z1079,Z7148,Z1079,Z1079⟩,(R Z2291 u76 76),(R (R Z4743 u76 76) u109 109),Z5429⟩,⟨(R u28 Z1398 28),(R u36 Z2674 36),(R (R Z4894 u76 76) u117 117),Z5754⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z6292 u77 77),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u36 Z1832 36),(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R Z5117 u20 20) u84 84)⟩,⟨⟨(R u80 Z800 80),(R (R (R Z6755 u68 68) u75 75) u95 95),(R u80 Z800 80),(R u80 Z800 80)⟩,(R Z2162 u46 46),Z3738,(R Z5303 u117 117)⟩,⟨⟨(R u7 Z1146 7),(R Z7656 u95 95),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2402,(R (R (R Z4765 u20 20) u76 76) u84 84),Z5464⟩,⟨(R (R (R Z1496 u77 77) u94 94) u95 95),(R u62 Z2786 62),Z4934,Z5799⟩⟩,⟨⟨⟨(R u7 Z341 7),Z6468,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1925,Z3323,(R (R Z5150 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),(R (R Z6866 u68 68) u111 111),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2212,Z3829,Z5345⟩,⟨⟨(R u121 Z1265 121),(R Z7824 u111 111),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u57 Z2525 57),(R Z4799 u76 76),(R Z5499 u117 117)⟩,⟨(R Z1574 u15 15),(R Z2900 u64 64),(R Z5021 u109 109),(R Z5976 u68 68)⟩⟩,⟨⟨⟨Z484,(R (R Z6592 u95 95) u111 111),Z484,Z484⟩,(R Z1975 u118 118),Z3446,(R (R Z5185 u20 20) u84 84)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z6890,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,(R u36 Z2251 36),Z3876,(R Z5382 u109 109)⟩,⟨(R (R Z1339 u94 94) u122 122),Z2634,(R (R Z4855 u76 76) u117 117),(R Z5648 u117 117)⟩,⟨Z1706,(R u121 Z2957 121),(R (R Z5070 u20 20) u84 84),Z6060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6092 u111 111),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u114 Z1746 114),(R u121 Z2962 121),(R (R Z5077 u20 20) u84 84)⟩,⟨⟨(R Z489 u76 76),(R Z6620 u111 111),(R Z489 u76 76),(R Z489 u76 76)⟩,(R u7 Z1992 7),Z3519,Z5195⟩,⟨⟨Z1044,(R Z6898 u111 111),Z1044,Z1044⟩,(R u36 Z2256 36),Z3882,Z5398⟩,⟨(R u28 Z1347 28),Z2655,(R Z4866 u76 76),Z5720⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6232 u75 75),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u36 Z1821 36),(R u121 Z3047 121),(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R Z621 u15 15),(R Z6692 u111 111),(R Z621 u15 15),(R Z621 u15 15)⟩,(R u57 Z2089 57),Z3708,Z5261⟩,⟨⟨Z1108,(R (R Z7261 u75 75) u95 95),Z1108,Z1108⟩,Z2313,(R (R (R Z4752 u20 20) u76 76) u84 84),Z5438⟩,⟨(R u28 Z1407 28),(R u114 Z2703 114),(R (R Z4907 u20 20) u84 84),(R Z5766 u109 109)⟩⟩,⟨⟨⟨Z290,(R Z6392 u111 111),Z290,Z290⟩,(R u36 Z1837 36),(R u62 Z3192 62),(R (R (R Z5123 u20 20) u84 84) u117 117)⟩,⟨⟨(R u1 Z823 1),(R (R Z6849 u68 68) u95 95),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2177,Z3760,Z5316⟩,⟨⟨(R Z1203 u20 20),(R Z7787 u95 95),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2475 u46 46) u64 64),(R Z4775 u76 76),Z5470⟩,⟨(R u62 Z1509 62),(R u63 Z2827 63),(R Z4944 u109 109),(R Z5821 u109 109)⟩⟩,⟨⟨⟨(R (R Z436 u75 75) u77 77),(R Z6500 u95 95),(R (R Z436 u75 75) u77 77),(R (R Z436 u75 75) u77 77)⟩,(R Z1949 u46 46),Z3357,(R (R Z5163 u20 20) u84 84)⟩,⟨⟨Z907,(R (R Z6875 u68 68) u111 111),Z907,Z907⟩,(R Z2239 u75 75),Z3858,Z5366⟩,⟨⟨(R u121 Z1276 121),Z7832,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2548 121),(R Z4806 u76 76),Z5519⟩,⟨Z1659,Z2923,Z5048,(R Z6000 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6168,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u114 Z1758 114),(R u62 (R u57 Z2971 57) 62),(R (R Z5081 u20 20) u84 84)⟩,⟨⟨(R Z514 u15 15),(R Z6644 u111 111),(R Z514 u15 15),(R Z514 u15 15)⟩,(R u7 Z1997 7),Z3570,Z5205⟩,⟨⟨Z1054,(R Z6911 u75 75),Z1054,Z1054⟩,(R u36 Z2262 36),Z4665,Z5409⟩,⟨(R (R Z1389 u92 92) u95 95),Z2661,(R Z4874 u76 76),Z5735⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6260 u77 77) u95 95),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u36 Z1825 36),(R u121 Z3060 121),(R (R Z5102 u20 20) u84 84)⟩,⟨⟨Z657,(R Z6713 u68 68),Z657,Z657⟩,(R u121 Z2119 121),Z3715,(R Z5269 u109 109)⟩,⟨⟨(R (R Z1128 u94 94) u118 118),(R Z7278 u75 75),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R u126 Z2386 126),(R (R (R Z4757 u20 20) u76 76) u84 84),Z5455⟩,⟨Z1450,Z2731,(R (R Z4914 u20 20) u84 84),(R Z5783 u117 117)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z6416 u95 95),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,Z1888,(R u63 Z3228 63),(R (R Z5141 u20 20) u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z6857 u68 68),(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2186 u122 122),Z3792,Z5322⟩,⟨⟨Z1223,Z7802,Z1223,Z1223⟩,Z2491,(R Z4782 u76 76),Z5476⟩,⟨(R u62 Z1516 62),(R (R (R Z2873 u87 87) u117 117) u127 127),Z4961,Z5850⟩⟩,⟨⟨⟨Z453,Z6528,Z453,Z453⟩,Z1957,Z3386,(R (R (R Z5170 u20 20) u84 84) u109 109)⟩,⟨⟨(R Z911 u84 84),(R Z6880 u68 68),(R Z911 u84 84),(R Z911 u84 84)⟩,Z2243,Z3862,Z5371⟩,⟨⟨Z1288,Z7844,Z1288,Z1288⟩,(R (R (R u114 Z2607 114) u118 118) u122 122),(R Z4811 u76 76),(R Z5559 u109 109)⟩,⟨(R u65 Z1689 65),(R u57 Z2940 57),(R (R Z5060 u20 20) u84 84),(R Z6016 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6188 u75 75),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1791,(R u57 Z3022 57),(R (R Z5086 u20 20) u84 84)⟩,⟨⟨(R u28 Z554 28),Z6668,(R u28 Z554 28),(R u28 Z554 28)⟩,Z2044,Z3620,(R Z5214 u109 109)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z7029,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z2280,(R Z4740 u76 76),Z5422⟩,⟨(R (R Z1393 u75 75) u95 95),Z2665,(R Z4884 u76 76),(R Z5747 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6276 u77 77),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u36 Z1829 36),(R u28 Z3091 28),(R (R Z5112 u20 20) u84 84)⟩,⟨⟨Z696,(R (R Z6731 u68 68) u75 75),Z696,Z696⟩,(R Z2157 u46 46),Z3722,(R Z5290 u109 109)⟩,⟨⟨(R u7 Z1141 7),Z7548,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2393 126),(R (R (R Z4761 u20 20) u76 76) u84 84),(R Z5460 u117 117)⟩,⟨Z1464,(R u62 Z2774 62),Z4921,(R Z5793 u109 109)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6448,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5146 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z6862 u68 68),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2196,Z3823,Z5341⟩,⟨⟨(R u57 Z1239 57),Z7813,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2501 u111 111) u128 128),(R Z4792 u76 76),(R Z5485 u109 109)⟩,⟨(R u63 Z1557 63),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z5010,(R Z5956 u68 68)⟩⟩,⟨⟨⟨Z473,(R Z6580 u95 95),Z473,Z473⟩,(R Z1971 u118 118),Z3428,(R (R Z5176 u20 20) u84 84)⟩,⟨⟨Z943,Z6887,Z943,Z943⟩,(R u36 Z2247 36),Z3873,(R Z5378 u117 117)⟩,⟨⟨Z1322,(R Z7849 u111 111),Z1322,Z1322⟩,(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z4850 u76 76),Z5615⟩,⟨(R u65 Z1698 65),(R u121 Z2954 121),(R (R Z5066 u20 20) u84 84),(R Z6036 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6212 u75 75),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1816 u67 67) u100 100) u103 103),(R u57 Z3032 57),(R (R Z5092 u20 20) u84 84)⟩,⟨⟨(R u28 Z562 28),(R Z6677 u111 111),(R u28 Z562 28),(R u28 Z562 28)⟩,(R (R (R Z2078 u72 72) u100 100) u103 103),Z3672,(R Z5231 u117 117)⟩,⟨⟨Z1080,Z7154,Z1080,Z1080⟩,(R (R Z2292 u76 76) u100 100),(R Z4746 u76 76),Z5432⟩,⟨(R u28 Z1400 28),(R u36 Z2683 36),(R Z4895 u76 76),Z5756⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6368 u95 95),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u36 Z1833 36),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R Z5118 u20 20) u84 84)⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),(R (R Z6760 u68 68) u75 75),(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,Z2167,Z3739,Z5304⟩,⟨⟨(R u7 Z1148 7),Z7678,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u63 Z2404 63),(R (R (R Z4766 u20 20) u76 76) u84 84),(R Z5465 u109 109)⟩,⟨(R (R (R Z1497 u77 77) u94 94) u95 95),(R u62 Z2787 62),Z4935,Z5800⟩⟩,⟨⟨⟨(R u1 Z392 1),Z6472,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1928,Z3325,(R (R Z5152 u20 20) u84 84)⟩,⟨⟨Z859,(R Z6867 u68 68),Z859,Z859⟩,Z2213,Z3830,Z5347⟩,⟨⟨(R u121 Z1268 121),Z7825,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 (R u114 Z2535 114) 121),(R Z4802 u76 76),Z5500⟩,⟨Z1606,(R Z2904 u64 64),Z5024,(R Z5980 u68 68)⟩⟩,⟨⟨⟨Z485,(R Z6596 u95 95),Z485,Z485⟩,(R Z1976 u118 118),Z3452,(R (R (R Z5187 u20 20) u84 84) u117 117)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z6892 u95 95),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,Z2252,Z3877,Z5385⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z2643,(R Z4856 u76 76),Z5712⟩,⟨Z1712,(R u121 Z2958 121),(R (R Z5071 u20 20) u84 84),(R Z6068 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6100,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u114 Z1755 114),(R u121 Z2963 121),(R (R Z5078 u20 20) u84 84)⟩,⟨⟨Z491,Z6628,Z491,Z491⟩,(R u7 Z1993 7),Z3524,Z5197⟩,⟨⟨Z1046,Z6899,Z1046,Z1046⟩,(R u36 Z2257 36),Z3883,(R Z5399 u117 117)⟩,⟨(R u28 Z1349 28),Z2656,(R (R Z4868 u76 76) u109 109),(R Z5729 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6244 u77 77),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u36 Z1822 36),(R u121 Z3048 121),(R (R (R Z5098 u20 20) u84 84) u117 117)⟩,⟨⟨(R Z623 u15 15),Z6700,(R Z623 u15 15),(R Z623 u15 15)⟩,(R u57 Z2095 57),Z3710,(R Z5264 u117 117)⟩,⟨⟨Z1114,(R Z7266 u75 75),Z1114,Z1114⟩,(R (R Z2316 u46 46) u61 61),(R (R (R Z4753 u20 20) u76 76) u84 84),(R Z5439 u117 117)⟩,⟨(R u28 Z1410 28),(R (R Z2717 u84 84) u100 100),(R (R Z4908 u20 20) u84 84),Z5771⟩⟩,⟨⟨⟨Z293,Z6400,Z293,Z293⟩,(R u36 Z1838 36),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R Z5124 u20 20) u84 84)⟩,⟨⟨(R u1 Z828 1),(R (R Z6851 u68 68) u95 95),(R u1 Z828 1),(R u1 Z828 1)⟩,Z2180,Z3761,Z5317⟩,⟨⟨(R Z1205 u20 20),Z7798,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z4776 u76 76) u109 109),Z5471⟩,⟨(R u62 Z1510 62),(R u63 Z2830 63),Z4947,Z5844⟩⟩,⟨⟨⟨Z440,Z6508,Z440,Z440⟩,(R Z1950 u46 46),Z3382,(R (R (R Z5165 u20 20) u84 84) u109 109)⟩,⟨⟨(R u114 Z908 114),(R Z6876 u68 68),(R u114 Z908 114),(R u114 Z908 114)⟩,(R (R Z2240 u75 75) u111 111),Z3859,Z5368⟩,⟨⟨(R u121 Z1277 121),Z7833,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u114 Z2589 114),(R Z4808 u76 76),(R Z5534 u109 109)⟩,⟨(R u1 Z1672 1),(R (R Z2925 u118 118) u128 128),(R (R Z5057 u20 20) u84 84),(R Z6004 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6172 u75 75) u77 77),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1760 u100 100),(R u62 (R u57 Z2972 57) 62),(R (R Z5083 u20 20) u84 84)⟩,⟨⟨(R Z515 u15 15),Z6648,(R Z515 u15 15),(R Z515 u15 15)⟩,Z2030,Z3589,Z5206⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z6912 u75 75),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2269,Z4667,(R Z5413 u117 117)⟩,⟨(R (R (R Z1390 u75 75) u92 92) u95 95),Z2662,(R (R Z4876 u76 76) u109 109),Z5736⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6264 u77 77),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u36 Z1826 36),(R Z3069 u127 127),(R (R Z5105 u20 20) u84 84)⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z6723 u68 68),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,(R u121 Z2123 121),Z3716,(R Z5273 u117 117)⟩,⟨⟨(R u7 Z1132 7),(R (R Z7287 u75 75) u111 111),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 Z2388 126),(R (R (R Z4758 u20 20) u76 76) u84 84),(R Z5456 u109 109)⟩,⟨Z1455,Z2735,(R (R Z4916 u20 20) u84 84),(R Z5784 u117 117)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z6424,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,Z1894,(R u63 Z3229 63),(R (R Z5143 u20 20) u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z6858 u68 68),(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z2187 u122 122),Z3801,Z5324⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z7804,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,(R u80 Z2493 80),(R Z4788 u76 76),Z5478⟩,⟨(R u62 Z1518 62),(R (R (R Z2874 u87 87) u103 103) u117 117),Z4963,Z5910⟩⟩,⟨⟨⟨Z456,Z6532,Z456,Z456⟩,Z1961,Z3388,(R (R Z5173 u20 20) u84 84)⟩,⟨⟨(R Z938 u20 20),(R (R Z6881 u68 68) u111 111),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u36 Z2244 36),Z3863,(R Z5374 u109 109)⟩,⟨⟨(R u28 Z1300 28),Z7845,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R Z4822 u76 76) u117 117),(R (R Z5562 u109 109) u117 117)⟩,⟨(R u65 Z1692 65),(R u57 Z2945 57),(R (R Z5062 u20 20) u84 84),(R (R Z6020 u68 68) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6192 u75 75),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1805,(R u63 (R u57 Z3029 57) 63),(R (R Z5088 u20 20) u84 84)⟩,⟨⟨Z555,Z6672,Z555,Z555⟩,(R u36 Z2047 36),Z3644,Z5215⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R Z7044 u75 75) u95 95),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,(R Z2289 u100 100),(R Z4741 u76 76),(R Z5423 u109 109)⟩,⟨(R u28 Z1395 28),Z2666,(R Z4886 u76 76),(R Z5748 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z6284 u77 77) u111 111),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u36 Z1830 36),(R Z3092 u64 64),(R (R Z5113 u20 20) u84 84)⟩,⟨⟨(R u80 (R u79 Z787 79) 80),(R (R Z6739 u68 68) u95 95),(R u80 (R u79 Z787 79) 80),(R u80 (R u79 Z787 79) 80)⟩,(R Z2159 u46 46),Z3733,(R Z5294 u117 117)⟩,⟨⟨(R u7 Z1143 7),Z7557,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 Z2394 126),(R (R (R Z4763 u20 20) u76 76) u84 84),Z5461⟩,⟨(R Z1469 u61 61),(R u62 Z2780 62),Z4923,(R Z5794 u109 109)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6452,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5148 u20 20) u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z6864 u68 68),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2207,Z3826,Z5342⟩,⟨⟨(R u57 Z1242 57),Z7814,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 Z2518 57),(R Z4794 u76 76),Z5489⟩,⟨(R u63 Z1560 63),Z2878,Z5016,(R (R Z5964 u68 68) u75 75)⟩⟩,⟨⟨⟨Z476,(R Z6584 u95 95),Z476,Z476⟩,(R Z1973 u118 118),Z3443,(R (R (R Z5183 u20 20) u84 84) u117 117)⟩,⟨⟨Z958,Z6888,Z958,Z958⟩,Z2249,Z3874,Z5379⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z2613,(R Z4852 u76 76),(R Z5630 u109 109)⟩,⟨(R u65 Z1700 65),(R u121 Z2955 121),(R (R Z5068 u20 20) u84 84),(R Z6040 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6216 u75 75),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1817 u67 67) u103 103),(R u57 Z3033 57),(R (R Z5093 u20 20) u84 84)⟩,⟨⟨(R u28 Z566 28),(R Z6680 u111 111),(R u28 Z566 28),(R u28 Z566 28)⟩,(R (R (R Z2079 u72 72) u100 100) u103 103),Z3675,Z5232⟩,⟨⟨Z1082,Z7163,Z1082,Z1082⟩,(R (R Z2293 u76 76) u100 100),(R Z4748 u76 76),Z5433⟩,⟨(R u28 Z1401 28),(R u114 Z2693 114),(R (R Z4904 u20 20) u84 84),Z5759⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6372,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u36 Z1834 36),(R (R Z3121 u92 92) u122 122),(R (R (R Z5119 u20 20) u84 84) u109 109)⟩,⟨⟨Z811,(R Z6799 u68 68),Z811,Z811⟩,Z2171,Z3756,(R Z5307 u117 117)⟩,⟨⟨(R u7 Z1149 7),Z7680,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u63 Z2407 63),(R Z4769 u76 76),Z5466⟩,⟨(R (R Z1498 u77 77) u94 94),(R u62 Z2792 62),Z4937,Z5808⟩⟩,⟨⟨⟨(R u1 Z398 1),Z6476,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1931,Z3326,(R (R (R Z5153 u20 20) u84 84) u117 117)⟩,⟨⟨Z864,(R Z6868 u68 68),Z864,Z864⟩,(R Z2236 u111 111),Z3831,(R Z5348 u117 117)⟩,⟨⟨(R u121 Z1270 121),Z7828,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 (R u114 Z2541 114) 121),(R Z4803 u76 76),(R Z5503 u117 117)⟩,⟨(R u28 Z1607 28),Z2910,(R Z5031 u109 109),(R Z5984 u68 68)⟩⟩,⟨⟨⟨Z486,(R Z6600 u95 95),Z486,Z486⟩,(R u7 Z1981 7),Z3498,(R (R (R Z5188 u20 20) u84 84) u117 117)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z6893,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,(R u36 Z2253 36),Z3878,(R Z5390 u109 109)⟩,⟨Z1341,Z2645,(R Z4859 u76 76),(R Z5713 u117 117)⟩,⟨(R u36 Z1723 36),(R u121 Z2959 121),(R (R Z5073 u20 20) u84 84),Z6072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z6104 u75 75),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1756,(R (R u121 Z2964 121) u122 122),(R (R Z5079 u20 20) u84 84)⟩,⟨⟨(R Z492 u76 76),Z6632,(R Z492 u76 76),(R Z492 u76 76)⟩,(R u7 Z1995 7),Z3545,Z5198⟩,⟨⟨Z1047,Z6900,Z1047,Z1047⟩,(R u36 Z2259 36),Z3884,Z5400⟩,⟨Z1358,Z2658,(R Z4869 u76 76),(R Z5730 u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6248 u77 77),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u36 Z1823 36),(R u121 Z3058 121),(R (R Z5099 u20 20) u84 84)⟩,⟨⟨(R Z625 u15 15),(R Z6704 u111 111),(R Z625 u15 15),(R Z625 u15 15)⟩,(R u121 Z2112 121),Z3712,Z5265⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R Z7267 u75 75),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R (R Z2318 u46 46) u61 61),(R (R (R Z4754 u20 20) u76 76) u84 84),Z5441⟩,⟨(R u28 Z1413 28),Z2722,(R (R Z4910 u20 20) u84 84),Z5772⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z6404,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,Z1871,(R u126 Z3198 126),(R (R Z5125 u20 20) u84 84)⟩,⟨⟨(R u1 Z830 1),(R (R Z6852 u68 68) u95 95),(R u1 Z830 1),(R u1 Z830 1)⟩,(R Z2183 u122 122),Z3762,Z5318⟩,⟨⟨Z1206,Z7799,Z1206,Z1206⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z4777 u76 76),(R Z5473 u109 109)⟩,⟨(R u62 Z1513 62),(R u63 Z2836 63),Z4950,(R Z5847 u117 117)⟩⟩,⟨⟨⟨Z450,Z6512,Z450,Z450⟩,Z1951,Z3384,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117)⟩,⟨⟨(R u114 Z909 114),(R (R Z6878 u68 68) u111 111),(R u114 Z909 114),(R u114 Z909 114)⟩,(R (R Z2241 u75 75) u111 111),Z3860,(R Z5369 u117 117)⟩,⟨⟨(R u121 Z1279 121),Z7835,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u114 Z2590 114),(R (R Z4809 u76 76) u117 117),(R Z5538 u117 117)⟩,⟨(R u1 Z1677 1),(R (R Z2930 u118 118) u128 128),(R (R Z5058 u20 20) u84 84),(R Z6008 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6180 u75 75),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1765,Z3018,(R (R (R Z5084 u20 20) u84 84) u117 117)⟩,⟨⟨(R Z519 u15 15),Z6652,(R Z519 u15 15),(R Z519 u15 15)⟩,(R u36 Z2041 36),Z3591,Z5211⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z7012,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,Z2271,(R (R (R Z4733 u20 20) u76 76) u84 84),Z5418⟩,⟨(R (R Z1391 u75 75) u92 92),Z2663,(R (R Z4878 u76 76) u109 109),Z5744⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6268 u77 77),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u36 Z1827 36),Z3071,(R (R (R Z5107 u20 20) u84 84) u109 109)⟩,⟨⟨(R u80 Z689 80),(R Z6725 u68 68),(R u80 Z689 80),(R u80 Z689 80)⟩,(R u121 Z2125 121),Z3718,Z5275⟩,⟨⟨(R u7 Z1135 7),(R (R Z7392 u77 77) u111 111),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2390 126),(R (R (R Z4759 u20 20) u76 76) u84 84),Z5457⟩,⟨Z1459,(R Z2740 u61 61),(R (R (R Z4917 u20 20) u84 84) u117 117),(R Z5791 u109 109)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6428,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1895,(R u63 Z3231 63),(R (R (R Z5144 u20 20) u84 84) u117 117)⟩,⟨⟨(R u65 Z847 65),(R Z6859 u68 68),(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z2188 u122 122),Z3803,Z5327⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u87 87),Z7808,(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,(R u80 Z2495 80),(R Z4789 u76 76),(R Z5481 u109 109)⟩,⟨(R u62 Z1519 62),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z4989,(R Z5918 u95 95)⟩⟩,⟨⟨⟨Z459,(R Z6572 u95 95),Z459,Z459⟩,Z1963,Z3422,(R (R (R Z5174 u20 20) u84 84) u117 117)⟩,⟨⟨(R Z940 u20 20),(R Z6884 u75 75),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2245,Z3866,Z5375⟩,⟨⟨(R u28 Z1302 28),(R Z7846 u111 111),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R u114 Z2610 114) u122 122),(R Z4828 u76 76),Z5606⟩,⟨(R u65 Z1694 65),(R u57 Z2947 57),(R (R Z5063 u20 20) u84 84),(R Z6024 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z6200 u75 75) u95 95),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z1813 u67 67) u100 100) u103 103),(R u63 (R u57 Z3030 57) 63),(R (R Z5089 u20 20) u84 84)⟩,⟨⟨(R u28 Z556 28),Z6673,(R u28 Z556 28),(R u28 Z556 28)⟩,Z2070,Z3645,(R Z5218 u117 117)⟩,⟨⟨Z1076,(R Z7049 u75 75),Z1076,Z1076⟩,(R (R Z2290 u76 76) u100 100),(R Z4742 u76 76),(R Z5427 u117 117)⟩,⟨(R u28 Z1397 28),(R u36 Z2672 36),(R Z4887 u76 76),Z5750⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z6288 u77 77),(R u36 Z159 36),(R u36 Z159 36)⟩,(R u36 Z1831 36),(R (R Z3118 u122 122) u128 128),(R (R Z5116 u20 20) u84 84)⟩,⟨⟨(R u80 (R u79 Z794 79) 80),(R Z6744 u68 68),(R u80 (R u79 Z794 79) 80),(R u80 (R u79 Z794 79) 80)⟩,(R Z2161 u46 46),Z3735,Z5296⟩,⟨⟨(R u7 Z1145 7),(R Z7601 u95 95),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2396 u109 109),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z5462⟩,⟨(R Z1470 u61 61),(R u62 Z2781 62),Z4924,Z5797⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z6460 u95 95),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),Z3319,(R (R (R Z5149 u20 20) u84 84) u109 109)⟩,⟨⟨(R u65 Z854 65),(R Z6865 u68 68),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2210,Z3827,(R Z5344 u109 109)⟩,⟨⟨(R u57 Z1248 57),Z7823,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u57 Z2524 57),(R Z4797 u76 76),Z5492⟩,⟨(R u63 Z1566 63),(R Z2899 u64 64),Z5019,(R (R Z5968 u68 68) u77 77)⟩⟩,⟨⟨⟨Z483,(R Z6588 u95 95),Z483,Z483⟩,(R Z1974 u118 118),Z3445,(R (R Z5184 u20 20) u84 84)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z6889,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,(R u36 Z2250 36),Z3875,Z5380⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z2632,(R Z4854 u76 76),Z5636⟩,⟨(R u65 Z1701 65),(R u121 Z2956 121),(R (R (R Z5069 u20 20) u84 84) u117 117),Z6056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z6224 u75 75) u111 111),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u36 Z1819 36),(R u57 Z3034 57),(R (R (R Z5094 u20 20) u84 84) u109 109)⟩,⟨⟨Z609,Z6684,Z609,Z609⟩,(R (R (R Z2081 u72 72) u100 100) u103 103),Z3677,Z5245⟩,⟨⟨Z1103,(R Z7167 u111 111),Z1103,Z1103⟩,(R (R Z2294 u76 76) u100 100),(R Z4749 u76 76),Z5434⟩,⟨(R u28 Z1404 28),(R u114 Z2694 114),(R (R Z4905 u20 20) u84 84),(R (R Z5764 u109 109) u117 117)⟩⟩,⟨⟨⟨Z247,Z6376,Z247,Z247⟩,(R u36 Z1835 36),(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R Z5120 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z6801 u68 68),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2173,Z3758,(R Z5308 u117 117)⟩,⟨⟨Z1182,(R Z7777 u95 95),Z1182,Z1182⟩,(R u63 Z2413 63),(R Z4773 u76 76),Z5468⟩,⟨(R u62 Z1504 62),Z2825,Z4938,(R Z5818 u109 109)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z6484 u111 111),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1937,Z3335,(R (R Z5155 u20 20) u84 84)⟩,⟨⟨(R u114 Z897 114),(R Z6869 u68 68),(R u114 Z897 114),(R u114 Z897 114)⟩,(R (R Z2237 u75 75) u111 111),Z3833,Z5350⟩,⟨⟨(R u121 Z1271 121),Z7829,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 (R u114 Z2542 114) 121),(R Z4804 u76 76),(R Z5513 u109 109)⟩,⟨(R u28 Z1611 28),Z2911,(R Z5034 u109 109),(R Z5988 u68 68)⟩⟩,⟨⟨⟨(R Z487 u76 76),Z6604,(R Z487 u76 76),(R Z487 u76 76)⟩,(R u7 Z1986 7),Z3501,(R (R Z5190 u20 20) u84 84)⟩,⟨⟨Z1023,Z6894,Z1023,Z1023⟩,Z2254,Z3880,(R Z5392 u109 109)⟩,⟨(R u28 Z1342 28),Z2646,(R (R Z4860 u76 76) u109 109),Z5714⟩,⟨Z1743,(R u121 Z2960 121),(R (R Z5074 u20 20) u84 84),Z6076⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15504 ok15504)
