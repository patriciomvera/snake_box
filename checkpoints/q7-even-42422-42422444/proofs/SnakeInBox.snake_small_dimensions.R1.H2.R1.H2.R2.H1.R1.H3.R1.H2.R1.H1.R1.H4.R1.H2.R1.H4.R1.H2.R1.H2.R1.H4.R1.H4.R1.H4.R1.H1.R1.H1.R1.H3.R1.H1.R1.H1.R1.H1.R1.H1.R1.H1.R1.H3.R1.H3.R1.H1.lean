import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s16001 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 972878683709308936) (lf 155653) (lf 155653)) (lf 3154468903) (lf 1008928926708908190) (lf 3391845)) (node (node (lf 10805715085) (lf 972858890352525332) (lf 10805715085) (lf 10805715085)) (lf 16711688377) (lf 16040960171) (lf 139650862661696)) (node (node (lf 18143888236565) (lf 118759604682840) (lf 18143888236565) (lf 18143888236565)) (lf 1026937276495052932) (lf 1108019663920054450) (lf 9372026952319524274228)) (node (lf 29140078338083) (lf 16174915729) (lf 3211535) (lf 1103478675124649996))) (node (node (node (lf 4630585349) (lf 999873891047030792) (lf 4630585349) (lf 4630585349)) (lf 35737416622125) (lf 15369789603) (lf 3449251)) (node (node (lf 14161191059) (lf 972862188887408666) (lf 14161191059) (lf 14161191059)) (lf 106115691405471) (lf 15906676941) (lf 2031736)) (node (node (lf 6375612447) (lf 972885278631592004) (lf 6375612447) (lf 6375612447)) (lf 7047012361) (lf 974951) (lf 8855392030659290234956)) (node (lf 1324114368627269666) (lf 1744981) (lf 3277089) (lf 134701181108260))) (node (node (node (lf 145136608681988) (lf 666609717644263436) (lf 145136608681988) (lf 145136608681988)) (lf 12953460881) (lf 1099008066820014244) (lf 3539327)) (node (node (lf 117110136283269) (lf 828759099599880230) (lf 117110136283269) (lf 117110136283269)) (lf 106115691389105) (lf 16040911055) (lf 9371864809538799108124)) (node (lf 1318945) (lf 42336231399437) (lf 3113076) (lf 125359358771296)) (node (lf 101166211170440) (lf 8120901717) (lf 3375413) (lf 134704671424600))) (node (node (node (lf 1216014783430770704) (lf 7010456383720266088468) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 1387172460461703188) (lf 1071983720075411622) (lf 136350985551916)) (node (node (lf 10404368998033204142098) (lf 972878686393663536) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 14161633475) (lf 974947) (lf 8486529189186280128556)) (node (lf 1008911880453079184) (lf 7449862223) (lf 3252619) (lf 9150666049822886068324)) (node (lf 26941055082509) (lf 120410684874907) (lf 3211591) (lf 7010429355525432049672)))) (node (node (node (node (lf 1161964990027153412) (lf 7305766411889671651336) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 7449600047) (lf 1144036915530023070) (lf 3342697)) (node (node (lf 11879456905) (lf 891813891356016662) (lf 11879456905) (lf 11879456905)) (lf 105015911276699) (lf 130857723248842) (lf 136353133035596)) (node (node (lf 1279038238836817932) (lf 8191237178713918963774) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1468229558850871362) (lf 958549) (lf 139650460008506)) (node (lf 10773348927598900822020) (lf 131955221430416) (lf 3326223) (lf 1103472078591655956))) (node (node (node (lf 4630814725) (lf 5903624713299868942348) (lf 4630814725) (lf 4630814725)) (lf 11215908654132681342992) (lf 1859779) (lf 3375485)) (node (node (lf 12013756563) (lf 891813892027105312) (lf 12013756563) (lf 12013756563)) (lf 140200551866543) (lf 69826572574823) (lf 136354475212896)) (node (node (lf 6375596055) (lf 1071965570348154950) (lf 6375596055) (lf 6375596055)) (lf 7047159817) (lf 139654621749478) (lf 8486529206778466173004)) (node (lf 11879637157) (lf 12544308434414017740820) (lf 3162407) (lf 1103490771497566246))) (node (node (node (lf 9887652997286160605188) (lf 7010483400919983849484) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 8855301943827497320592) (lf 57731273252903) (lf 125354795368476)) (node (node (lf 954862087049461892) (lf 909828290939273254) (lf 954862087049461892) (lf 954862087049461892)) (lf 106115221553312) (lf 140203773452463) (lf 9150611967044938924060)) (node (lf 10625756967207516225552) (lf 13758980237) (lf 1720444884563640414) (lf 131956697071716)) (node (lf 32438747504683) (lf 136354476007636) (lf 3522869) (lf 1103490773510832196))) (node (node (node (lf 1433759) (lf 828755799856988180) (lf 1433759) (lf 1433759)) (lf 99517816152213) (lf 66527500755045) (lf 1474612)) (node (node (lf 120407194837147) (lf 972881985465417790) (lf 120407194837147) (lf 120407194837147)) (lf 5704884293) (lf 679987) (lf 9371981911925203976236)) (node (lf 2886000675) (lf 1958095) (lf 3449251) (lf 9372063014101892137072)) (node (lf 95119232770189) (lf 120410617757850) (lf 3457357) (lf 693629116385280008)))) (node (node (node (node (lf 1335443) (lf 8781505937789120135176) (lf 1335443) (lf 1335443)) (lf 16040468655) (lf 15101321433) (lf 3441009)) (node (node (lf 1450129) (lf 855766399552307222) (lf 1450129) (lf 1450129)) (lf 102816283967642) (lf 130857051963562) (lf 131955623329876)) (node (node (lf 87971467575444) (lf 891817186803892286) (lf 87971467575444) (lf 87971467575444)) (lf 15436669122) (lf 2007253) (lf 9372062984415078187066)) (node (lf 15369281699) (lf 1728595) (lf 3211543) (lf 1103489671180615706))) (node (node (node (lf 13221568645) (lf 6493920523659648335884) (lf 13221568645) (lf 13221568645)) (lf 106114751783085) (lf 13134604255219359170628) (lf 3473789)) (node (node (lf 29139004465171) (lf 891800694129475616) (lf 29139004465171) (lf 29139004465171)) (lf 1144019871287689374) (lf 16175194343) (lf 136354743648356)) (node (lf 12819112095) (lf 13893214411) (lf 1693419988264583272) (lf 125358553464916)) (node (lf 11879637129) (lf 119311307415701) (lf 3309863) (lf 1103489672254357546))) (node (node (node (lf 774704907479523460) (lf 792710507210866700) (lf 774704907479523460) (lf 774704907479523460)) (lf 12550840499) (lf 131407143526567) (lf 139648446742556)) (node (node (lf 10604437650) (lf 1071957877524906022) (lf 10604437650) (lf 10604437650)) (lf 5033746499) (lf 202317723713640) (lf 7084387488397454164012)) (node (lf 123708011454623) (lf 130305886822541) (lf 140204310388927) (lf 136354877866086)) (node (lf 12550774955) (lf 16644833497) (lf 3359035) (lf 134703462809670))) (node (node (node (lf 1187857) (lf 891813891221798932) (lf 1187857) (lf 1187857)) (lf 1098977826827436180) (lf 8121032807) (lf 136351522422836)) (node (node (lf 120409073901723) (lf 891820490707484740) (lf 120409073901723) (lf 120409073901723)) (lf 117111747289283) (lf 2007251) (lf 125356405981236)) (node (lf 15235063971) (lf 14966972615) (lf 3178761) (lf 134702523547656)) (node (lf 1062946280693907620) (lf 12913288357382577569822) (lf 3178841) (lf 828755799051681800)))) (node (node (node (node (lf 1089541) (lf 7969885227341442498568) (lf 1089541) (lf 1089541)) (lf 12819226791) (lf 6913040483) (lf 3252619)) (node (node (lf 5570207763) (lf 828753601236353050) (lf 5570207763) (lf 5570207763)) (lf 69823350956091) (lf 1941677) (lf 1835104)) (node (node (lf 1302559) (lf 999903577860980798) (lf 1302559) (lf 1302559)) (lf 7047012421) (lf 8121147495) (lf 9150611986836148224064)) (node (lf 12148056197) (lf 14295916691) (lf 3473693) (lf 1103478676735262756))) (node (node (node (lf 11074183301) (lf 7305577262904345001996) (lf 11074183301) (lf 11074183301)) (lf 11879686289) (lf 130307497435301) (lf 3383707)) (node (node (lf 99516339626131) (lf 972878685588357156) (lf 99516339626131) (lf 99516339626131)) (lf 35738356162593) (lf 140203907735783) (lf 136355548954736)) (node (lf 14966579355) (lf 14698537163) (lf 136905708437720) (lf 8412724220483030745172)) (node (lf 12416491657) (lf 1098997070629994644) (lf 3457325) (lf 855780694075883568))) (node (node (node (lf 918828892453707908) (lf 7969849200743446724620) (lf 918828892453707908) (lf 918828892453707908)) (lf 12550824083) (lf 131407143297191) (lf 1409068)) (node (node (lf 1269787) (lf 792726999885283370) (lf 1269787) (lf 1269787)) (lf 15235326147) (lf 16175194349) (lf 116559775957036)) (node (lf 123708011454609) (lf 6375989323) (lf 140204243271870) (lf 9150612001129799385178)) (node (lf 1417261) (lf 1558297154224275482) (lf 3440961) (lf 5460866824533992112136))) (node (node (node (lf 2214731785) (lf 7305766418486741418004) (lf 2214731785) (lf 2214731785)) (lf 1396180759832051734) (lf 8121098345) (lf 116561118134336)) (node (node (lf 981886983952629915) (lf 972886383511928902) (lf 981886983952629915) (lf 981886983952629915)) (lf 125907840311429) (lf 2023603) (lf 8486529193584326639668)) (node (lf 12013887651) (lf 16174932173) (lf 3244301) (lf 134699302060040)) (node (lf 3288719403) (lf 140202833862815) (lf 3318163) (lf 8781442887394336833544))))) (node (node (node (node (node (lf 286725) (lf 101164197412872) (lf 286725) (lf 286725)) (lf 7449468971) (lf 1144037465621479582) (lf 3424613)) (node (node (lf 11879456909) (lf 828753600967917590) (lf 11879456909) (lf 11879456909)) (lf 136352328261812) (lf 15906463915) (lf 116561923440716)) (node (node (lf 18143888236557) (lf 130854232637544) (lf 18143888236557) (lf 18143888236557)) (lf 8412670172895966150788) (lf 2007157) (lf 8486367067296275890234)) (node (lf 55528894341157) (lf 16175079569) (lf 3244303) (lf 134702523580428))) (node (node (node (lf 1409392645) (lf 1071931485487693832) (lf 1409392645) (lf 1409392645)) (lf 35737416605713) (lf 1892579) (lf 3539321)) (node (node (lf 10403111059) (lf 828753601639006240) (lf 10403111059) (lf 10403111059)) (lf 140200686117051) (lf 15906676909) (lf 2080894)) (node (node (lf 2080595991) (lf 909835983359918150) (lf 2080595991) (lf 2080595991)) (lf 7047159877) (lf 17114800375) (lf 9150539935839179931724)) (node (lf 15503515811) (lf 48933972254741) (lf 3195173) (lf 101166210785318))) (node (node (node (lf 9664798852) (lf 8781316788803793485836) (lf 9664798852) (lf 9664798852)) (lf 16174817457) (lf 1892455) (lf 94568469331996)) (node (node (lf 810733704834072708) (lf 855785095410728998) (lf 810733704834072708) (lf 810733704834072708)) (lf 106115624272048) (lf 16040911023) (lf 125354795368476)) (node (lf 53330676293661) (lf 182524098150412) (lf 2007277) (lf 131956428636256)) (node (lf 101166882275464) (lf 8120967257) (lf 3391797) (lf 16443179112))) (node (node (node (lf 1302673) (lf 7010483405318030360596) (lf 1302673) (lf 1302673)) (lf 1387172460461588500) (lf 1108012517094375590) (lf 139649520484396)) (node (node (lf 10404369013426501148690) (lf 7969849220534656024624) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8338874188302428700867) (lf 974931) (lf 8855464070661142249516)) (node (lf 1008911880453062800) (lf 1695947) (lf 3260675) (lf 9372026978707803340900)) (node (lf 1351106279510458404) (lf 122060489244874) (lf 3227975) (lf 666607518621007880)))) (node (node (node (node (lf 1204357) (lf 7969849198544423469064) (lf 1204357) (lf 1204357)) (lf 11879702699) (lf 1843297) (lf 3285391)) (node (node (lf 1187977) (lf 972878684648833046) (lf 1187977) (lf 1187977)) (lf 105015911211163) (lf 130857723248810) (lf 1736788)) (node (node (lf 88521223397525) (lf 882809987549134910) (lf 88521223397525) (lf 88521223397525)) (lf 127007486173379) (lf 958517) (lf 9150611983537613340730)) (node (lf 88255274414894044026257412) (lf 1080987069697327248) (lf 3195157) (lf 1103478675661520916))) (node (node (node (lf 9463472261) (lf 6051198665889813790732) (lf 9463472261) (lf 9463472261)) (lf 11216124826914795126800) (lf 1859747) (lf 3391869)) (node (node (lf 14161240211) (lf 8191210140623480274976) (lf 14161240211) (lf 14161240211)) (lf 140200551866527) (lf 69826438291535) (lf 139653010145376)) (node (node (lf 6375858207) (lf 972888577166475338) (lf 6375858207) (lf 6375858207)) (lf 1486230763086635074) (lf 2039929) (lf 8855464088253328293964)) (node (lf 12416508069) (lf 119311307530437) (lf 3211559) (lf 134701315325990))) (node (node (node (lf 9887797112474236461060) (lf 738667311682322444) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 434227) (lf 61029808136231) (lf 126454307012636)) (node (node (lf 7822230220957683957892) (lf 972878685722574886) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1597507) (lf 9372026984762097385646) (lf 8855473069064303984668)) (node (lf 10625756967207516209168) (lf 15906480325) (lf 1720444884563640382) (lf 136354743648356)) (node (lf 1342097980676988962) (lf 15034163412) (lf 3408183) (lf 1103500669115629636))) (node (node (node (lf 1695903) (lf 828759098391920660) (lf 1695903) (lf 1695903)) (lf 101716973625493) (lf 7047274597) (lf 125356405981236)) (node (node (lf 102814874558611) (lf 999903583229689918) (lf 102814874558611) (lf 102814874558611)) (lf 6778626117) (lf 13651122103079349665842) (lf 9150666019036560490540)) (node (lf 11208532131) (lf 13893198023) (lf 3482023) (lf 1103458883646619656)) (node (lf 130303739125925) (lf 1826911) (lf 3424597) (lf 720650714149552136)))) (node (node (node (node (lf 1597587) (lf 7305793433487435923464) (lf 1597587) (lf 1597587)) (lf 11745452199) (lf 15101321377) (lf 3457393)) (node (node (lf 1204243) (lf 891795196571336726) (lf 1204243) (lf 1204243)) (lf 855786745484361882) (lf 1974509) (lf 136353669906516)) (node (node (lf 87971467575436) (lf 7969903271426765963326) (lf 87971467575436) (lf 87971467575436)) (lf 15436726471) (lf 2007221) (lf 125357211287616)) (node (lf 12148121765) (lf 6107603027) (lf 3227927) (lf 134700510019610))) (node (node (node (lf 10000375941) (lf 828743704692031500) (lf 10000375941) (lf 10000375941)) (lf 12953460911) (lf 13134604255219359170596) (lf 3506557)) (node (node (lf 46732801187861) (lf 828753601907441700) (lf 46732801187861) (lf 46732801187861)) (lf 1144019871287591070) (lf 17114734831) (lf 139653278580836)) (node (lf 14966595743) (lf 13758980291) (lf 1693419988264583256) (lf 126458065109076)) (node (lf 12416508041) (lf 1098997070630109380) (lf 3326247) (lf 1103490771766001706))) (node (node (node (lf 918820095555379332) (lf 855785093665898508) (lf 918820095555379332) (lf 918820095555379332)) (lf 12148170915) (lf 127008828350631) (lf 98967589650476)) (node (node (lf 10604437650) (lf 855775195645329446) (lf 10604437650) (lf 10604437650)) (lf 13356277955) (lf 1657386792662138928) (lf 9371783753541599313964)) (node (lf 106113677893777) (lf 1062962225558880396) (lf 140204310257855) (lf 139653412798566)) (node (lf 12550791339) (lf 136354476007636) (lf 3391803) (lf 1103512763877933126))) (node (node (node (lf 1140957193) (lf 972878684514615316) (lf 1140957193) (lf 1140957193)) (lf 1098979476296204436) (lf 66528037642341) (lf 139650057355316)) (node (node (lf 120409073868947) (lf 972885284000301124) (lf 120409073868947) (lf 120409073868947)) (lf 125908377182403) (lf 2007219) (lf 126455917625396)) (node (lf 11476983971) (lf 16040714439) (lf 3227913) (lf 1103489669972656136)) (node (lf 1062946280693907596) (lf 123710025195727) (lf 3391835) (lf 765686710423339016)))) (node (node (node (node (lf 872488965) (lf 891787499989942280) (lf 872488965) (lf 872488965)) (lf 16040452263) (lf 6778806339) (lf 3375481)) (node (node (lf 10134659219) (lf 882806692369694746) (lf 10134659219) (lf 10134659219)) (lf 8523358271) (lf 16175177957) (lf 1867876)) (node (node (lf 2214846491) (lf 1071961172301643838) (lf 2214846491) (lf 2214846491)) (lf 4765294601) (lf 991351) (lf 9371981922920320254016)) (node (lf 15369412773) (lf 14698569923) (lf 3178785) (lf 1103489671851704356))) (node (node (node (lf 13221666949) (lf 7453151215494289850380) (lf 13221666949) (lf 13221666949)) (lf 16174686381) (lf 1099008066820260036) (lf 3408255)) (node (node (lf 117110136283283) (lf 7969849213937586257956) (lf 117110136283283) (lf 117110136283283)) (lf 175926223028272) (lf 140203907735759) (lf 139654083887216)) (node (lf 12819095703) (lf 14698504387) (lf 136905708437688) (lf 8486529211176512684116)) (node (lf 12416589961) (lf 1777753) (lf 3178801) (lf 1103490772168654896))) (node (node (node (lf 647185) (lf 855760901994168332) (lf 647185) (lf 647185)) (lf 837768498751226002) (lf 135805189808295) (lf 119858310889516)) (node (node (lf 50031738724379) (lf 882806693443436586) (lf 50031738724379) (lf 50031738724379)) (lf 13624729795) (lf 16175194289) (lf 125355869110316)) (node (lf 864779649745649808) (lf 7449731147) (lf 140204243140798) (lf 9150666044325327929434)) (node (lf 26941055131685) (lf 122610245066955) (lf 3473729) (lf 828739306377019400))) (node (node (node (lf 3288473609) (lf 855765300040679444) (lf 3288473609) (lf 3288473609)) (lf 12953526453) (lf 13282196226605860044900) (lf 1572928)) (node (node (lf 981886983818403986) (lf 108864000032838) (lf 981886983818403986) (lf 981886983818403986)) (lf 1026937276964839618) (lf 1859795) (lf 8855464075059188760628)) (node (lf 15235113123) (lf 16175079631) (lf 3260685) (lf 1103463281961631756)) (node (lf 3288719399) (lf 140202699612367) (lf 3342687) (lf 855785093397463048))))) (node (node (node (node (node (lf 548869) (lf 1071957875511640072) (lf 548869) (lf 548869)) (lf 4228243495) (lf 9371954918371161129118) (lf 3457381)) (node (node (lf 1187981) (lf 855785094336987158) (lf 1187981) (lf 1187981)) (lf 1531963) (lf 16040878283) (lf 1671244)) (node (node (lf 15944730714125) (lf 7305793463174249873470) (lf 15944730714125) (lf 15944730714125)) (lf 1026937276964839556) (lf 991349) (lf 9150449853951027707962)) (node (lf 10773132750418740527108) (lf 131956429406412) (lf 3260687) (lf 1103490769752735756))) (node (node (node (lf 2483134469) (lf 5534689831825006821388) (lf 2483134469) (lf 2483134469)) (lf 62126769446957) (lf 15504007363) (lf 3187075)) (node (node (lf 12013723795) (lf 855785095008075808) (lf 12013723795) (lf 12013723795)) (lf 140200686117039) (lf 15906480301) (lf 126458467762266)) (node (node (lf 6375596059) (lf 972886378143219782) (lf 6375596059) (lf 6375596059)) (lf 5973254153) (lf 16712130791) (lf 9371900864724097204300)) (node (lf 15503581351) (lf 12544308436063486623812) (lf 3227941) (lf 134702523793446))) (node (node (node (lf 1155085) (lf 7010456379322219577356) (lf 1155085) (lf 1155085)) (lf 16174686353) (lf 61029942616135) (lf 105563585773596)) (node (node (lf 954848892909928580) (lf 882806693175001126) (lf 954848892909928580) (lf 954848892909928580)) (lf 106115624272032) (lf 17114718415) (lf 8486529180390187106332)) (node (lf 10625612834976808796176) (lf 13758980293) (lf 1999084) (lf 136354475212896)) (node (lf 101166882259080) (lf 1549304248956297300) (lf 3424565) (lf 999903578733396030))) (node (node (node (lf 1433745) (lf 828752501322055700) (lf 1433745) (lf 1433745)) (lf 101716973740197) (lf 1108016365720617126) (lf 105565196386356)) (node (node (lf 87421711769747) (lf 855780693203468336) (lf 87421711769747) (lf 87421711769747)) (lf 1613893) (lf 811091) (lf 9150611975841031946284)) (node (lf 2617548835) (lf 1695943) (lf 3318163) (lf 9372063007504822370404)) (node (lf 97318390292645) (lf 122060489244826) (lf 3342663) (lf 7010438362724686807048)))) (node (node (node (node (lf 1335429) (lf 8191210127429340741640) (lf 1335429) (lf 1335429)) (lf 11879702695) (lf 53332690018337) (lf 3342703)) (node (node (lf 11879587985) (lf 101165136936982) (lf 11879587985) (lf 11879587985)) (lf 104466155454634) (lf 130857723052202) (lf 125358553464916)) (node (node (lf 86322065875085) (lf 7969885257028256448574) (lf 86322065875085) (lf 86322065875085)) (lf 13826056386) (lf 2040053) (lf 9371981919621785370682)) (node (lf 11611185315) (lf 131956429406352) (lf 3227925) (lf 1103489670777962516))) (node (node (node (lf 10000343173) (lf 6124985642184786214924) (lf 10000343173) (lf 10000343173)) (lf 11216124835161333678096) (lf 1876069) (lf 3416479)) (node (node (lf 7748434236364146507923) (lf 855771897110446112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 864796144299262110) (lf 69826438291503) (lf 126459138850916)) (node (node (lf 10805829787) (lf 999917871512141912) (lf 10805829787) (lf 10805829787)) (lf 1486237360290627659) (lf 66528440295513) (lf 9150611993433217990732)) (node (lf 11208532105) (lf 119311307530389) (lf 3227943) (lf 1103512761730449446))) (node (node (node (lf 9887797121270329483268) (lf 828753600296828940) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3557187603) (lf 108203214782563847118798886) (lf 131951865233436)) (node (node (lf 954862087519248516) (lf 999900283486847014) (lf 954862087519248516) (lf 954862087519248516)) (lf 4765294659) (lf 1974385) (lf 9371981903129110954012)) (node (lf 106113677910173) (lf 13758931085) (lf 1720444884563509310) (lf 139653278580836)) (node (lf 1342104577880973346) (lf 136354476007636) (lf 3424567) (lf 134703328591940))) (node (node (node (lf 1695919) (lf 855785094202769428) (lf 1695919) (lf 1695919)) (lf 1098979476296319140) (lf 66528037642343) (lf 126455917625396)) (node (node (lf 120407060603027) (lf 104465953521726) (lf 120407060603027) (lf 120407060603027)) (lf 6778691653) (lf 2023669) (lf 9372026947921477763116)) (node (lf 11476967587) (lf 14966972619) (lf 3547567) (lf 1103472077786349576)) (node (lf 97318390243469) (lf 69825498701915) (lf 3490133) (lf 828752500516749320)))) (node (node (node (node (lf 1597603) (lf 7969876220142187741192) (lf 1597603) (lf 1597603)) (lf 12819226795) (lf 15101272225) (lf 3482023)) (node (node (lf 1543675923) (lf 972859989864153110) (lf 1543675923) (lf 1543675923)) (lf 1564735) (lf 1941733) (lf 139652204838996)) (node (node (lf 86321998758028) (lf 8191327250706466537534) (lf 86321998758028) (lf 86321998758028)) (lf 126457663250626) (lf 2023543) (lf 139650862661696)) (node (lf 11611185285) (lf 14698586323) (lf 3277079) (lf 1103489671583268896))) (node (node (node (lf 11074117765) (lf 7010429357724455305228) (lf 11074117765) (lf 11074117765)) (lf 132504104607919) (lf 13134604253569890156580) (lf 3539325)) (node (node (lf 10182836931262867980292) (lf 765702103586127908) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1144019321196232862) (lf 16175194319) (lf 131956831289446)) (node (lf 10671579287) (lf 14698520779) (lf 1693419988130267224) (lf 131955623329876)) (node (lf 12416589989) (lf 1098997070630109332) (lf 3162411) (lf 1103500667370799146))) (node (node (node (lf 918828891648401540) (lf 882806691430170636) (lf 918828891648401540) (lf 918828891648401540)) (lf 12148170899) (lf 135805726941383) (lf 102266124582956)) (node (node (lf 1237138) (lf 891803992664358950) (lf 1237138) (lf 1237138)) (lf 13624713411) (lf 202317723713584) (lf 9371810775139363586092)) (node (lf 123705863938193) (lf 1695823) (lf 140203773386943) (lf 136355548954736)) (node (lf 12550758563) (lf 1794139) (lf 3350935) (lf 134704670769240))) (node (node (node (lf 2214731789) (lf 101165002719252) (lf 2214731789) (lf 2214731789)) (lf 4228177943) (lf 7584161893) (lf 105565599039546)) (node (node (lf 837756402579759250) (lf 107764488405060) (lf 837756402579759250) (lf 837756402579759250)) (lf 125908377247941) (lf 2023651) (lf 131953475846196)) (node (lf 12013854883) (lf 16040845519) (lf 3260681) (lf 1103490769484300296)) (node (lf 1062946280693858444) (lf 140202833862875) (lf 3211615) (lf 7010555456314998652936)))) (node (node (node (node (lf 1409359877) (lf 909801898499457032) (lf 1409359877) (lf 1409359877)) (lf 16040583343) (lf 15504023779) (lf 3408249)) (node (node (lf 10403094675) (lf 7969849208440028119066) (lf 10403094675) (lf 10403094675)) (lf 8523341883) (lf 16175177933) (lf 1884262)) (node (node (lf 2214846487) (lf 7969885260326791331908) (lf 2214846487) (lf 2214846487)) (lf 7047159879) (lf 8523800679) (lf 9372062987713613070400)) (node (lf 8412526040113556504708) (lf 14698569875) (lf 3211553) (lf 1103490771363348516))) (node (node (node (lf 13221798021) (lf 7969660049559096819724) (lf 13221798021) (lf 13221798021)) (lf 106114751766673) (lf 1099008066820260004) (lf 3441023)) (node (node (lf 99516339626117) (lf 855774096133701668) (lf 99516339626117) (lf 99516339626117)) (lf 175926223028256) (lf 140203907735727) (lf 8486276978811053899804)) (node (lf 14966579351) (lf 981897982156300482) (lf 1121531563521802424) (lf 9150611997831264501844)) (node (lf 101166882275492) (lf 6510288981) (lf 3211569) (lf 134703329247300))) (node (node (node (lf 647199) (lf 882782499758440460) (lf 647199) (lf 647199)) (lf 1482805) (lf 1108016365720846534) (lf 123156845821996)) (node (node (lf 50031738740763) (lf 972878685991010346) (lf 50031738740763) (lf 50031738740763)) (lf 14161600707) (lf 16175177905) (lf 126455380754476)) (node (lf 1008894837821505680) (lf 6375989319) (lf 140203706269886) (lf 8855473108646722584676)) (node (lf 26941055131661) (lf 122610245066907) (lf 3522881) (lf 630578721601978376))) (node (node (node (lf 3288604689) (lf 882786897804951572) (lf 3288604689) (lf 3288604689)) (lf 136902151184565) (lf 16040960227) (lf 131954281152576)) (node (node (lf 981886983952621714) (lf 1071965575314260038) (lf 981886983952621714) (lf 981886983952621714)) (lf 954875284410613892) (lf 1859763) (lf 8855473082258443518004)) (node (lf 8338730055520019054755) (lf 16175079629) (lf 3293453) (lf 1103472078054785036)) (node (lf 4228259887) (lf 140202699612319) (lf 3408225) (lf 882806691161735176))))) (node (node (node (node (node (lf 548899) (lf 7231979435594699227144) (lf 548899) (lf 548899)) (lf 7449468967) (lf 1144037465621381278) (lf 3424615)) (node (node (lf 10805715081) (lf 882806692101259286) (lf 10805715081) (lf 10805715081)) (lf 1414164371814629402) (lf 16040681643) (lf 125358016593996)) (node (node (lf 18143888187405) (lf 7969876249829001691198) (lf 18143888187405) (lf 18143888187405)) (lf 1630279) (lf 958565) (lf 125356808634426)) (node (lf 10773348923200854310916) (lf 123159128408208) (lf 3293455) (lf 134699570495500))) (node (node (node (lf 4630683653) (lf 5682263784414951669772) (lf 4630683653) (lf 4630683653)) (lf 62126769446929) (lf 15504007331) (lf 3219847)) (node (node (lf 14161207443) (lf 882806692772347936) (lf 14161207443) (lf 14161207443)) (lf 140200686117023) (lf 1957999) (lf 126458870415456)) (node (node (lf 4228112407) (lf 999907975907491910) (lf 4228112407) (lf 4228112407)) (lf 7046995977) (lf 17114783975) (lf 9371954907919625748556)) (node (lf 126455515504802) (lf 12544308436063486623764) (lf 3309861) (lf 1103489671985922086))) (node (node (node (lf 42334217805837) (lf 828750301761896460) (lf 42334217805837) (lf 42334217805837)) (lf 132504104607889) (lf 61029942616103) (lf 1277980)) (node (node (lf 954862087519248530) (lf 891813892429758502) (lf 954862087519248530) (lf 954862087519248530)) (lf 106115624206496) (lf 17114718383) (lf 8855464061865049227292)) (node (lf 10625756950164884652048) (lf 15906480331) (lf 2089087) (lf 126459138850916)) (node (lf 25841543503907) (lf 136904298930389) (lf 3506485) (lf 104461457227838))) (node (node (node (lf 1695889) (lf 828753600833699860) (lf 1695889) (lf 1695889)) (lf 101716973740181) (lf 62129454243941) (lf 116560312827956)) (node (node (lf 102815008792731) (lf 891817192172601406) (lf 102815008792731) (lf 102815008792731)) (lf 55530505150531) (lf 811059) (lf 8855473077860397006892)) (node (lf 2885984291) (lf 1827023) (lf 3416479) (lf 9150666050922397696102)) (node (lf 97318390292621) (lf 122060489179290) (lf 3195211) (lf 675614717875765256)))) (node (node (node (node (lf 1597573) (lf 855758702970912776) (lf 1597573) (lf 1597573)) (lf 12819243183) (lf 193520556818464) (lf 3408241)) (node (node (lf 1319057) (lf 7305766419586253045782) (lf 1319057) (lf 1319057)) (lf 104466155454618) (lf 129757540335786) (lf 126458065109076)) (node (node (lf 720662262378037388) (lf 8191246185913173721150) (lf 720662262378037388) (lf 720662262378037388)) (lf 126457663250626) (lf 2007269) (lf 9150666026733141884986)) (node (lf 12148056227) (lf 131956429389968) (lf 3162391) (lf 134700107366420))) (node (node (node (lf 11074084997) (lf 6272559594774731063308) (lf 11074084997) (lf 11074084997)) (lf 11879702701) (lf 57731139018789) (lf 3441021)) (node (node (lf 1220629) (lf 882793494874718240) (lf 1220629) (lf 1220629)) (lf 1144019871287689390) (lf 13503521126143398363182) (lf 131956697071716)) (node (node (lf 10805829783) (lf 1071975465952804952) (lf 10805829783) (lf 10805829783)) (lf 1486237360290619458) (lf 13872496543863466164312) (lf 123159530176596)) (node (lf 12416589991) (lf 117112149942421) (lf 3260711) (lf 1103478677137915946))) (node (node (node (lf 112711552966797) (lf 765688909446594572) (lf 112711552966797) (lf 112711552966797)) (lf 483379) (lf 131407143526599) (lf 136349911810076)) (node (node (lf 152834129715218) (lf 101166210678822) (lf 152834129715218) (lf 152834129715218)) (lf 5033730115) (lf 62129856913457) (lf 9150666010240467468316)) (node (lf 123705863954589) (lf 15906480269) (lf 140204310388959) (lf 131956831289446)) (node (lf 11745468587) (lf 16644776148) (lf 3522871) (lf 1103500669249847366))) (node (node (node (lf 113261375897744) (lf 882806691967041556) (lf 113261375897744) (lf 113261375897744)) (lf 1098979476296319124) (lf 7584161895) (lf 131953475846196)) (node (node (lf 120409073885339) (lf 1071961177267748926) (lf 120409073885339) (lf 120409073885339)) (lf 55531042086981) (lf 2007267) (lf 116560312827956)) (node (lf 12013838499) (lf 16040714443) (lf 3383707) (lf 1103475376321282056)) (node (lf 130304007577741) (lf 12913153249393756454942) (lf 3539285) (lf 828753600028393480)))) (node (node (node (node (lf 106663500726404) (lf 882780300735184904) (lf 106663500726404) (lf 106663500726404)) (lf 16040452267) (lf 123709958062240) (lf 3359091)) (node (node (lf 1812111379) (lf 7010483408616565243930) (lf 1812111379) (lf 1812111379)) (lf 4362592315) (lf 1941709) (lf 1785946)) (node (node (lf 87971467526284) (lf 972881980096708670) (lf 87971467526284) (lf 87971467526284)) (lf 5973270597) (lf 8523817079) (lf 8855464081656258527296)) (node (lf 15369347237) (lf 14295916739) (lf 3195163) (lf 1103475378200330276))) (node (node (node (lf 13221601413) (lf 7231790286609372577804) (lf 13221601413) (lf 13221601413)) (lf 12953460909) (lf 13134604255219358924836) (lf 3359103)) (node (node (lf 10182981046450943836164) (lf 792723701350400036) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1581121) (lf 16175194287) (lf 139653412798566)) (node (lf 12819095707) (lf 13893198019) (lf 136905775325369) (lf 136353669906516)) (node (lf 11879620745) (lf 1098995421161226388) (lf 3195179) (lf 134701583761450))) (node (node (node (lf 918828892453732493) (lf 972878683977744396) (lf 918828892453732493) (lf 918828892453732493)) (lf 12550824099) (lf 135805726941351) (lf 116559775957036)) (node (node (lf 1294487) (lf 972868785957175334) (lf 1294487) (lf 1294487)) (lf 14161584323) (lf 202317723664432) (lf 7822338316140471222316)) (node (lf 123708011454621) (lf 5302214727) (lf 140204243271902) (lf 139654083887216)) (node (lf 837765199746654370) (lf 52232909840411) (lf 3408193) (lf 130849736343656))) (node (node (node (lf 3288473613) (lf 1071957876316946452) (lf 3288473613) (lf 3288473613)) (lf 1396180759832051750) (lf 8121032805) (lf 1523770)) (node (node (lf 981871590655615122) (lf 1071964475802632260) (lf 981871590655615122) (lf 981871590655615122)) (lf 117111747289221) (lf 2023635) (lf 136351522422836)) (node (lf 15235080355) (lf 15101190349) (lf 3195149) (lf 1103500665089097736)) (node (lf 1433647) (lf 123710025195679) (lf 3277151) (lf 792708308187611144)))) (node (node (node (node (lf 2483101701) (lf 972852293282758664) (lf 2483101701) (lf 2483101701)) (lf 1450033) (lf 1876195) (lf 3424633)) (node (node (lf 12013707411) (lf 891797395594592282) (lf 12013707411) (lf 12013707411)) (lf 106115691405487) (lf 16175177901) (lf 1966192)) (node (node (lf 4228128799) (lf 891820485338775620) (lf 4228128799) (lf 4228128799)) (lf 5973270537) (lf 1040503) (lf 8486457149184428113996)) (node (lf 1368103) (lf 981901281160872082) (lf 3244321) (lf 1103500666968145956))) (node (node (node (lf 1122313) (lf 8191020978444014092300) (lf 1122313) (lf 1122313)) (lf 132504104607917) (lf 1099004218327990436) (lf 3473791)) (node (node (lf 117110136348821) (lf 828755801064947750) (lf 117110136348821) (lf 117110136348821)) (lf 175926222913568) (lf 17114718439) (lf 8486313007608072929308)) (node (lf 14966841503) (lf 1679437) (lf 136905573990584) (lf 8855473099850629562452)) (node (lf 96768164659336) (lf 66526963769429) (lf 3244337) (lf 134703463465030))) (node (node (node (lf 647215) (lf 891789699013197836) (lf 647215) (lf 647215)) (lf 1387172460461703204) (lf 1108016365720846502) (lf 125355869110316)) (node (node (lf 10404224882845128286226) (lf 855777394668585002) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 15235342531) (lf 132507124990128) (lf 136350985551916)) (node (lf 1008911880453079196) (lf 7449731143) (lf 3195139) (lf 9150621013826612281444)) (node (lf 24741897609229) (lf 122610245001371) (lf 3547567) (lf 828743704423596040))) (node (node (node (lf 9731940489) (lf 891794097059708948) (lf 9731940489) (lf 9731940489)) (lf 16711622837) (lf 16040960203) (lf 136352327729216)) (node (node (lf 1286173) (lf 999917876880851032) (lf 1286173) (lf 1286173)) (lf 1026932878448541828) (lf 1728691) (lf 9371981916323250487348)) (node (lf 1351717) (lf 15101173905) (lf 3162383) (lf 1103475376589717516)) (node (lf 7449485359) (lf 1144037465621479630) (lf 3514795) (lf 891813890416492552))))))
set_option maxRecDepth 524288 in
private def p16001 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10ac4e64a1587aa1002509c367080d113e22784550a0128462888544941f083c12442df85be0b742804a0d82620ab2505c41302c1282624b848e940f13142ab459b8b1e166a502c2c10559123624984b30919280e01680429403136c12449ff827e0ab24fec2a100dd27ee107813f1365255e09f895693f30314066809f04d927de25a806e93a304ec4e849f580260c324f9c5770b3918b600d81030c5927ae1ba89ea92af08744ab49f186e20c4a4f7c42308c516f62de814693db0b4c1b8830c93d715544ed49e986ca278a4f3c0cf0b2a00224f2c3e90811093e12782870b6f16dc31449e385a60c324f0c01505fd277e28685448b5307ec22384cf0b5206824eec57f0b35276e10e84ca93b302e40c780169307260c15649d782e2097a4cdc285055905be0b7819c931b00bc0214983843a155a4b6c06d0559250620c894092b30dcc037422b893207c20e5c1f90456072a4a2c4970a8918d62aa821d056518ce4b6843a8ae715cc0204627810a0d3402a462585a60c02028c08500a116d60ee81f9128a000c2da41f3893207ca310c1db02ce16d230cc2d905ae140230ac077004a07844a2460d811e0e1a2dac1f90b69182e0fe899a8c130d644c146078a1a2562301c201131910d6283843484c3142c13042638a16098a1d4c50907510e9e28483a68a63141429845358a0a14d21d2c509074910de28384368863141c21844338a0e10ca2ffc6210c0d173631085cc8bbf188430145a58c3216922c6c6190b1915fe312857e8bbb177c2ee45c98bbe17222f6c5ff0bd917a630a85e88c0b185430245d58baa18322fdc5d50c1117e62ea85fa8b4f17e42d345f78c1617da2d0c60b0b41157e313855e8b47189c2d145418c6a1502318c6330a81158e31885408013158c004455f8abe0022316c0790c59037e08d80de92a7023c4a9443d8a1e10f2138c51304e10ed628883b48877143c21d44418a1e110221fc50f087d0ee628883b8876714441d943b78a220eda137c51304dd09ce289827284db144c136453d8a1a14f24eac5250a712586289896092b70b6c4ad49d38062058a4e8c21d128516d62da81ca939f12842a2462d8c5a010206fc0970202037a4e6c429002d026e04d80d4939704bc06b49c9805601fc02149c7826610224e2c08f0719270e0998406938312cc2ae49bf811e0e224dec4f70ab526ee03b81e1004a01224dcc1391365034609780d0929f04bc03745858062253a030c58500c126de04889b586ca01ba4d9c09113630d9c03749af846601ba4d6c20f056926ae04281169353165c2f049a7812201ba4d2c0911341268e2f085e78c4e179a4d0c20b00dd1b56106806e8b131624030457f8afe0182368c6d1053a1b5231bc6370341267e2b985be933b007c020499b857208b24ccc06d0719174604d85d08bcb17542f245818b020182316c5bd0289187e282861e8ba718b42e9498f810607b44c749978a6218ae2a0861d0c5a18aa30fc5170a6117ce31685f28b77188430f45878b0e01822dac5b50b7608a24cac157058d097e285825e932704dc15a4981849e0a74143494386d201ba35fc981059118e603f86be8ba304ec06845ad8c3216b22dec59f0ae718642b945b78c721742115c5b70b7a08aa30bc02d02c515de313857689d713ac2a089430c2d15362b7854c93232574219498f806a01424c6c169130e072c2d5898b8c4e16da362c15705911afe01580508d7b1af435f81830d892626015802d0229160e2c180608bc718642f1498782d206824c2c13b01ad260e1688308930304c415a4945809208a42bb85bd8c4e16f249dc36300dd164e30c85928b1f18942c746138082018430985708b2f189c2cb459b8b36051a2b0c0610b0615842c980ce8b63026c068458b8c4e162a2b2c5650b6118de2d880610aca161a309c6250afd176631f84d30ad715ac30945cf8a2e152c30d852e8563145c49d42af856201a4157456d897215620bbc56d0b9d05d60ba81770a0114ee28682810a75159e2b3862b1289170e31685c2881f150420785d90c5515be31b856f0c5318a42a0462f8a1a14ea2f5c51f0a9915a62f585690bfb18bc2a045d98c5a17f22e2c5c5057a15a42ec497f8c6e18e42e0497d84c205c62a081710b8925ee0a18979857a25de2eb89758ace18ac2a045338a0a14ca4b9c5230ab114e6286853892e318842e2496f848e08d4037496d89de15124b5c21503ad0e3e27a84ef078e14e21c2c38500ce0e3a4b4c51f053609da4b3c00b00260bf24b2c2a3051d253616d894c8b5308ac2d485bb8c4a16ea4b1c06700d605722cac60b0b292586128826c92bf141c21b895d8a82180c0b8c6210c5d05be0b781710a01256e1b5830c92b314e4292831492af0dd4037495581420e7a0b1c0870085057e0b1806302bd14fe286853e92a7104c1b3838c929b0dac19e440385aa2532187c36505a60c3a1ffc40300d60ffa4a8c365061d253e0458042929b0d144a5c363067925261b2830c928f150415d862b0c5a175a4a2c5050a81250e31c862882e705cc0eb49418a0a14c421986018c3a16e6316860083c7078c2a085b90c2a18c249fc4a50a8924f622c8930927714c42a5861b8c3624e631c86368e8702ac07b47358e860efc39a49378a0a146c2994935872e0e6400b4933844a135a498c1730426069a297c5050a5d) (q (ReplayFast.packedGroup 6 0x4424bbc41d087d0afe4bb82be92fb2b8451c4753821603da21dc4a108751806285897c8307060c4eb45198a321d4a297c6010a5d2c7e1ca83b3146e2c7616a803b05fd2c6e210819108792c664ad8460962f0e5401e8b1580720eda589c29b128d0e96064811685df0bbc1d24b11807a0c02587c39307492c3627684ef08b92b5e27c84fd08b9275e125850b13ad28e61518ad6855703c415589bd07c90be6220843d05f228e2585c243058505c60bf8170874b14241d24b098a46155a583c03500b12c160c1825f8496097a581c62f035e137a580c4f707c92bfe14d89788b8b0a6c2e24afd838a28740fa40f3873a03cc1f24ad795ae156a57dc06b05652be604e80c29433286420b4af7802203f257ac51f0536152a579c013001e0322298c0e70225138627085308b8b17141304ae185462b82578c1a703812bbe1e5853e95db02cc3284aeb92aa1402574c0b30c892b9e034816095cb08dc0fa44e38166138a232c465126d29ee2548a7a8c3f04b4037426392ea187430f417182e2098a0cbc197088129d61768a7495c7143c2a24ae1890e1572556c5230ab527ce03a89f293b306644ec4a8f88d22a3a024c07d009116d603b85b483a312640e84aa7812e2a9a026c02500992476556891c81c704940714a2180462882305c07d0c150ac628282b0880b04e4202404b8046012a56fc467086529a610d8a6895bb0a6c2f54635827e18d2521c27b1485290624a8a4087bb04e41ee4173842605ca56dc03503392b6607783e695af13e41464ad58a4a14ea569c4f70a712b4627e8462959f107c24a843c94db29b42454acd84a20a3a565c47508de11e43af4ac9886e177c2694a1d80fe2872563c39507c92b1609c80cc884f109c00b4ac385220ad2202c36d07be10122ffc49708520ccc24444e782d6069a0e8c1d103e11136254854b0c7a17342ff827709ce1132547c51908322a3a275c24b09d52a3e54785309537112c54d4049820e0122560c5ab03412afe24a82fe957b047403e85608aff047403c801d0afd2aee08e80cf812a033a55cc129019d2ade1a28403146e0bf2024c1e100912ad619387c895670e841e54ab1823a01e42bf45738ae6167a025c10700952aa60b4855e809701d40254aa78046041405b491f89ee0ed22decaa90ffd15fe2de8040809b078402645718ae21ffc19288f08ae30c7c18b87fc800301ec0fd857f0ac215c4000804090270c74191881291030c8418f8880923b2a9c48e8329123d2a9e1928aa6955f2ab43e783250f912ab618d8321063e24824c3c1690c6d206e1008986902f206c18b88169033127c2a248159032205418c881e955712fc2ac49cf8a1e273a554c80306321ff2553c3271249119630e85c304c1118623284f508c12a9618f88fa953f145c2a4462b82ca2a7a29ac62b0a692a8e11f82c8868f0d1c2a24641857617743204aa181de044254fc1fb0c6d2a760b28a9b840e068254cc37306292a5e035806702c12a56260842308b9038e1eb80e29527029c0694a91821a0332335c66b0c9202cc3464a8f8c3a16e42184a8d8a4614e225cc4b91517149c2ab4a898262299a543c113022200cc02a45e9866a0d4a1a1c0470ac617a41a14a8584aa02ec13846118fde231418d88c68bbf177c308456d8a4e15b2541c5230c5d18b608d862c950314943174a7f88e6265a4d1c505145114ce29989a30c390986125826089c714141df86310bfa17b4271489787260e9a2f7c5c90bdd218e2b1856b09a121862b18605086121262b1856b09a921164228a7f10c604144244845908a225a311c5c90c4515a62898544874b15a41d246238c4614c2422c861020e211253fc101020620d24d1c50b12e905e60bc817b0a010cbe1ab82d10612268c197458386b60b442258308840b0814095858294fb020c0f3805494f714742a54a79826201ba53bc3730625079610581e502da075a53ac473086e18042984a73926206fa538c5050c5624da537c225128d29b62488497067929ae01c80c894d311640d34a67842a01ba532c0a901f9294601e8016814704d405180d286d70dac5284a63826e0a2c10a82ac8b330a2c4b54109808e0d0c2cc810883df07bc530c08300a9297e4fd82c8886710642194a5d850214fa52dc19304d9033604e80f4818f033400580c694b308541594a57872a0eca52ac4930a89294e042838a94a30b6c18a4a4f8a12158a526c5090ad20e9a182c50b0ac50bee17d800f0609135e2b1856b09ad292e0428054946f0e541da45678ace187451b4a49872a0eda523c0ef0229291612184de9487066c139427984960a6c13c4a41883e122251fc157058928f619a83e2947703bc1f24a398842005a51bc5170a6516ee12182c889c716ec1d384e30a6528d61ca83e2897b13dc1f144bb897a12ec4c94a3382aa053c0374a31817e09c2517c19b04d928b62778488945707442454a298c5614ca513c2370585154e2a9828e944b0d9c4c9c38300dd204610a828b132516662f485988bc7178c2c147f9806e014a3fac8110fea08243fc4a238266023c4d84a21820e012250fc423091120460ff81fd10212876015805281a3028c0684a1b894a0d4a1eec3dd0e8527ce02489f3028d286604e812d021603d207cc0f501f202ac1f141cb83b6059c0e54a1780da0e224f7c4ed0a8927364f784ca8857) (ReplayFast.packedGroup 6 0xb341af8308848b091404581c48e1b127c11d86228e071c0c14b870c8da70a6c38146d18da20a6c14b86d28e0b139c0e246738e0a1c4232bc6730d29194e32b86430166194a3d4c7a9088e11243e947a98f5a11143d44bd3806e2f4a5f5c0f115992e9e29284b1174d2fa6148813705192bb62868a548ce72bb433948af863622ba5f3c0a901e91c560458a028e131c2414b871497cb00c40214be3801a00541804be1834e06fa5efc225057d2f462888a54976b09fc5404ad189f22b425aec1db106126a6415842f106d040e08181468c1318244d480e2953f149c2118a9e85f3128417c46fb802a004c12d46f987d22ed41f14623832607c230ec0871319140e2868511079d13865ae86f908da1bea1d1c51b0c46097a182cbdf17a20e8c5f08be30a1e140c34d830512ea181430e84e108612f8e28686a097c3144c3344bdf8a221a2a5eec157082d2f6e19287cc97b315dc02547f9810a0d343fc4bd7824e033a5eac54309bd1ce628685110e5d0f061e083c30e712f4e28785110c491ab6356846d0d5d0efe1df86a697a3143435083c10a1e144423b8730979f19a432380b30d152cfe59f86a291db1264211848a911b233c446827511d92f2e25f842317952f3610f81bc9797149c22f495d8a0e25725b1c2a305852b161f48ac507c52a7e25f845c93c300344f0499f82722d8a12cc29104ce0964064499d933e2672430cb0913f625ca333c3ed153d01fe015807e894700d4525441b80760eca173c5090a16199a026c423094500160f08007000a16ac2bb85a3009a061c20d82e710c12f262508440978f027405083e48e3712c450f47038e360a743814bc586ca0c4a5e1cb8b0ab52f060478416977f0f1c29c45a7899e1baa2bec5a70af915ce00880c282f305e40eb428b826e0a2c07c414b8ae6052a5dec01b156125ae0bc896a933f267c1144bbb85fe004c0614bb981220e225dbc06300d60e225d8c00b17612afe009800b092e2afa5dac13901e904f609e80d69767165c2ce4aa984022aa2310c831105618844174bb180260bfa560c49913bd1aae01680c88d03035c06a80630016010a31bc0070c6d194634086ab0286194220fc495083d2aa65548ac0975f0cd41f44bad87ea0f921f9c3f306c60f8a5d5c03d03392ea613f819b14b209b236cc36d067917d636c86de87df0fbc07085970be9177e24b89de89a313442ef8430974f108c22f4ba5926a0eca5d1c33b07c5294e1a48a5291f7112c22388fa974304b4047893a973f04a40674b9d812e046c070417b83ae05ec2444b9b811610445b2441f883e122a5ccc4b309bd2e5e259848a9477232c13a88e89437108c50d455389f213dc077855314752dde0598260945702cc30047ff8fde112c3ff4a21893e08fc26f4a1b893228aa024c0230091128e2498b76809f013c50d41978946065a026c077009917a624b85e88b5f01d451044eb8a1613aa001c5af0aea010400181a0846308f4118806e972b148c2ab821d15592e4e28883cf0f812e4601d82fc971f023c4a14b8d82b22e2e15382a500dd17ae1f685ea902b247440a407f80fe01525c4c1570b752e1e20a8116970b115c2804b8382ae045a5c0c3eb082d2dfe04581c296fb0e541cc80fc95cf01945734b7b825a03f25bcc11702260274535471d80760322388c7110e39043e098810e965b005c0758b2c96ef12c42454b1982e62c6257bcaf703ad2dd607e811296c704fc14742bf8a0a0afa076c0ed16c52dce10581d69673018c59c4b719172215c0f088e096df09441374b6d85aa005a5a7c06d03ad0b86170833c81cb018c5a740ad81ca044409780ac84f3147c13c4711852e1c425b5c0e907c91c1614d870496d3123c25b81d696cf02e400b4a2984a6095400b45178a0a145c5144627806e189a354c6d90d512d961b383868e0b0a743824b3f967e1a621dec3bd0d1529ee2948500813f027c050850085330a6453d4b63873a0f924fec29f13f92d8624c854496bf0f0434546d987821b625aec46908e61bf25adc14f0216088a159c06500c60aca5acc37b13252d5e0e1898d03791d9e235876696ab045c01a8a4b022d2d4e1f58adc96a32d1c1364ac985da2b225a7c067081115be14d856f14f512ee25d8556969b0dfc1bb806e969713ec213c39716411096212842696930bc41db43d989d20f625a3c18f0332005a376c1830dd929fe159821d043211822f7c51b0a0e29fa1d4c5ef075117de03085f707dd29be2838a6e968b0fac2a64b43852a29ba564c47515912d064e481be967f0fb434b493380c601ac1c645db844a24cc2ed82ba873f00541cf443388d610ca59ec27f15052cee01980c88bb715ac2ed4b3980d60e1a053c0a701a92cde2938558966b066c21f42638a0a098a424c22510912cce006801101912cc60bf89d694b313e43174223852229641474221844608840304a3984160a323a2c0d91471020608881150102015239bc00d002a0bf2226c51f08991aa635483bd0d251cbe39783bd07861cda397c72f07821d1228cc30d08c1145e28b8518965f04c408845358a0a14d2596c257051d2cae125860084af095c12c801696530a8c1624b27822204540408160964b0d4c042838c96470a8c2ad45498ade15221d5c4f7075614e224dc49b15c52c86231845f15c30dcc186464195ea0a6c3204a398282))) (q (q (ReplayFast.packedGroup 6 0x2a642089a9015200a42238449108620e41088958815304fc421802902920624416846101562684037882f0152083c40d88350b5a049c3ec8327106e27b45fe8205107d06260c48163107106261068a9c82c7049c4a84149824e1f640558a99024e253c3ec40ab824e1f64014806d015504fe014805a824f2fd45f6813f1086022c014812706ca01bc41587d31082133c0fb807b02c620a42238165034216a42d681db0b7e20bc3058215106904fe0458029024e0d94037807b043e058c4148217043a20d415c8bed0c41034e13a80d2824f20e4420858517e1048e16e83b6815726dc54c40a9907a209403d8bfb1061023624c81f480bf03f4413405d824e1c44412405b81220622001c029000608444d9400390521f644188003105a016c4ce884080b720a43ec8003105a0d5401480e30aaa101c3ec8029082228944f58459110220e2001c0e300b6017402f802904ea20d431a82b7011a102c512814913d616842218002811b15541aa8406800f00a43bd8013107a20944fa8839000e209c05480ab011a0d541af835d06ae210c41f883b07be0cf424285010a9e10145a680e3843608745fc408d800e209c41e882508f6024c014808d107e0b04071884306ea01bc04789b910522af441840e393ea20e409f882d0896023441f82c1024620f4412847b01c604745118828858304fc41689f5107220f441282c1065e210c2258275106a0854417881b0b6617942c182cd1076100c41b432f827e161a160c13f105a20f441282c10aca210a160c007104e023441f83df10760f5409f882d13ea20e4225832e827f04fc106883100f620f44128219106a049c1f8413f811a20fc091883d104a288c414811d107a0fc44124123805201c44d8408d811a2f24416408d811a20a4091883113ea20e42a38843089620f4412847b10660b0403c813e858304a4071408d824620c4160883d104a00a40468275140a20d2160c83d05822092046c007104e03ac04642c1841e2792046c1231062023441e8825005209d441a88330582056a2a3c123106208444a1883d104a04a41f8c47b0126158209fc1bb0fb1048e03d883d104a04a44fa883908f62fdc071c5e30c6e0c22003c0e3000e210c0148211134e001c1b4884281c7001c4218369106201ec41e8825024611ec56185890bf22f244168275106a1824003884301b2004c0058029027e20fc071899b107a2094003884302461dec2a383f107ae20ec5c2c47f0a89038e41e8825005203640038843106218245e4882d04ea20d409f883f00f6048c23d8ac30b1217e42c085970126038c2a383f107ae3012071c029056a121c14280e2827f004c0058555056a095c09f8290958720f44128bc9105a09d441a8609000e210c06c89f51072004c005802906ba0d5c41f883b0aaa121c4cdc2b504ae2b0a304c00710862f242c3c82d107a20942b2c21d13c9001e5e4882d107a209409189f5107211ec225835f000e09d45c28834800f27d441c8bc9105a112c41e8825012600a4003807100f601bc418827506ce0d8c41a8833107e20ec160899b0c11001e4fa883906be2f24416844b107a2094091847b0b0e16242b285e51536001c1844bf3841a069a200c367082210025e4c84113ea20e441981b312a12e161078215106220bc03d89868fa71f4c4164b5d906a299c41749f586ca27d254ec029136d26a6544882c928700a40388942907b00a406b445388a6116c28045fb811e20a223dc1f7005217ec421801108f6069c260806f108220f441c808b12a30c843ec483d88f620f42fd8842907b004c41e45fb88f607fc54e40e381c620ea28cc451170911ee100882c827f155409f839d08110806103884300520da4100422d8aae13d424441898422250a0c3c00f008500a6014883117fe2fcc3ec402980d6018c0148bb716ba20b40fd884117fe1f642c28043131a26a45e4800f003220ac0b28189034216ac2d1818703b620bc24b8353090e210c28c84cf0eb906262218449031100a65ff87d917da00a20c4c951107100a62668bff0fb2161442089a916ba20b44158165043e06f45ff87d902c620a403e81fb1082018c41b8029063220e4021800f12a2110c0d085ab0b6616b42d185fb0b7e062423d822d04ba14ac15b8282980f136c1c64c05890e20ea601c459178930061a28b3880f701f403d882902c61f625aecb5d17ff21040358327106e0c844f1883897fb0d7c1ad883912b620ea5aec7d30fb12a765448830933b1f6441a82b903fa01e43d6882b133a076c417893d15330c8441c4a89835e20ca41ec4591531058e0b187d3836620ca0b1c841010e20b441e89d3153a20e43e98163131a20bc0078019105626a40b48a88953b274c41b831910812a2654c8443103616ac2d18833030e06ec5ae483d8b0a210441b8a89064620f2544c8431512210441684470c3a20ac4d48a9d0b6617ec20a847b0a560f42544c841099e2fd24a7c327062a0b4c41b47d386e6021c5448217106a253c3e94bfb841a083c5fcc82d13cb09d441a413f827e155424389e4940b281441949a5811201ba100c1fb040220c44d2882e94a318645284bf7889221025fac83117e706ec4194bf1863220da5f7c95b10712fb60dc88328993288c264813306e2104c20347d384ea2092069c0d310491eb60d588328e23046406b42cd8896) (ReplayFast.packedGroup 6 0x26ba431c065071121460ac806e906f034c390c3f5106d034e1518acd0e42094413d8b631652296c11980d28107020c02b44dd87ea28f225dc4bb0a8a13741c1837b17162652427c4b31382155c27b84f507ca298c2f244bd897a20f225dc3f509e213b410684ba9097144c52a484389660fd441e8485138213dc2f28a631759210619a83e681f303e41f3483b80b61b1210ac4f707e505ee10a817b05c225aa246c48d107617922aac493096620e4116848913f613d40e5439f80220e7a1b6ca9f179625342aa42e189ee0b841b68a068517149c55540dd866a037414583e68e671ccc5d18016890b0fd427d84f507c6121441e47298a460f1c1fa8729107920fe25f8a1a907b0fd42ab483b88521b6241cc493173120de59184f712fa0f8a41ac3f5082d20ce25f8a8a90632dec08b482f825a042c0ad482d85e20eca415c0bd16cd1b5604886d49053125c2b4481b903609ba3bdc77b04e1209e24c848a904b206c138472184a21c8240dc4ff07691f6605f83b68fa72efc1e3891e8f5b143c24a85448ef713fc1db476783362b3a3aec121028d1d4e51d888a8e8702fc233c3b709fe09ba218c41908ce10c221ec3950e851086244848f042e05e209ec13d130a2ab20b5c42102d610f2387c4750e1d0f6e288872f0fa90ad62ab82b486db0f6c1b682e08e6f141c284873c8e670e741cd80168e53156c2c184168e4f018c03283f5055a1572392c13705122f9a38fc71f05da1ca2390c2a30519186e49b861b15e90c0e01883028e37124c26f4711920623ec467470996de0aba337c64d016619ba367c2af04ae088a020c01d00f20102360c091071919d627f839707322d1c518467180ce01ac0ad45b781b616da2e2c5c504c205042e0841712722d4a0cac205120106360c68195002d19b65e0815b082d18de36484750d9d18ce0a08b808c4311e429a460b8d26193c05986708b6f16dc4c044e38e4e1b0427187248c1324c40d3821b083d040e08d81028aab108c2aa4583811e160a2fdc13314150b0627782c081630244058405d812201722fcc36314a517ce0808b9c8bcb124c5cb45e3892a18ca2eac4930e35174e2498b688b672d7c35042ab87fa0aaa091c2d3024516c638281c2820701d408145ad8186031c01d8a5681570d8c05545ab826e299a160c4f509fa0b0226bc50709ad09de2e682768b5312a443141538482054c16445a386ce018c2034589952616c41da458794be28fa2c1c369015115b61e38a5c8acb0fd4584455f97820e22126c4af12620a32058c369180d00160b281e1004a16ac00285770b46157c4dd8185049a02c430045618ac201bc1fe8bc28ac30fec5034555897e287c248849902e5153e00789488a8f0cd4562839d018a00ec01985e88a5f123c24484d1842e132a08fc4a9023d0ef61de8698899f105430644cd833e2f320bec1d502f9132601d83b112ce0322257c219034d05a60b48aa8894b0f1c29f447b8a36112e282899688831254220443788ae14640ba825a880b0bb4175872087b3090416442878c76174c2f983d9050d0fde07a80fb02720f8a1f8c2df06190efe006801101890dd610c89fe85f3004400a873705f20c021adc64b0d1e02cc33643319306156a197c11300660442196c039006a0452166c09d01ed0b0616f83108563144c31782650a01084e249849904910816565820508ee11c43ae4205959608143b0420d87ee2daa102c42d15961d9a071c0e308ee14ba100c01503ae085c2ff41cd88e60ac20e5c4b30ab1068612f897f15e9062625b89f682c70bdc1db41498026003c061413f877e1cca038c07110a2212c0ed884e825708fc1614127893e12941c4411f88ce1064268410f91ae09d444a40e388ee10da06ec3351411034e0968af716de02743a940a9843a29e203dc70905360a7433a407180e223640ef88b680e307840ee88b480bf04dc087405d84222802014c3310007125c50f4001800220b454481270fb220c4001805c800308040004003800207e441781ff108607ec49e882c800300a40478001000620ec02f8bee800720f4412812706b60d64001405f907a2094014812706be0d7404780039086000c41f400784a209c2000c07b000220b40148071024e1f6430980190042007c0038836800320f4412802900be000203dc029107a209402fc11d0bf5000602f8831107a209409380010fb1017e0488028800f20ac0b581270fb2001c00b82d300bb058c41c402981c604fc41c80a9029220b40fd81270fb201ec014836500be21040378217105e01744c38443064e0c3c41b405d80be04fc41c8365005201bc10e805d1069017e09f88390256062441d8843027e20e41b2802901a6047c533882f029220b40b480e3015207ec003881b0b5616cc4c585e70baa07342578285099a0e2419f832d07aa037402f40d3827e20e41b280e30152052441681fb00f600a40d0898701a62d720d0c13f107204ae2218bc481a7052441680070052034a08fc83506ca00a4095811f107e20a44f88953082615b42034189827e2fba071c83d104a00a45fe8843031220fc1ac883b01c624ea0c4cbfd108620f4412813f1072049c00184c914ed058e190884082930524109882f0436210c054807b1082133c3d681cb105505260a4813f1071052601489b4827f058c42040a9815220c2055c3450711)) (q (ReplayFast.packedGroup 6 0xbac17686d684831b9423a86ea84671b243ac85b70e1507be1eb881c832b205448e8813102d062e009830081a7062c2ef80d3031609f411981ef175206520f7c6c502ae09cc3958b82832b034c05e80b90316065411983c705f609f451f86c5041e055c0f786e3022604dc215862f15062a0427b88110c5a0a1c4ec806f066e0b8a0f7c27d147e1b140ab896104da277c0f78113026e29944d6883b0ac908ce069818b04fa06541e5861d0e85062e0ca80d30a2609ec1e881570d8a0f3c05f8743022e26a42a289b503dd009601281e1137615f40c541959052034c4cd884b0709034e13d80d2821f043c48b417989fe0e5c14e827081a70654069889b0482021c16440d3832a2f440ca86c102f226a40698a8504da25840e2825314522dcc119824105e20e62069c19502f2063c069819b13520b9436084a505460b4c1788a1913022a7c22d8b6f076221544b1850508f211dc1a14855940e240235fc95f0d61116e35f82c281a7090411981a9031e05e44d484a5032a144c151801305e2287422d825101a615c62948a5088b706540bc82330482063c4d482a305e2004c0f28399976e217a0bcc6c1032a0e641368273038a070427f8253018208cc12082a3034e23f40bc4399831e215450c88550386063c0cc86c1032a26041cc82a302f20cdc199857082f3108c28982e308a6116c601825102f2124242ac18f033206541208855054623f619b83330711215612082330352263c0c781990d8212940ca851310aa0e64151842905c628743168b7304a2034c53d4855892e0d4a360c193134912960ca84a50bbe0e12316c95b124904ae0958aa28c3b18bc29f84f9076209ba151ca2913fd0656289827b032a0a8c136827309f213f4016897e8547065413d81b70c3a0b220cac51314aa065413d82a3038915c61c2828707110a8e13d819b0332063c0c982a3083b0bec18082d5092e17fc0098429091e085c20e42a38c5a065413d82c9082a0a8c5e28571100118b61518bc507960ef440a441d83ae03145b742a3883a2b542d983cf04f60a8c414828705f60e241b288008547065413d86c0832b09ec11b8233032a0a8c4d7826d12c209cc27e8b7313f2003c2238af115aa16f61e785b31029111e4ad8ae109210656121827b0336111c1e785b3032a06a41198241048620a450e444784f614fc57784150b7911162228447089223f2222c8c7088a23422dec27b0c5e13e41378199018a027456a882900260c440cd82fb131e0adc2de8855064e18b250fc3cf0b660652481c2fb16da282242fc38906d224ec481462d863622c444f862d10bd28761c48bb7136e0da4230492594ee12420e5c9850395122e215848a924300ec180484780e601e4423481f903e249418d89209437004c00780c49433070c506c4af0585205e48e881694170d9c20b4a07954a200a4b1c9630ea9226e4c68043018209ca42ac855114e18b444d49b587620bc44da416382c62d42502c2f5070928062508a1093ff0a7413749fb93e229dc584496388ea1d2a400c80111e51b0616489630d822714164480190020c6c47c49f780ce0c4a4d7c9af04e527d610d8558832f0b940cb43bf965a0efc00b49eb812e05a24f2c3f515150a461488be9059926d60b1826e8d9f2ba433c43bf81d60efc367466f8cde1a423ecc6750fb102b606a80d7014a02b24d9c31105ba0eca0b1c4ff02c51a0e27c86828bf7023c2fd47378a0a1cda4d8c3971691052e03c814a87df04941f742f9801a0be220ec27b083a066c59a8a43135f00ec4fc47259222203c18d890a8d0713fc3928bac8bd70bb41758682884f13dc21344258a4e10942f549ab831e0664135894e9353066401d827282c7094c14e816314510e6613d84ff0732269e1cb8b50934b08dc0e2499d82ae2e0c04e8112933709ec2c3472b92fa1b8e0f68a608d8f287453943438e561b1c1a186e2932f0d9c1b482b48e9f11c43a743c387861d02381c283038503c607883e88da71b4c381498b850616c209fc13f08d20f02273c243038a070c2738219058520ae4c58199031e20aa4c5c26d04e602f4514482b905628a413742a384a60a8a386c49f0e1a064c11d8931168207d24c3c2e90e3d1c961fa87250ab50bce17982530539254614d89509307031c00046fb87e21bec4a4454f8a9e010a3b1c47708f21d8a4c0c065034a2d5a4bfc09f018925f601a8039022d23fe535871d087d0e0659f88fe825728842c1812a86f30e041bc806e8cbf192434380470cbd25ae005805492cf00540eb4959872a2b122f5c9350a010a76060829c8837101c09c83e887b3106c1da429d8176005a143c15907b1036e14e85eb07da036c1434953896229124a8c9790282254241bc0bf106d25465a28416906f19d41da458782ae161c5ee448d8982130c03741cb81462b320bdc4b30926072c0bd848c81a720dc069466d85560fd4336494f926a0ed24a6c395146e2eb41fa8a188b5b2f1c2d6423980ca285a117c22f047201ba4a1c585037d24f6506855c926f00dc0f7491f898a1562481c42b092120c6418811491f7292c08948d987a20ee246bc0bf16dd22de0e081bd0113022402148b5837a26940e04895946626ac037488b826e04c45db834f02250efe09b8b2e85470efc138415d86ce1572069c2a304f6034c5b18b2917d609040ae48818482) (ReplayFast.packedGroup 6 0x3c0b0827304a60954399810d002e20ac0078193040209a407882870826045a143c6e300aa01fc143427d882a23ea0e6c3690a5d058600b810d1056003c129816081c7038c34e869f0d4612a40e6427384d2064c040c25510620804040805500c603f20b0c1c1116e0a8c13e410d802e09cc12888d7176a28bc415810d02c217fc2d983cf05f603dc479416181a62ed400b827311ae25841288a5b145e04340bf84a70d721ac43498661074e19fa086c01704e620ac06980f104a22dbc4b0819914b6144c21081610bfe043416e830b08a61c541c0410d96b611840d6809b081603fc1d6810c82c309cc4b0818f04a228bc00b8b6f11ae03c45da80d30b6605821dec0ff021b0a3c0868406875b0acc53f80550a610586253851b02fe058420283ad077905861e7828d03a60a3c0738715169a058417d8a69009a207a210c0d301c5101614a84a70b9e1aec34a8a750d65031606286de84e7005c139826f017e2ed40698404880f1fec4528885177a214a139c01710562ed4069840704e6048c2024273880e03c400b80d304e62b440d68ad70436095406a82af081603fc2608a3300f610843fd832111cd108640788ad112215fc43d4407976a005c06980bf080b16cc1e78404839b1a7c34d81cd0d451016157807b11d10e2e157807b009a245a078c84b002e20ac07885ff0709057e0368afa81e3005c07888d715de057a19bc9db043a2bea0afc513128a144c069815f096a12c419b82b3070d0cde0788961031e0944126801711ae1cbc1e98b6f02c303ec3a9415f928a0e12078c017105605842028493085203c42448a5b02be1c32078c00f002600542ff849301e2122c19b81d700ca0e1a0b0c4050bfe0582143c0650b6105860078013002a101400b80d308520e2c24482870932075c032806900da01540b084070e650e2e00b83370676004c2fc838b00c6023c5ba44059052101220ec06500ce132a078c42901e110161c2851309b215120b0c16116e909de28f854b04ee18f21dec76312c50eb64b1847908ee186c38b43a7844a2b221cdc47108ee1cea1c0cbb903850d0e102891a82bf0b6c56b40f781ee057c39e42998e161d8438c876505321d7a0e0c1c517e60702111c33b07360b8a0afc2e905da1cb207bc2eb05da1c8a071c67b05361a8a062c8df11ca077442d401782be005a026c0e512c5005e071853f0a262954026825101a62dbc4b08199002e038c1e380c5013a088c52d8069176a03da071c04d04a22dbc4b081990336034c0718343018a286c490809d044601ac18685b310010d0e2898a55009a2dbc4b0818f04a2038c0cc893507660a7441680af14b6034c1728bb7044603641a141098cc21a24084864e8687196434281090c8d038e07183ce85e701a407bc4210b61038e2898a55009a005c2088b6f017625840c7819904a2034c071873301ed038e2898945176d0136026834304de13e429e804d01c6034c15782f28687038c1a1819b135e11021a1c0e3143624840718a1b009a0ac2179c07b0b6623a2158c9490329058e483880b064e245a026c04d04e609bc27f84f909fa0ac40b1404d8a2625142898a5502c62ea45da83bb01c60134005800f14b22d42026c0af13f205fc34d850712ba0134318843309ca17b41d3868e82c7038c1e740e588f211dc35740e381b6038c40d80e3002e034c28980bb075a0ecc0b182f30686039433889c714aa157a072c01701c602ec1d683b30182058c17989e10686144c52a841701ca0e02179c2f3145d0eb627f89a687330814178c80f12220c7c48b416385e2058a071c0170a260eec1e3839904e6119c0bf819b05ca295407189630d7d038e28d80e30c421d221ccc51314aa0ec41cc819b08810e6605d83bd04d2034c00b83c7075a03041dd85130856140428a807b1346258c1cc43bd84da030412980bb04020e0404881c4873314d435c86b10cfe29bc3304381976e0e2403681d710bd0d0e58f8958809b141c02684750ac610143028434854701940d34017802e036e24c8568802f036c1e5853f01b60f2c1de8199002e080413780c5014202745d7872f07fe0e02100c251145208041a1401781b62bbc00b404d8a0e264200bc3bd0332066c0c780db083a034c1e9872f070a0a8c514801704de027439783d3009a2ce4111404d809a0c4438a8800809b01342ea84b116310a8e0098429018a2dbc38480f10676135a06dcbd101b503c624985d30911036e1de818f03320a8c49a80d301b60944009893507320cec0788a130e650e66009893301ed036e0cc819b01a6036a0afc08b04f9036e1cc801302be26c402c80da8733004c1cc415f855e10a40af851304d2116c28083ff0a2a01ec59f88ab0f8a153432844d780f615f2210c06900c6092207bc0f7044503ee05185d1051d036e03d82af02be03ec06d88450c8a1934324822508ea135a1dec0d30a2609cc136896109fe13e427e82af0aca27e44d7802d077a124c210862f07a61cbc4ad807b120e202c18d890c877b159413980d312c20abc1e583bd00f615f42a383848afb0ffc59f89148acb034c136827312c2094c14e845b055e01ec1ff8b3f11d512961898b4f0c59116e19d8958868713f41a18a2887330cec37c434386662822143c429092108ce119876481b7190c32a865d0cb6036c331427d931a010c016827284f7)))) (q (q (ReplayFast.packedGroup 6 0x149c25f842308be12fc293883306ea1562002c84b000900de24984b3017e13d42f2848910722dcc00a894a800b02f40698003105229c41dd8837000e00dc06c8251000a26ac412829103aa043406dc2e50d362a3c34e40d9877600dc1b680c18a360304356844a8183146c22584730e9d00de336894c800b094400185130a4e108c01b800502f2140205fc4b302f6155a05ec52b0b6629c205cc3f5090a137406e89bc811b0fd4079873280a3149c2118aea809310a429384bf05be1172003c51b000d00de0d58bca8007212c3b38002800f001c4d14033841a01ba012c4f7076d001e34f85ef07850016211817c800709a400280ff002e09fc001820501a6097401989c9037606e40d9808d0e2a045c08a800704e2053c0aa82af14ca010c01887d90bd201ec45e890b11ca234c42d81e102ca09ec012403384d2001400b827f0006034c2898033006e01440c781930332099402483bf0a521862028c00701b60126157807b061e0e643138b86806f00143ec801704fe000c5e285bc8067001400180bf0066248417d82d90666125c0e685fe8067144c5b08005017e005c13f8003040a034c01982af00f6203c4858325079e245a019c0b9017a02fc00b826704d6034c21580c5037e24c4126828d04b2005419b815f01de29b2002c01704fe000c10280d304ba00cc01b89c9037606e40d98007055e0124018830f00f6010c48888bd0f8e216c47288d3083a05940028a9b06850126157807b117a1f1c43d885b11ca234c485802703c201dc0b281fb030a16942bc85bf009225e4114403781a6005c13f8003006600dc1348051002e09940c7800304fe144c4148bb10ae101461728205000e0abc03d887b061e0e643fc841510b622b4083864b0c9e2a3c3244037802e09fc001826901a6144c01b8251178a065415883ce806f0abc5e2807b044500ce38a801704ce09ac13f800301a600dc0d78931018200cc02884990c45030649882050a2607cc03880c101f600ec54283b1061e03644f0819b049a1b441cc40d9892e0d14215848e818324c44a280c103360a343688222818324c4040c2c10c5900de00b826b037e034c28989450a8a024450b82128007005c00181b3037206ec13f80d31392023438a8007139216142118037084e0eda01bc2af079e01ec2d9891711c6216445d80e503c20902001c0db002e030407882690cea03640018513006e06640d5826504e6118426184c11466189c08b403782120304078883704d203640018271150a13e41298081006e104439940378846003c01b8b21022e06940b98a33088e2a52084c0d3002e030407882690cea0364001851304a2001c0c7819903560efc13984611362130c2608a3316a903c6001882905f5036600b80c1017e144c05e826704d6000c49082d70c4a0bec06985ff0a3209f2062c091141e28e4124400381821f6400b827f01a6000c0e583cf0b660e2a001c01704fe03043ec851304d6099c1e782a3032a0b7418582db089e114c0018bb9037d03062898b6105321fe414e801704fe034c28980d9055e19cc4f480c109fe09545688ad70a8a06bc0b9847f0df20312060c29904d2058c00b80d9018227a4069827f053a19cc15787f90a2609b42088271031e06640da81ab08c2151455f84810e66031607880c48183108c069851304d6099c06080bb075e09cc143850081b30a6400b80d30a2609444f480d9000e06ac2308545092e12040cd828c81b3005c0b1825104fe0a7414c82e5015e09ac1d88233051e0a3406c81d504de0422119c01704d6034c159819b141e09bc0d181be81e318dc1208673055e03c43b082330e3208943dc42998846058c14e801704fe034c28982cd055e19cc14c822304d6099c4a4895b002a0e5c2a2844f08a612642488b73037d0b36211826902c6005c069851304a20ac41dc89ab021a05f60d1817c85631514208849703362edc147828d087a120c1db83e30599058e28982d301a60ac4157801704fe058a158c2b10a26072c169c94505f50ac600b827f143603ec151c3cf05610a7628d80e5089509b613681ab04e10a6621183b709ee0e5c59081ab0ef5058e03d83cf0b66058a0e5c01704fe034c2898251000e06ac1e785b3039606541b2895b07e21154001819b009a043a143c28704fb09f40df42878846068c0b9845716da124213ec05d08c109ce169895b089e000c17f426f82f220b414e426d876a13dc5a54081810200dc418426990520e12111c2230e4909161c1898c8447088c40383211209088e1938319101103de07b839b08e2261a100c245008504be0978588821b03045d240fb94362482078c50708ee1c3c23a87690b6e1d6a071c08b0b61005e2898a5501c609445b7801701f6034c0788b5b0816144c08689450e2a0ef40cdc2b302be0e22086c01701c62dbc05c8961033210ac415810d04a2034c0cd8a5b11ae144c14a828d03a608044ef89450e2a120c17d862f0b6213dc12489f705c50806071801712c2066c46b810d143d058623a846b0d69038e00b882b002e058413780bf01c609b40cd89df092e0bec0c78a5b021a10a4252822301a6005c0b0826f01e2038c13689df092e043452d8715033202e429f82f301fa09f2071c01702c209bc08680bf04da066c39b80d302fe038c31485631272181414c869d15be1d520b0c0171056) (q (ReplayFast.packedGroup 6 0x102c2bb858b0b3e012c05b80b5067e0d041d088c500620bf45b282cb119a018400440538692041442685790af615dc03a858d0b261684039889912b6014a039c07503c6219c08380e115662a9a029c05302720f7c200405383c6219c0e188cd028604842c080cf03ee220c09a893a807f231c1b181c30f4a014c01f87ef17360e241c388cd00e62134015881900a900fe02988c703c6219c01f8079008215d42d080df01fe041c42687f90c21037e06f811b918a044618c88ce81c3102c20881470242233206fc36303860b540a28387119a102c3ae404183c601044334053918e05040f188671132025c080811b00a6037c2ce859701c2034430840df8282231c02987ef00f2078c4338899023604041b181c3028e102c1c3405391320d8c0f181c317360e1c46680df109a00ac0888052820b078c433833f0692012c426410385aa00c455b40d187aa100a03bc95b118d01ce1b1840b0386040c4518415025a187c0fb807302520344441407391960d8c0f181c3020a01cc03b87ef1182016c4d08317118a0b542018345146e107c181410586ba07942fb410386ba078c43381c3024201d408389dd028e07dc2cf893b0b2604d4067888281bf078c433802306ba102c04b8125020a088c4658415114601d408189f313ba16740ec81f70b2e038406f83d5050a07244a58967117d088e0f18867012e0d741f781e587aa100c0f242218386255c46681e310ce160c1b488a30b5601f4090889902020f5c0a38bb30be5084e46581f18646233a0f1c1f10fde078c46287a50426232c1d885450696125417d421393d207ee18f88c683e3078c2c288c483cb0c5c46241e38e2a072e0e587ee83af0c744674025882a009446c83d2804b10541e580250c5d028606380c301420eca0eac031116e06dc5ab41d38006031a0e8c0a31131073e083859b1575073619088ce83970c9c46741c3811602440e141c78f1e15120dac0131762292419e41ab8a4a0f3a0c6c2950ab615641f584a7081e0ae426a418195ca2bcc0c6414587be1b62030c57b06b201d42d78061028a06040e3822103c506561d8871c82db11d423586fc82ab00342b9414f87aa0ffa07dc3d707dd039e0bf84cc81b312544ef403984ae0a4a01ac11702260274355402f805e066c24d8199001e00e401a897d148e0df40aa814f092629544a58189145900be0cd849b02da000c56d80d9148e0664017800f15da074c073897d065a04b40018bab0926252c3068b8f09120d9427d80fb07920652073c3790936039c1968198833705b40eb81e5096e1c6a0ccc16d000606720c9c28904b5063e1448a64826704c40998aac831725cc1ba8b088017002c0c54187952e27120c2c3130622019c0c3417d816221820bdc369161105e61b484ca82cb07e430a4143918e0d74466413f8cde195c254835a81fb27c41b5831105ba0f8a07dc19d17562c52072c95b13d20d4a06dc42d05d61c7a06cc0390339011e0d7845e806f037406d80fc800f27845d5400580062b3c0b78047000a14143a086c302862bfc3a6897b057e0a5c10f870703a220e436d8bdf0e91001602380e5006e03ec567816f0a36001c282874d01b21d2423d846d0e8e00141458b430db503661258843092612cc06c8533165628ac1dd80af076a1cc207dcacf02de1bc201bc037008d03960b78acf0d85036627d80e4808f001c567816f0e25001641f8004806f146c4d183bb0a0a2542003c04701b22b3c01b8006808f2b3c023874d0ace036456783c3008f05ec2348473008e04fc07d816500a21bb20b2c46903061ba2023c04701f705ec23981650d3d011e0bc817b08e6011c07d80510d3d03ee28285fd12e211a42398003159e03ec2708b050dcd03ee2828629127214b41dd800301b2124c52284a70a920fac07d86a70cce1a920bdc2630d45059624f805102c905e629a847308d2159c35d849312a61ada09fc0030e021bfc028c49312a5011e06c8003159e011c0bc847b00a211cc1e0817a80a31cd43378464808f000c06c8acf02f211ec2498a4509620594028813f008e05ee3358464808f031c234835b0ace00042718663008e1b320bcc0030cd105ce34382e90d19036606c8acf053905be23b847a82cb08dc57286c703e10366121849310722914258851707760dec2498a45096e0e0c037815101b2255c20b40d984860dec2498a45096e03641634163876a0f645dd83b282bb000c21b410d800605ba084c50d07b503ee2d68a3681e72c042ab40378aaa20e4259823f046a091c49d82a70ab2270427c84ed13720ff44b2803680670fcc01940f192de27f416140e585c2122206dc96b01b503760ab8a8681b7055c4ce8b7481b3054442840c1976e03d205fc0b307522dda05ec39f02e902ee1b4815c811b131c262806e80e314843a84017854e03d2002c4bf11da20cc59b81cf0009000e0388017167a000a041c3cf1069000e00186a080e3000c13f86a080b3069c25789f480af01c43304051960e020c31c805700b206fc0328049801a069a002c3f90559000e3b3884b000a144c00180bd04a225840bf80511056012405f4051800a02f44b08199031e2dbc12880030a2629c41dd80510176043421280da80a302f41288003000a25840c78007033202345b7817f0a26286c02880bf8d361a74072851b128102f606980030182) (ReplayFast.packedGroup 6 0x8044e4820500ad02e60d68ace816f06c40d98a0c81570ee4018894e810706c40d98617059100b61dc802d010502a61ee83d915f20ed2050c3710c0d01960328998812b0d2c1c2408d8a12293c4a3856b0319020e05083b8806725d431d85d70bfa173414d8b13057a089c019401b8962006a039c08f00e501c628d807080c704dc0c74029898200a2005c00b120500ce1258af515ba275c4b4836100470484315401b8a4a2e9c2498b02802f10540c34007800e0fd44194007811a006c1fa801700461ca40418aad00c6001c5ca8b4d00de022c06c80850a1a0a544fd89df112a2d8423f83e30722000c019866b0cde194c05485db0d9e1992019c2fb0002025401940a988ea11ac0b680db0e7e02fc365409582c2197a031c13710822eda019c7e310fa0c6c43f401b802e000c0038023003620d41fa82830066086c1e780631492016c2c287048067006c011883507ea00cc031c063079e2b1c51a8a49026e270405540338006005c14180070106016c0198b7f00dd00ce26380078106005c1fa883d09ee0f8c427833510c60fd42ae8017107a13dc5d68a6309ea2c24001828307c6006c04181370152209c0198335004620d445a8895079e001c04a40a98daa0864071893a80670fd4019408387ea0d8c1b484bc80470fd45e38023002e213c05c808303a6030456340838046020c1ca81d2810712140118683010614342918500810702a41fa83e308fe15a4011801b0556016c26388350e2a2f1c0ca8083018602540068be081530fd400b884f090a008c3418715161220f42ae800309ee2eb45318137104e033415480c51315008e38a83f5004613dc27685230aa60f8c10689ef0006005c1fa884f08fe2d842ae8727055a283c10c870280471c541fa8023107a0da405483e3041a264c5a6836b067611fc2a289df1422143c1028b91016b1de43e8831b0f9902a61fa855b002e02a409b80ef066102a627883f507ce2e1441e408d802e210a00dc01710860fd400d855b0aba13dc5d6812d011e023201bc60b02de19aa00dc08f0262005c1fa801b015208741b780370559006e098801b00da20f427b84ed07ea0f8c1a389be80370fd441e84f7175a005c00d806e806f2b640ad4033802e157441e84f7175a298c20f401b80da19c4077893c802f00dc1fa801702a22e342ae8159098e01ba00bc037002e0fd43908835003600cc584883d01e6157427b82a717160f8c07a80cd06fe00442cc841f036a0f3a019c3f500361c84019806301f211fc41a8a1113be0f3a019c033006e2e2c1634033806e0fd40488bc309ee13b45c283e280370fd400d89950ab6157410880910065006e25d80ff106a00dc1fa82b708160a9c5c582a5112a0dfc048808b010a034c26480b5016e2c244f2883d01fa27bc24a8483040a006c3fb87dd0b6a1fca00dc01b029622bc458401b8036008442e40b7816a154405b808308fe284205bc0371716021408980b507c2034c1fa848501da143439483a50a0200340c940b5806e2e2c41a83f501221b1451a80ad85020f3a01bc01707ea1c84036806700d60d8c1bb80bb06d200dc07c401787ea1c8405a80ad002e0f8c5b084ed004620f42b08487047a02140f940ad87ea02d407480ad054a1c8405b88951522034c0768b610a8614440c040b7842a265a00bc4f7073a005c2ad40b5975a13c45b040ad932a02ec11840a7874619a204ac39507ca292458b8af880f31114388407791aa224c13a891080eb1cbc43940618136029c056404b8c16260a020c113065e02140204037856a00dc019c4f7006500fe4e48034802b0054007819c804f1ffc402402596622b3a011c3f5107a08742ad400980c223140e580091146078c01189d30049008e01189e900ee232a011c0091146272c01f80231192231c1688357004e012c2c84027804623244638883007e01d416883570612078c433809503862ae45eb88cd1186255c01340758046232416883570bc2012e2f3832a807f008c464804b118a0d0401f404b8096231a039c41316c9012e00488a3039a274c3f74041869e049c525403f807e1842004c061118a072c004803f93922132004c00900c2231401188c9007e0d6409081e310ce01d41a08072805f01e43094027888a233a004c0091106078c433804b0012220c01388c103ee0184462802f11a20824461813b136e0444463402f8046232401f835903c6219c02d80b1026a102c44c810101f5009e0e181fd03fe230c4e888d08013008c4648061118a0b3c0f18867004e00fc1ac8121012a2aec4f385910bce01043f78009109a02dc46081f9016a22fc0de81e9005e18e205bc02b004623240db88b302ce22fc53e833f065502d601188c9038607f40fc81ff118622fc468822106d2102c1c640418b2a15d402040618b0a1fbc03088ce80ef07c4462403f807e232c46680b500ee231205ac03f042501de4f681d7118d01ce5ec8580807f233401f88c7023623340e1803f118e07540e687ee807f078c01f405388360ffa01fc37108220c344f8812315020f22011c95b0046228c0398053007d008e0f18073004a01cc4ad8363004501ce46580730fde256c0fd407383c6232c08188c5062e01da030c32113d2231a025c09703a1008e1a2803f099e228a004c11d03c6219c04a810700ea008c0e187a31576073c2c885930b2a))) (q (q (ReplayFast.packedGroup 6 0x427784ed0f9a0c5c3e88bc5008b06cc22f4029801600a43df831d0f8500a600580290f7a0c8c3e1400b8002002c2a184df0a1a14441e78001002a143c27784ed0a1a1f54102845f03661f02015c047000300ac038804d002a002c28685110a2606e44e4803f0c1601140d98943000100ae038804d002a002c28685110a86144c04381b90c2e010c4e4803103ea0004330860b0056262410b812d171d00062a1800b03ea143c28681c70f121e2c3c68001085e0784372404d8a1a144402683cd0e721f02026c015009a16143de404d8a1a013428787c3040a0054045800b06321efc22c8b56809b143c286851106fa1f0c17d87bd096203da023c00b17a9005600a850f0a1a14440238503009a2abc17d837d0e5e1f3c1908108809b140c02389e9017a02d2023c50d0a22030428685110b6500a6288850f05f6150c01440458a22144c063402997a6039200ac015005100ae00580570f021df40ed877e805300a428187790f421f54015800b0a1e14342888543064a0c7c3e487bb05f60d340fa878503c217d2015c36513c602f2014c01502fe143428980a70d410056287850d0099002e2868511002a0114015802900160dcc4f180c50ee50116005802915c2003c0444029805200ac005850f09de13b4286846309b60812014c015005100ae00a80b0801700540058029836206bc3b8401f85f20702005c01f178a007c005850f0a1a00a410287a904761d4423b86e0805301b400a84ef0a8612243bc801512b61dd428785110172014200fc0671619005627784ed002a2f1400f8047012e0c94014401f812e0c9c00a854312b600ac0728bd31292004c2788045009e0d9411784f303ce2fa41fb81ed003e1444007851301960b2c5e2844308b21eac0e3879313d61eda04bc0150a86256c01580e517a6252400984f1008a013c1b2822f09e6079c5f483f703da007c288800f0a26032c1658bc5088602dc3d8878d0f22116404b81690f4d011600a85430056039402280be816f0054033c54312b628b2015c50f0a220bec05d40298a1a2e4a00ac50d0a2200543e8831f016d0056288850d06520c841e787ce8017143c27784ed0a22144c0ec800b002a06dc58881a916420c44033400b83b2002c014802b13d202fc3b9850d0a221de4062c32301830f3c3bb40bf805627a405d40bd86522f6a05dc50d0a2216cc1e780b58f960c9c3ea401f8042007c3cd402b805200ac3138067816a014455a877480a30c64190877280571e1c3c283210ed500a60d881bb00a2019c3c1802b0051019e27684ef08c6143c28685430f86081426d848880a302442a7400b801601140ec8067017a143c27784ed0a1a144405d80510f920c9c19187750f9e06c41e48463040a0df407b40bd80ce01143e880bb8416150c072895b136e2f142ea8bb6816f0f3c3ea4067860e019c190831b00a21f32033c06701631de4036c1bb0f85019e18e8319060e011428784ef09da14342888513012201443b9879b0f9606c41e48a03082a118c3d3878d022e1e5422481070d790146048820b0a1e13bc27684f30a22150c17d82f9068a2dcc244806700b6136c02e80b113fa05444cf82c5035e0142005c0450a1e13bc288854300da0bec07280b7017a0c8417c80bb0062002a05dc76f03be1db2036c06d09de150c05d80b712b6123a05ec7a103be1eda05dc3170a1a144405d81df079e1e7a05dc50d0a220f3c3da40b78f3a077c3d9406d8f36077c3d8406780d6019c03684ef0a86016c05b40b9868a0bea05bc93b0911008e4ba85410c76008a04cc5070a8217244ba863b0b96147420c84eb15ea098414d827912f22c4c04c84ad09562af2019c50b0ade00ca055c0bd00b100b60168a4080fb24ac49683d7114101c605b849515c602da012c0030de60094560824b004a1d4403885330c020c145b0402395ea2b741b0829b049617742e4817705760af412f896900fa008a012c0250e8e000c37981830db9009600180250de5020e48c840d115901d630084e9149901be2918539082212e202bc05703be07843d740578f2e07743cc405197862732025c1eb033101262858170806f0d440898117013a0652016c36b00f100a61a48a4a800b00140148b0b05420a7c2dd808f17a2126c078837907960bec1b28a5d0e5e23cc47c8319120100a60028b0b05420a7c5ac4005800a0144121871b09ce09141c184b7008601240de40058052012c02882430256139c2c286390bc60f44002802d0336031c01b886b10d2000443981dd0d51012e028862f09ee2bbc27387150b0a0eda014c1530b76053412181890e3500160de81c50366015c00281b10592021c1618219026224ec2ea400580ae020c0d881b3000606b452e8005034a16144bb83b90052161c01b887310de0c8c43a402985920ee44bb8a5d0096021c0a6802900dd012e01b8074800b015c04181b1036606b452e81a3017201fc00280ff0b0e02ac16181150b32012c15b816f159e0f0447088b910ae059446e404b80fe1cbc5b88660800b06b40d881b30006020c02b81a30172297416182c9010e04c4002858512ed0016002807f0156123401b804b10ee21d4435886503c2169a05cc0b90156161c52e84990e5e1f042a240b989322bf202bc1b1035a24c411580b900ae02de0b7869a80af02e405b800d126206c40d981ad14ba) (ReplayFast.packedGroup 6 0x8404e849b00320e1423784a11636019405b81a7111900a6010849b000600a437a8035094e0134016403584960a6c32081a101ce09da014c021013a126c00c84a908de01940bc87d700a90086010869b019e02ea010c09d0d45007e0188385092e02fc0404019817a017406c800300322f3c001805d01b2021400cc019006a02f402e80d9003e00d400c802100ba105406c8029019a00da014c019007a02f402e8035004201fc20a80db09f203fc000840b005201ec027828d0872012a01bc0bd00ba000400180f7095e013c01b8b5680531fec442857f1149008602e80030cd202f406c80af166601240e04019817a017401a80ff01b2000c0868bc501b613d40148019087610fc2518b788033017406580d900420df400c40cb91ea23c419087fc8043102c08880cb10060084069411180021a8c012869b023e1a7a086c41500b902f602e80d9017900d602e89c901b2000c20a8034801b003405c40cd83222f8a013c397076500160028026816f00140664001800202da00dc01b016d04260028ae68143028405b4017800a005a083c133016d0416002818b016d040e09e80b68203001441740fd800a1b4a03dc00500f503ee5df80b681f300142fd40f7800a0aca07ac005152d03ce1d580b681e3001459340ef951a02da076c0050c6903ae1c780b681d314e405b40e58a6e02da071c525016d038629180b681bf001415740dd800a19f206dc62f016d03661e380b68193275405b40c7861e26ca062c929125e0c7c411405b80b602da05dc0050cf502c63e980b6813b2a0c05b408181760272002c0b70102297400283ca815b2a0405b409f82fa02da022ca01008902765928384808f00ac023408197a202dc2b6802b070900de08b8037126d017e02f86a280c301840408809064a2432040c3170636202a030c907100e0c7c482405f87da1a62013c331004e25b450a405d8a7e02da02dc49b15a6058a02cc099017e014c05f806e80ab11bc2d4403f849e1d144bc4027942a247c0a7400d882e282c0624005801a000c0028b2b013d00662f58172801b15b456a828100060014006853b09ea01fc06388ff02a6273c04e8058801b01542b6800115aa0a040018005081602b407f8157007e1b1451f8153009e017c4458061135a016417d888101d62044040835500b6003443788a70ffa221c47b88db16760474423805c801b000c05880c914d62cec0068019095e002406987f1004e1fb43ed81df0c05034e18d88a915622222058c7df063621c2056c56d15aa0a040018005010b031c03fc87500fe21bc1878871064216143ef407f86322f1443840558ada2b541408003000a126c5c480c706fa139c43a82fb030a21bc18c8870800b034c02a800301620a0400280550006034c058800115aa0d6c140813f0cde11bc03f8295144e194c4ef82c3043e134c30785b90b86021424a866a810b10c458282ed0ddd01fe02a800301a601fc0588ad506b619bc23780010cae04fc28e828102b2152c31f856b09a6087c226819f16ad01fe02a80d300fe0a0456a80010006195c1ad851d0b760b24162813f0cde087c14a854b08de176203fc05501a6000c0584055815e2e0c06c80850052013c1a78055001a128c03f80d3015a02dc56a81c0815b02b45ee40d9816e104452e40d38ada02da053c82103de1fa2038c80d0642243a011c071004614945df80a7012a2842053c0710036008a038c7ad00e211d401880a6819f000c00a8668804700c40118a050197032c012846b0e910336159815f0719032e2378024816b02641da4023816a1f4c05783c7000215b40018023093619ec012846b0de217143a64023804a02d42b680030fa602bc1e3800108de1d5c33d802304c21bd205ac0b5019611bc24d80a6819702d42358070817b0f3c0d5862e80df026403740bb898a02f405d822c818b0f5420440c187d21a5a05fc3350d2d02f619c869681770fec34b40b981de1a5a02dc06b00b5016601480dc800b000c002405780ae0162038c0710e9502de03886a0816b01c43a840b180e2182a055c0710789029e0388754813f01c437b4099872a1a5a046ca490d2d01be1f1869680c72b1c34b405f893a28fc362888b041e2d3202ec20313b901465508696800f08940464001800e000454683c700062bcc4aa80c708222c241b485230ab610544ef804100c60142000c06f151a10445ca85230ab6000402f834f009d00062918a8d08222c240378ac10ab6017420a83c7022e026403f84a30001017e02f8b4c80df01bc546852308222c2425383c7000619a417380a7013e19bc424853b0d9d029e001866904c2001c54683c700060b9c2088b09094e0eec34b85230b8e17b444b809f0d22212429d8678813f2a342088b0909b2277a037cac10cb1014623e805080bb0da40488b8b00b90006003852300de00040df4099882202140bd838880030004055409780020d1a044c0010df5021e000810c80db00040ae40678002027a02bc00102e901460008500809f00042a2404d892a05ac304404797a20e12022c49b0709005628580148063000452a402b80022512014c00116c1008e14d85c10b8624e42eb8add0c660af200ac0990045002e49f80018002005428785110056002c01882fb0bfe0c02005c0290002005428784ef09da143400580450409002e01480150016)) (q (ReplayFast.packedGroup 5 0xc3348001001201d40598646800300040578003165619a2000c0bb000a001c000867700060b9c14b803e8003000402880b9020e03c2003c02b000d0026002868a800f1a7c05d800700021a62003c005001203bc1dd80e10d16001c58781970cb1002600280ef07761a6c345839305de1a12002c00501c60022002c00f000a011c00080d901f6105c50584f900162844020899f0019002e023800f01b2282c009800b07120244008400b8026003c02380d900160ecc0758a0b00020d2c1a2852e8023003c02380b10136036400583b300461614000801313d20044062800307b2030c049815514160e2411c80f7034e043c03b831f06be1f9c3f587f70fea2af2009c047000603641be805a8023003c02380d90016000c0588417015205241ec8a0b00020014076803900621342007c01901b2011a005c4f7001303ec0234005801200040228009000a00c40008095009d00160058009006200040708933000a003c04c808d020a01b42288066801f00245e5800b801200c4000838500120004070800f001603cc17b8585010e015c04f81be801f0024018800101c224cc009400981be00442058009002e01ec07a810913860c4c351800f07da018c5d0806e801f0094487891913a60c6448440098022102c06f801d00121c542c2808b00860234007894900f6017c48c89090632243a004c01d0036002406f807b003e0084012401f8022102c02f801e804b01c448c40218006009a00fc06f0062008200ec0110816053c1b385a300b22d9200dc0e909ee0ecc008840b01be0094011807b0106245a008c07b01be006c34c80170742036409780c7011e104c00880b507720ed4068801f00522f9400e4029922624541eb889c803f04b45be401d815617c42c7801d063e243c4478b9f10f1007640687e5173e1f82008c017018e004400f401b81be1a6406c84170162007400f871500460bc200cc0190035009e1b28088804b0d9c5098c0100a5006e00d83b2803f1c54030401d81b227a401380a0803300641da801b89ee03a200cc017061e0042004c0e50011004601d80030036004417a8617003a01cc0688018803b03e4031401b82162be2008c01b0c2e0ebc0478345004603e408080110181006e30b8003075e2c740b1810b018201cc00cc023002301f4053831f0021005e064801b002d002601880088027001400f40119246249c1eb889e8013006406a80a50026004406b811900d601a44e589850136040c051802501b6038c0d384cb062a0a3c004807901fa23bc3fd886d11ce22941af8207003a00ba012c6810031008604b8384803302ec05680250042027424d80290eae) (ReplayFast.packedGroup 1 0xc43d680010d46000c3348005006602ea002c001000619a435d86af002a0372000c0ef0776)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16001 : (runProg 6 (evenMask 217) (s16001,get4 s16001 0) p16001).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h64 h76 h84 h91 h94 h100 h104 h107 h110 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4013 u12 12) u43 43) u76 76) u107 107)
  have u67 := (R (R (R (R Z4014 u12 12) u43 43) u76 76) u107 107)
  have u5 := (R (R (R (R Z4015 u12 12) u43 43) u76 76) u107 107)
  have u69 := (R (R (R (R Z4016 u12 12) u43 43) u76 76) u107 107)
  have u27 := (R (R (R (R (R Z4804 u12 12) u43 43) u76 76) u91 91) u107 107)
  have u36 := (R (R (R (R (R Z4840 u12 12) u43 43) u76 76) u100 100) u107 107)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s16001 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6844 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1141 7),(R Z2449 u107 107),Z3776⟩,⟨⟨(R u71 Z362 71),(R Z7168 u116 116),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1438 84),(R u117 Z2749 117),(R (R Z4837 u12 12) u76 76)⟩,⟨⟨Z653,(R (R Z7764 u28 28) u116 116),Z653,Z653⟩,(R Z1762 u100 100),(R (R u121 Z2964 121) u125 125),Z5416⟩,⟨Z869,(R u104 Z2072 104),Z3384,Z6058⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6881 u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1184,(R u121 Z2542 121),Z3861⟩,⟨⟨(R u65 Z422 65),(R Z7393 u116 116),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1582,(R u126 Z2815 126),(R (R (R (R Z4874 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u7 Z714 7),(R Z7813 u116 116),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u36 Z1828 36),(R u57 (R u27 Z3033 27) 57),Z5714⟩,⟨(R (R Z940 u3 3) u20 20),Z2136,Z3472,(R Z6394 u116 116)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R Z6899 u116 116),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,(R u84 Z1225 84),(R Z2612 u116 116),Z3886⟩,⟨⟨Z486,(R Z7578 u28 28),Z486,Z486⟩,Z1637,(R u117 Z2863 117),Z5011⟩,⟨Z758,Z1931,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R Z5796 u43 43) u107 107)⟩,⟨(R (R u84 Z1020 84) u116 116),(R u36 Z2256 36),Z3563,(R Z6554 u28 28)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z7059,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R Z1311 u28 28) u30 30),(R Z2662 u116 116),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R Z621 u5 5),(R Z7693 u28 28),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u65 Z1703 65),(R u57 Z2939 57),Z5298⟩,⟨(R Z809 u76 76),(R u7 Z1997 7),Z3322,Z5860⟩,⟨Z1088,Z2339,Z3644,Z6739⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6849,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u7 Z1149 7),(R Z2453 u107 107),Z3800⟩,⟨⟨(R u71 Z366 71),(R Z7250 u28 28),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1485,(R (R u117 Z2766 117) u125 125),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z7773,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R (R Z1791 u3 3) u43 43),(R u62 (R u57 Z2971 57) 62),(R (R Z5558 u43 43) u107 107)⟩,⟨(R Z888 u20 20),(R u104 (R Z2079 u100 100) 104),Z3390,Z6114⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6886,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1203 u20 20),(R u121 (R u117 Z2550 117) 121),Z3873⟩,⟨⟨(R u65 Z430 65),(R Z7446 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1594,Z2830,(R (R Z4887 u12 12) u76 76)⟩,⟨⟨(R u7 Z723 7),(R Z7832 u116 116),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u36 Z1838 36),(R (R Z3069 u91 91) u107 107),Z5738⟩,⟨(R u84 Z997 84),(R Z2161 u46 46),Z3498,Z6422⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6937,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1232,Z2623,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R Z490 u76 76),(R Z7591 u28 28),(R Z490 u76 76),(R Z490 u76 76)⟩,(R (R Z1658 u94 94) u128 128),Z2869,Z5045⟩,⟨(R Z783 u12 12),(R u104 Z1954 104),(R (R Z3232 u61 61) u64 64),(R (R Z5804 u43 43) u107 107)⟩,⟨Z1025,(R (R Z2289 u100 100) u107 107),Z3570,Z6602⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z7108 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1322,Z2668,(R (R (R (R Z4790 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨Z629,(R Z7737 u28 28),Z629,Z629⟩,(R u36 Z1723 36),(R u57 Z2947 57),Z5306⟩,⟨(R u1 Z823 1),(R u104 (R u71 Z2013 71) 104),Z3333,Z5872⟩,⟨Z1108,(R (R Z2346 u110 110) u125 125),Z3675,(R Z6777 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6855,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1165 71),(R u104 Z2485 104),Z3828⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z7263 u116 116),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,(R (R Z1498 u94 94) u125 125),(R (R u117 Z2771 117) u125 125),(R (R Z4865 u12 12) u76 76)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z7780 u116 116),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R (R (R Z1815 u67 67) u100 100) u107 107),(R u126 (R u121 Z2997 121) 126),Z5586⟩,⟨(R u84 Z894 84),Z2083,Z3424,Z6262⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6890,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1210,(R Z2581 u54 54),Z3877⟩,⟨⟨Z446,(R Z7472 u116 116),Z446,Z446⟩,(R Z1602 u91 91),(R u117 Z2852 117),(R (R Z4892 u12 12) u76 76)⟩,⟨(R u71 Z739 71),(R u117 Z1900 117),(R (R Z3093 u28 28) u64 64),(R (R Z5755 u43 43) u107 107)⟩,⟨(R u84 Z1002 84),Z2177,Z3505,Z6462⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6990 u116 116),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u121 Z1268 121),Z2652,(R (R Z4750 u12 12) u76 76)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R Z7596 u28 28),(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,(R u1 Z1672 1),(R (R (R Z2899 u40 40) u54 54) u64 64),Z5222⟩,⟨Z794,Z1969,Z3255,(R (R Z5809 u43 43) u107 107)⟩,⟨(R u117 Z1058 117),(R (R (R Z2293 u76 76) u100 100) u107 107),Z3589,(R Z6646 u116 116)⟩⟩,⟨⟨⟨Z334,(R Z7130 u28 28),Z334,Z334⟩,(R Z1339 u94 94),(R u36 Z2674 36),(R (R Z4797 u12 12) u76 76)⟩,⟨⟨Z641,(R Z7741 u28 28),Z641,Z641⟩,Z1743,(R u121 Z2952 121),(R (R Z5384 u43 43) u107 107)⟩,⟨(R u65 Z847 65),(R u71 Z2021 71),Z3351,(R Z5990 u28 28)⟩,⟨(R Z1124 u94 94),(R Z2427 u43 43),Z3725,(R Z6819 u28 28)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6865,Z35,Z35⟩,(R u71 Z1172 71),(R u57 Z2509 57),Z3854⟩,⟨⟨(R u1 Z396 1),(R Z7322 u28 28),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1557,(R u126 (R u117 Z2807 117) 126),(R (R (R (R Z4869 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨Z705,(R Z7794 u116 116),Z705,Z705⟩,(R u36 Z1821 36),(R u57 Z3020 57),Z5641⟩,⟨(R u84 Z904 84),(R u121 Z2119 121),Z3455,Z6358⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6894,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z1220 84),Z2605,Z3881⟩,⟨⟨Z472,(R Z7527 u28 28),Z472,Z472⟩,Z1614,Z2856,(R (R Z4901 u12 12) u76 76)⟩,⟨(R u71 Z746 71),(R u117 Z1911 117),(R (R Z3118 u116 116) u128 128),Z5768⟩,⟨(R u84 Z1010 84),(R Z2188 u110 110),Z3531,Z6497⟩⟩,⟨⟨⟨(R Z298 u69 69),Z7005,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1280 121),Z2658,(R (R (R (R Z4775 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨Z599,(R Z7641 u116 116),Z599,Z599⟩,(R u65 Z1695 65),(R u104 Z2907 104),(R (R Z5268 u43 43) u107 107)⟩,⟨Z804,(R u7 Z1992 7),(R (R Z3259 u125 125) u128 128),Z5826⟩,⟨Z1076,(R (R Z2318 u46 46) u61 61),Z3616,Z6713⟩⟩,⟨⟨⟨(R u7 Z339 7),Z7138,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R u27 Z1364 27) u28 28),(R u36 Z2683 36),(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R Z649 u69 69),(R Z7750 u28 28),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1757,(R u121 Z2957 121),Z5403⟩,⟨(R u65 Z854 65),(R u104 Z2059 104),Z3375,(R Z6022 u116 116)⟩,⟨(R u7 Z1132 7),Z2437,Z3756,Z6838⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6846 u28 28) u116 116),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1145 7),(R Z2450 u107 107),Z3778⟩,⟨⟨(R u71 Z363 71),(R Z7217 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1443 u76 76) u91 91),(R u117 Z2755 117),(R (R Z4849 u12 12) u76 76)⟩,⟨⟨Z654,(R (R Z7768 u28 28) u116 116),Z654,Z654⟩,Z1763,Z2965,Z5516⟩,⟨Z882,(R u104 Z2076 104),Z3385,(R Z6062 u28 28)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6883 u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1196,(R u121 (R u117 Z2544 117) 121),Z3864⟩,⟨⟨(R u65 Z424 65),(R Z7413 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1583,(R u126 Z2816 126),(R (R (R (R Z4875 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u7 Z716 7),(R Z7821 u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u36 Z1832 36),(R u121 Z3045 121),Z5715⟩,⟨(R u84 Z947 84),Z2151,Z3489,(R Z6409 u28 28)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),Z6900,(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,(R u84 Z1226 84),Z2613,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R Z487 u76 76),(R Z7588 u28 28),(R Z487 u76 76),(R Z487 u76 76)⟩,(R (R Z1654 u94 94) u128 128),(R u117 Z2864 117),(R (R Z5023 u43 43) u107 107)⟩,⟨Z774,(R (R (R Z1950 u40 40) u46 46) u54 54),(R u126 Z3204 126),(R (R Z5799 u43 43) u107 107)⟩,⟨(R (R u84 Z1021 84) u116 116),(R u36 Z2259 36),Z3564,(R (R Z6562 u28 28) u116 116)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z7073,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1314 u28 28) u30 30),(R Z2663 u116 116),(R (R Z4783 u12 12) u76 76)⟩,⟨⟨(R Z625 u5 5),Z7701,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1706,(R u57 Z2940 57),Z5300⟩,⟨(R Z810 u76 76),(R u104 (R u71 Z2007 71) 104),Z3323,Z5861⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z2342 u110 110) u125 125),Z3645,(R Z6746 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6852,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1158 71),Z2454,Z3823⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z7253 u28 28),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,Z1487,(R (R u117 Z2767 117) u125 125),(R (R (R (R Z4859 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨Z679,(R Z7774 u116 116),Z679,Z679⟩,Z1803,(R u62 (R u57 Z2972 57) 62),Z5575⟩,⟨Z889,(R u104 Z2080 104),Z3413,Z6126⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6887,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1205 u20 20),(R u121 (R u117 Z2551 117) 121),Z3874⟩,⟨⟨(R u65 Z431 65),Z7458,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1595,Z2842,(R (R Z4888 u12 12) u76 76)⟩,⟨⟨(R u7 Z725 7),(R Z7838 u116 116),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1894 u5 5) u53 53),Z3071,Z5740⟩,⟨(R u84 Z998 84),Z2164,Z3500,(R Z6442 u116 116)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z6957 u116 116),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u57 (R u27 Z1239 27) 57),Z2632,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z491,(R Z7593 u28 28),Z491,Z491⟩,Z1659,Z2876,Z5048⟩,⟨(R Z784 u12 12),(R u104 Z1962 104),(R (R Z3233 u61 61) u64 64),(R (R Z5805 u43 43) u107 107)⟩,⟨(R (R Z1046 u5 5) u53 53),(R (R (R Z2290 u76 76) u100 100) u107 107),Z3574,Z6614⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z7118 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1328,(R u36 Z2669 36),(R (R Z4793 u12 12) u76 76)⟩,⟨⟨Z631,(R Z7738 u28 28),Z631,Z631⟩,(R u36 Z1724 36),(R (R u57 Z2948 57) u61 61),Z5310⟩,⟨(R u65 Z840 65),(R u71 Z2016 71),Z3335,Z5954⟩,⟨Z1109,Z2401,Z3710,(R Z6791 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6856,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1167 71),(R u104 Z2489 104),Z3829⟩,⟨⟨Z387,(R Z7276 u116 116),Z387,Z387⟩,(R Z1499 u125 125),(R u126 (R u117 Z2800 117) 126),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z7783,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R (R (R Z1816 u67 67) u100 100) u107 107),(R u126 (R u121 Z2998 121) 126),(R (R Z5619 u43 43) u107 107)⟩,⟨(R u84 Z901 84),(R u57 Z2089 57),Z3425,(R Z6286 u116 116)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6891 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z1213 84),(R Z2582 u54 54),Z3878⟩,⟨⟨Z459,(R Z7491 u28 28),Z459,Z459⟩,(R Z1604 u91 91),(R u117 Z2853 117),(R (R Z4893 u12 12) u76 76)⟩,⟨(R u71 Z740 71),(R u117 Z1903 117),(R (R Z3094 u28 28) u64 64),(R (R Z5756 u43 43) u107 107)⟩,⟨(R u84 Z1004 84),(R Z2183 u110 110),Z3506,Z6466⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z6992 u28 28),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u121 Z1270 121),Z2655,(R (R Z4768 u12 12) u76 76)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z7603 u116 116),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,(R u65 Z1689 65),(R (R Z2900 u54 54) u64 64),Z5234⟩,⟨Z798,(R Z1975 u110 110),Z3256,(R (R Z5810 u43 43) u107 107)⟩,⟨(R u117 Z1064 117),(R (R Z2294 u76 76) u100 100),Z3591,Z6650⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z7133 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1340 u94 94),Z2677,(R (R Z4798 u12 12) u76 76)⟩,⟨⟨Z644,(R Z7744 u28 28),Z644,Z644⟩,Z1746,(R u121 Z2953 121),(R (R Z5385 u43 43) u107 107)⟩,⟨(R u65 Z849 65),(R u71 Z2022 71),Z3353,Z5998⟩,⟨(R Z1126 u94 94),Z2429,Z3735,(R Z6827 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6867 u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1174 71),(R u57 Z2515 57),Z3858⟩,⟨⟨(R u65 Z415 65),(R Z7354 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u27 Z1560 27),(R u126 Z2809 126),(R (R (R (R Z4870 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u7 Z707 7),(R Z7796 u116 116),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u36 Z1822 36),(R u57 (R u27 Z3022 27) 57),Z5646⟩,⟨(R u84 Z905 84),(R u121 Z2126 121),Z3469,Z6370⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6895,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z1221 84),(R Z2607 u116 116),Z3882⟩,⟨⟨Z476,Z7535,Z476,Z476⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2859,(R (R Z4902 u12 12) u76 76)⟩,⟨(R u71 Z748 71),(R u117 Z1914 117),(R (R Z3119 u116 116) u128 128),Z5774⟩,⟨(R u84 Z1013 84),Z2242,Z3545,Z6506⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z7007 u116 116),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1282 u91 91),Z2659,(R (R Z4776 u12 12) u76 76)⟩,⟨⟨Z609,(R Z7644 u28 28),Z609,Z609⟩,(R u65 Z1698 65),(R u104 Z2914 104),(R (R Z5279 u43 43) u107 107)⟩,⟨(R Z805 u76 76),(R u7 Z1993 7),(R (R Z3260 u125 125) u128 128),Z5835⟩,⟨Z1077,Z2332,Z3617,(R Z6721 u28 28)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z7143 u116 116),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1431 84),(R Z2688 u20 20),(R (R (R (R Z4829 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R Z650 u69 69),(R (R Z7752 u28 28) u116 116),(R Z650 u69 69),(R Z650 u69 69)⟩,(R Z1759 u100 100),(R u121 Z2961 121),Z5405⟩,⟨(R u65 Z856 65),(R u104 Z2064 104),Z3376,Z6030⟩,⟨(R u7 Z1135 7),Z2441,Z3757,(R Z6839 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6847 u28 28),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u7 Z1146 7),Z2451,Z3780⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z7248 u28 28),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,Z1447,(R u117 Z2757 117),(R (R (R (R Z4850 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨Z657,Z7769,Z657,Z657⟩,(R Z1764 u100 100),(R u62 (R u57 Z2966 57) 62),Z5519⟩,⟨(R Z885 u20 20),(R u104 (R Z2077 u100 100) 104),Z3386,Z6074⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6884,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1197,(R u121 Z2547 121),Z3866⟩,⟨⟨(R u65 Z427 65),(R Z7444 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1588,(R u126 Z2818 126),(R (R Z4878 u12 12) u76 76)⟩,⟨⟨(R u7 Z720 7),(R Z7828 u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u36 Z1833 36),(R u121 Z3046 121),Z5716⟩,⟨(R u84 Z950 84),(R Z2157 u46 46),Z3491,(R Z6410 u28 28)⟩⟩,⟨⟨⟨Z247,Z6923,Z247,Z247⟩,(R u84 Z1227 84),Z2619,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R Z488 u76 76),(R Z7589 u28 28),(R Z488 u76 76),(R Z488 u76 76)⟩,(R (R Z1655 u94 94) u128 128),(R u117 Z2865 117),Z5042⟩,⟨(R Z779 u12 12),(R u104 Z1951 104),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R Z5800 u43 43) u107 107)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z2265 u12 12) u43 43),Z3566,Z6589⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7085 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1316,(R Z2664 u116 116),(R (R Z4786 u12 12) u76 76)⟩,⟨⟨Z626,(R Z7703 u116 116),Z626,Z626⟩,Z1712,(R u57 Z2945 57),Z5301⟩,⟨(R u1 Z814 1),(R u104 (R u71 Z2010 71) 104),Z3326,Z5862⟩,⟨Z1103,(R (R Z2344 u110 110) u125 125),Z3651,Z6755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6853,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1161 71),Z2461,Z3825⟩,⟨⟨(R u71 Z368 71),(R (R Z7255 u28 28) u116 116),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1495 u94 94) u125 125),(R (R u117 Z2769 117) u125 125),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨Z683,Z7778,Z683,Z683⟩,(R (R (R Z1813 u67 67) u100 100) u107 107),(R u126 (R u121 Z2992 121) 126),Z5580⟩,⟨(R u84 Z891 84),(R u104 (R Z2081 u100 100) 104),Z3415,Z6138⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6888,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1207 u20 20),Z2560,Z3875⟩,⟨⟨Z436,(R Z7459 u116 116),Z436,Z436⟩,(R Z1600 u91 91),Z2843,(R (R Z4889 u12 12) u76 76)⟩,⟨⟨(R u71 Z733 71),(R Z7849 u116 116),(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1895 u5 5) u53 53),Z3079,Z5741⟩,⟨(R u84 Z999 84),Z2166,Z3501,Z6446⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z6961 u28 28),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 Z1245 57),Z2635,(R (R Z4748 u12 12) u76 76)⟩,⟨⟨(R Z492 u76 76),(R Z7594 u28 28),(R Z492 u76 76),(R Z492 u76 76)⟩,(R u1 Z1663 1),Z2878,Z5050⟩,⟨Z787,(R u104 Z1963 104),(R (R Z3234 u61 61) u64 64),(R (R Z5806 u43 43) u107 107)⟩,⟨(R (R Z1049 u5 5) u53 53),(R (R Z2291 u76 76) u107 107),Z3575,(R Z6622 u116 116)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z7128 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1336 u94 94),Z2671,(R (R Z4794 u12 12) u76 76)⟩,⟨⟨Z632,(R (R Z7739 u28 28) u116 116),Z632,Z632⟩,(R u36 Z1726 36),(R u121 Z2949 121),Z5311⟩,⟨(R u65 Z843 65),(R u71 Z2018 71),Z3339,Z5974⟩,⟨Z1114,Z2404,Z3713,(R Z6796 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6859,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1169 71),(R u104 Z2498 104),Z3830⟩,⟨⟨(R u1 Z389 1),(R Z7288 u116 116),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1553,(R u126 (R u117 Z2803 117) 126),(R (R Z4867 u12 12) u76 76)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z7791,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R (R Z1817 u67 67) u107 107),Z3018,(R (R Z5624 u43 43) u107 107)⟩,⟨(R u84 Z902 84),(R u121 Z2115 121),Z3427,Z6318⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6892,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1217,(R Z2585 u54 54),Z3879⟩,⟨⟨(R Z461 u12 12),(R Z7510 u116 116),(R Z461 u12 12),(R Z461 u12 12)⟩,(R Z1605 u91 91),(R u117 Z2854 117),(R (R Z4895 u12 12) u76 76)⟩,⟨(R u71 Z742 71),(R u117 Z1905 117),(R (R Z3097 u28 28) u64 64),(R (R Z5758 u43 43) u107 107)⟩,⟨(R u84 Z1007 84),(R Z2185 u110 110),Z3517,Z6478⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z6993 u28 28),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1271 121),Z2656,(R (R Z4770 u12 12) u76 76)⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R Z7616 u116 116),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,(R u65 Z1692 65),(R (R (R Z2902 u40 40) u54 54) u64 64),Z5246⟩,⟨Z799,Z1977,Z3257,(R (R Z5814 u43 43) u107 107)⟩,⟨(R u117 Z1067 117),Z2295,Z3613,(R Z6694 u116 116)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z7135 u28 28) u116 116),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u27 Z1358 27),(R u36 Z2678 36),(R (R Z4813 u12 12) u76 76)⟩,⟨⟨(R Z646 u69 69),(R (R Z7746 u28 28) u116 116),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1755,(R u121 Z2955 121),(R (R Z5387 u43 43) u107 107)⟩,⟨(R u65 Z851 65),(R u71 Z2023 71),Z3355,Z6002⟩,⟨(R Z1128 u94 94),Z2430,Z3752,Z6830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6872 u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1175 71),(R u121 Z2535 121),Z3859⟩,⟨⟨(R u65 Z418 65),Z7366,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u27 Z1566 27),(R u126 Z2812 126),(R (R (R (R Z4871 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u7 Z710 7),Z7799,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u36 Z1826 36),(R u57 Z3029 57),Z5652⟩,⟨Z915,(R u121 Z2128 121),Z3470,Z6374⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6897,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1222,(R Z2608 u116 116),Z3883⟩,⟨⟨Z483,(R Z7537 u116 116),Z483,Z483⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2860,Z4932⟩,⟨(R u71 Z749 71),(R Z1919 u69 69),(R Z3120 u128 128),Z5777⟩,⟨(R (R u84 Z1018 84) u116 116),(R u36 Z2253 36),Z3546,(R Z6538 u28 28)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z7014 u116 116),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1288,(R Z2660 u116 116),(R (R Z4777 u12 12) u76 76)⟩,⟨⟨Z615,(R Z7648 u28 28),Z615,Z615⟩,(R u65 Z1700 65),(R u104 Z2920 104),(R (R Z5280 u43 43) u107 107)⟩,⟨(R Z806 u76 76),(R u7 Z1995 7),(R (R Z3261 u125 125) u128 128),Z5854⟩,⟨Z1079,Z2334,Z3619,(R Z6729 u116 116)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z7150 u116 116),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1433,(R u117 Z2746 117),(R (R Z4835 u12 12) u76 76)⟩,⟨⟨(R Z651 u69 69),(R Z7753 u28 28),(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1760 u100 100),(R u121 Z2962 121),Z5409⟩,⟨Z859,(R u104 Z2070 104),Z3378,Z6046⟩,⟨(R u7 Z1137 7),Z2443,Z3759,(R Z6840 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z6848,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1148 7),(R Z2452 u107 107),Z3787⟩,⟨⟨(R u71 Z365 71),(R Z7249 u28 28),(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1470 u30 30) u61 61),(R u117 Z2761 117),(R (R Z4853 u12 12) u76 76)⟩,⟨⟨Z663,Z7772,Z663,Z663⟩,Z1765,(R u62 (R u57 Z2970 57) 62),(R (R Z5553 u43 43) u107 107)⟩,⟨(R Z887 u20 20),(R u104 (R Z2078 u100 100) 104),Z3388,(R Z6094 u116 116)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6885,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1202,(R u121 Z2548 121),Z3868⟩,⟨⟨(R u65 Z428 65),(R Z7445 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1589,Z2825,(R (R Z4884 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z7830 u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u36 Z1834 36),(R u121 Z3055 121),Z5737⟩,⟨(R (R Z969 u67 67) u91 91),(R Z2159 u46 46),Z3495,Z6418⟩⟩,⟨⟨⟨Z267,(R Z6936 u28 28),Z267,Z267⟩,Z1228,Z2620,(R (R (R (R Z4742 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R Z489 u76 76),(R Z7590 u28 28),(R Z489 u76 76),(R Z489 u76 76)⟩,(R (R Z1656 u94 94) u128 128),(R u117 Z2866 117),Z5044⟩,⟨(R Z780 u12 12),(R u104 Z1953 104),Z3211,(R (R Z5802 u43 43) u107 107)⟩,⟨Z1024,Z2280,Z3569,(R Z6593 u116 116)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7097 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1317,Z2667,(R (R Z4789 u12 12) u76 76)⟩,⟨⟨Z628,(R Z7734 u28 28),Z628,Z628⟩,Z1718,(R u57 Z2946 57),Z5304⟩,⟨(R u1 Z817 1),(R u104 (R u71 Z2012 71) 104),Z3331,Z5866⟩,⟨Z1105,(R (R Z2345 u110 110) u125 125),Z3663,(R Z6762 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6854 u116 116),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1163 71),(R (R (R Z2478 u40 40) u46 46) u64 64),Z3827⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z7258,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,(R (R Z1496 u94 94) u125 125),(R (R u117 Z2770 117) u125 125),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R Z700 u110 110),Z7779,(R Z700 u110 110),(R Z700 u110 110)⟩,(R (R Z1814 u67 67) u100 100),(R u126 (R u121 Z2996 121) 126),Z5584⟩,⟨(R u84 Z892 84),(R u104 (R Z2082 u100 100) 104),Z3422,(R Z6162 u116 116)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6889,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z1209 84),Z2576,Z3876⟩,⟨⟨Z440,(R Z7466 u116 116),Z440,Z440⟩,(R Z1601 u91 91),(R Z2848 u53 53),(R (R Z4891 u12 12) u76 76)⟩,⟨⟨(R u71 Z736 71),(R Z7851 u116 116),(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1897 u5 5) u53 53),(R Z3092 u64 64),(R (R Z5754 u43 43) u107 107)⟩,⟨(R u84 Z1001 84),Z2171,Z3503,Z6450⟩⟩,⟨⟨⟨Z293,(R Z6980 u116 116),Z293,Z293⟩,(R u57 (R u27 Z1248 27) 57),Z2651,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),(R (R Z7595 u28 28) u116 116),(R (R (R Z515 u3 3) u12 12) u43 43),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,(R u1 Z1666 1),Z2885,Z5054⟩,⟨Z788,(R u104 Z1966 104),Z3254,(R (R Z5808 u43 43) u107 107)⟩,⟨(R u117 Z1053 117),(R (R (R Z2292 u76 76) u100 100) u107 107),Z3579,Z6638⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z7129 u28 28),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R Z1337 u94 94),(R u36 Z2672 36),(R (R Z4796 u12 12) u76 76)⟩,⟨⟨Z635,(R Z7740 u28 28),Z635,Z635⟩,Z1729,(R u121 Z2951 121),(R (R Z5373 u43 43) u107 107)⟩,⟨(R u65 Z845 65),(R u71 Z2019 71),Z3341,Z5982⟩,⟨Z1118,(R Z2423 u43 43),Z3715,(R Z6808 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6861 u116 116),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u71 Z1171 71),(R (R Z2503 u110 110) u128 128),Z3833⟩,⟨⟨(R u1 Z392 1),Z7298,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u27 Z1554 27),(R u126 (R u117 Z2806 117) 126),(R (R (R (R Z4868 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z7792 u116 116),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u36 Z1820 36),(R u57 Z3019 57),Z5640⟩,⟨(R u84 Z903 84),(R u121 Z2117 121),Z3443,Z6354⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6893,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z1219 84),(R Z2586 u54 54),Z3880⟩,⟨⟨(R Z462 u12 12),(R Z7520 u116 116),(R Z462 u12 12),(R Z462 u12 12)⟩,Z1606,(R u117 Z2855 117),(R (R Z4897 u12 12) u76 76)⟩,⟨(R u71 Z745 71),(R u117 Z1909 117),Z3107,(R (R Z5759 u43 43) u107 107)⟩,⟨(R u84 Z1008 84),(R Z2187 u110 110),Z3519,(R Z6486 u116 116)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z6997 u28 28),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u121 Z1279 121),Z2657,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R Z7628 u116 116),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,(R u65 Z1694 65),(R (R (R Z2904 u40 40) u54 54) u64 64),Z5258⟩,⟨Z800,(R u7 Z1990 7),(R (R Z3258 u125 125) u128 128),(R (R Z5815 u43 43) u107 107)⟩,⟨(R Z1070 u69 69),Z2310,Z3615,(R Z6709 u116 116)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z7136 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R u27 Z1363 27) u28 28),(R u36 Z2680 36),(R (R (R (R Z4817 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R Z647 u69 69),(R Z7747 u28 28),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1756,(R u121 Z2956 121),(R (R Z5388 u43 43) u107 107)⟩,⟨(R u65 Z853 65),(R u104 Z2058 104),Z3373,Z6014⟩,⟨Z1129,Z2431,Z3754,(R Z6837 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6879 u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1182,(R u121 (R u117 Z2538 117) 121),Z3860⟩,⟨⟨(R u65 Z421 65),(R Z7381 u116 116),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1581,(R u126 Z2813 126),(R (R (R (R Z4873 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u7 Z713 7),(R Z7801 u116 116),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u36 Z1827 36),(R u57 (R u27 Z3031 27) 57),Z5712⟩,⟨Z917,(R Z2131 u107 107),Z3471,Z6386⟩⟩,⟨⟨⟨Z141,Z6898,Z141,Z141⟩,Z1223,(R Z2610 u116 116),Z3884⟩,⟨⟨Z485,(R Z7568 u28 28),Z485,Z485⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u117 Z2862 117),Z4947⟩,⟨(R u71 Z751 71),Z1924,(R (R Z3123 u116 116) u128 128),Z5780⟩,⟨(R (R u84 Z1019 84) u116 116),Z2254,Z3547,(R Z6542 u28 28)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z7020 u116 116),(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1310 u28 28) u30 30),(R Z2661 u116 116),(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R Z620 u5 5),(R Z7658 u116 116),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u65 Z1701 65),(R (R Z2926 u116 116) u128 128),(R (R Z5283 u43 43) u107 107)⟩,⟨(R Z807 u76 76),(R u7 Z1996 7),Z3319,Z5855⟩,⟨Z1082,Z2336,Z3620,(R Z6738 u28 28)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z7156 u116 116),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u84 Z1435 84),(R u117 Z2748 117),(R (R Z4836 u12 12) u76 76)⟩,⟨⟨Z652,(R Z7763 u28 28),Z652,Z652⟩,(R Z1761 u100 100),(R u121 Z2963 121),Z5411⟩,⟨Z864,(R u104 Z2071 104),Z3382,Z6054⟩,⟨(R u7 Z1139 7),(R Z2448 u107 107),Z3763,(R Z6841 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16001 ok16001)
