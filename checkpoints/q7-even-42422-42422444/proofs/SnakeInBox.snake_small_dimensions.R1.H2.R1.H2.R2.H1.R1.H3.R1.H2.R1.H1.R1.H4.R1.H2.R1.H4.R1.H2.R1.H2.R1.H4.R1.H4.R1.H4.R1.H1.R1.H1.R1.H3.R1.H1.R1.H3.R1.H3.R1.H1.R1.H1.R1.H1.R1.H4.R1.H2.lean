import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s31037 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864793387331960843) (lf 90117) (lf 90117)) (node (lf 12282290339) (lf 9150593966940080570422) (lf 12282290339) (lf 12282290339)) (node (lf 13490495625) (lf 1130507971080994852) (lf 13490495625) (lf 13490495625)) (lf 16175194349)) (node (node (lf 80999653353768227677749252) (lf 7822284261949826400280) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 126457259802696) (lf 1450033) (lf 1450033)) (node (lf 16175079625) (lf 1130525565012131902) (lf 16175079625) (lf 16175079625)) (lf 2056411)) (node (node (lf 14295474329) (lf 119857237147676) (lf 14295474329) (lf 14295474329)) (node (lf 12953526455) (lf 136354475212896) (lf 12953526455) (lf 12953526455)) (node (lf 1126021967331868826) (lf 8781559983183671934988) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3227943)) (node (node (lf 2214846491) (lf 8412553066105004310580) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 1130512367516958732) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 1071953475720118320) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408225))) (node (node (node (lf 1597575) (lf 1026937272333533268) (lf 1597575) (lf 1597575)) (node (lf 1515685) (lf 9150539925943575281722) (lf 1515685) (lf 1515685)) (node (lf 129207314768067) (lf 1103486373450989606) (lf 129207314768067) (lf 129207314768067)) (lf 974899)) (node (node (lf 385035) (lf 9150539907251877609496) (lf 385035) (lf 385035)) (node (lf 16174817457) (lf 9150621000632472748108) (lf 16174817457) (lf 16174817457)) (node (lf 1728707) (lf 1103503967784779846) (lf 1728707) (lf 1728707)) (lf 3187075)) (node (node (lf 10256524826167014998022) (lf 8633886968994110799916) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 172627486793778) (lf 137999850315814) (lf 172627486793778) (lf 172627486793778)) (node (lf 1843297) (lf 999881586957287446) (lf 1843297) (lf 1843297)) (lf 3424567)) (node (node (lf 999903581552459926) (lf 112162266251316) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 112713432342723) (lf 134702523662358) (lf 112713432342723) (lf 112713432342723)) (node (lf 2040049) (lf 891820484265033796) (lf 2040049) (lf 2040049)) (lf 3457393))) (node (node (node (lf 1155205) (lf 15435874315) (lf 1155205) (lf 1155205)) (node (lf 128654538801314) (lf 9150503900445091135552) (lf 128654538801314) (lf 128654538801314)) (node (lf 15906480325) (lf 1103489672657010736) (lf 15906480325) (lf 15906480325)) (lf 1859795)) (node (node (lf 1187857) (lf 128653061865496) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 8634103163766457532500) (lf 12550824083) (lf 12550824083)) (node (lf 14966907031) (lf 101164196823048) (lf 14966907031) (lf 14966907031)) (lf 3178765)) (node (node (lf 101715094462601) (lf 9150485875051465343020) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115691405487) (lf 1130494775062216712) (lf 106115691405487) (lf 106115691405487)) (node (lf 15772475619) (lf 122052099637280) (lf 15772475619) (lf 15772475619)) (lf 3342661)) (node (node (lf 12013838499) (lf 9150593965840568942644) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167501956) (lf 1130507970409906202) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 15906726117) (lf 3416479))) (node (node (node (lf 9739988966106397196292) (lf 9150359763266782461976) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719399) (lf 8633995070778330677320) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 138001998348358) (lf 14966972619) (lf 14966972619)) (lf 7986798647)) (node (node (lf 1269907) (lf 100066027552796) (lf 1269907) (lf 1269907)) (node (lf 65425170161687) (lf 125358956118106) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526963769369) (lf 675616915825278988) (lf 66526963769369) (lf 66526963769369)) (lf 3195163)) (node (node (lf 120409073901723) (lf 9150611975841031946284) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926222913568) (lf 1103512759717183496) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 999900283486847014) (lf 1892455) (lf 1892455)) (lf 3391829)) (node (node (lf 125905692565667) (lf 8043681236124437119030) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486430125394151096454) (lf 134703328296992) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 61030076833871) (lf 918828887084204043)))) (node (node (node (node (lf 286731) (lf 12885426183) (lf 286731) (lf 286731)) (node (lf 8486322024707295297670) (lf 125356540198966) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 1103492970386636836) (lf 58829979623499) (lf 58829979623499)) (lf 16175194289)) (node (node (lf 112710479126669) (lf 8265042148516679974936) (lf 112710479126669) (lf 112710479126669)) (node (lf 11216124826914795126800) (lf 136352864600136) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1008919579920498832) (lf 1130512371275055172) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 2056429)) (node (node (lf 12147990661) (lf 8634103132980131954716) (lf 12147990661) (lf 12147990661)) (node (lf 136901614297241) (lf 128658162139236) (lf 136901614297241) (lf 136901614297241)) (node (lf 12913153249393756454942) (lf 1071939182068498454) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3375405)) (node (node (lf 2080595991) (lf 9150449850652492824628) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 134699570364428) (lf 14161633475) (lf 14161633475)) (node (lf 1892581) (lf 1071961177267748926) (lf 1892581) (lf 1892581)) (lf 3424613))) (node (node (node (lf 873787397950718084) (lf 14227767307) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1450121) (lf 8634085135074296856634) (lf 1450121) (lf 1450121)) (node (lf 1053962173263995074) (lf 1103490771497566246) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 13651122103079349665842)) (node (node (lf 81605370723245044590002182) (lf 119856968712216) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 9150666036628746534988) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 138002265997386) (lf 1744981) (lf 1744981)) (lf 3318163)) (node (node (lf 10671562903) (lf 8043600165833586163756) (lf 10671562903) (lf 10671562903)) (node (lf 105015911276699) (lf 138003608412254) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520556769312) (lf 90165859352608) (lf 193520556769312) (lf 193520556769312)) (lf 3473723)) (node (node (lf 53330676293661) (lf 8486457135990288580660) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182403) (lf 1103489670912180246) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076801099) (lf 1071967769371279434) (lf 61030076801099) (lf 61030076801099)) (lf 3252619))) (node (node (node (lf 1613957) (lf 16107044875) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 119859653066816) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1103492971191943216) (lf 1695823) (lf 1695823)) (lf 2007157)) (node (node (lf 2214731785) (lf 8633850931400998748188) (lf 2214731785) (lf 2214731785)) (node (lf 169332575739954) (lf 8634112170965712289876) (lf 169332575739954) (lf 169332575739954)) (node (lf 135254830104726) (lf 747672310840082440) (lf 135254830104726) (lf 135254830104726)) (lf 3293453)) (node (node (lf 50029859676187) (lf 112161729380396) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015911309487) (lf 138001058430984) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772442787) (lf 101166076330020) (lf 15772442787) (lf 15772442787)) (lf 3260743)) (node (node (lf 15235080355) (lf 9150611980239078457396) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 137999044771866) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175177933) (lf 3539325))) (node (node (node (lf 9740205143287027277830) (lf 8043591147639215128600) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7449468967) (lf 8412670170690432434248) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 138003608961118) (lf 16040845519) (lf 16040845519)) (lf 16577781943)) (node (node (lf 12013723795) (lf 102265050841116) (lf 12013723795) (lf 12013723795)) (node (lf 135802505339063) (lf 131956025983066) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794139) (lf 909804095509102604) (lf 1794139) (lf 1794139)) (lf 3490077)) (node (node (lf 981886983952629915) (lf 128654404042796) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115624272048) (lf 76973665943564) (lf 106115624272048) (lf 106115624272048)) (node (lf 13208400242012121219110) (lf 8781505954281794551846) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539285)) (node (node (lf 15369347237) (lf 109963377180726) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964745) (lf 138002265882656) (lf 48933166964745) (lf 48933166964745)) (lf 131407411994799) (lf 819754097288069172)))) (node (node (node (node (lf 548899) (lf 1026930675263766600) (lf 548899) (lf 548899)) (node (lf 12416589991) (lf 131953610063926) (lf 12416589991) (lf 12416589991)) (node (lf 113813212455107) (lf 1130525563267301412) (lf 113813212455107) (lf 113813212455107)) (lf 17248952497)) (node (node (lf 112711552835717) (lf 9150485864056349065240) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953460911) (lf 9150566957436944203852) (lf 12953460911) (lf 12953460911)) (node (lf 1080987069563076752) (lf 138001863344196) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 140754267570412)) (node (node (lf 810733705035399300) (lf 126454307012636) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12416622745) (lf 9150639029324633423974) (lf 12416622745) (lf 12416622745)) (node (lf 15101321435) (lf 855785094336987158) (lf 15101321435) (lf 15101321435)) (lf 3211569)) (node (node (lf 6375596055) (lf 8265042163909842763828) (lf 6375596055) (lf 6375596055)) (node (lf 55530505150531) (lf 1130534357749841932) (lf 55530505150531) (lf 55530505150531)) (node (lf 2040039) (lf 111063023157322) (lf 2040039) (lf 2040039)) (lf 3408231))) (node (node (node (lf 4630585349) (lf 1053965467167572064) (lf 4630585349) (lf 4630585349)) (node (lf 15772016813) (lf 126456320278586) (lf 15772016813) (lf 15772016813)) (node (lf 182524098199620) (lf 134701315194918) (lf 182524098199620) (lf 182524098199620)) (lf 2007219)) (node (node (lf 1695889) (lf 8855446045267516456984) (lf 1695889) (lf 1695889)) (node (lf 12282405043) (lf 9150566961834990714964) (lf 12282405043) (lf 12282405043)) (node (lf 1531287650685304900) (lf 134706147213400) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3514795)) (node (node (lf 6715326495144419672198) (lf 102266124582956) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564735) (lf 1130485978969063432) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 107764488110112) (lf 6913040483) (lf 6913040483)) (lf 3350935)) (node (node (lf 87046200935750735069642768) (lf 8412697181293080428596) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377247941) (lf 137998776336406) (lf 125908377247941) (lf 125908377247941)) (lf 199018786078794) (lf 3449251))) (node (node (node (lf 188423) (lf 7379400274593406222360) (lf 188423) (lf 188423)) (node (lf 164929764360204) (lf 9150611986836148224064) (lf 164929764360204) (lf 164929764360204)) (node (lf 6375989319) (lf 1103503966308384816) (lf 6375989319) (lf 6375989319)) (lf 958517)) (node (node (lf 11879456909) (lf 8412526031313100505116) (lf 11879456909) (lf 11879456909)) (node (lf 12416622757) (lf 128657088397396) (lf 12416622757) (lf 12416622757)) (node (lf 53332287332425) (lf 101164197281800) (lf 53332287332425) (lf 53332287332425)) (lf 3244303)) (node (node (lf 85231410240267290920763402) (lf 116559775957036) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144299327646) (lf 1130511267736879112) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1603345245797105732) (lf 891802892078989348) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3424585)) (node (node (lf 55528894341157) (lf 128654940913716) (lf 55528894341157) (lf 55528894341157)) (node (lf 113812943986883) (lf 134701314785312) (lf 113812943986883) (lf 113812943986883)) (lf 15906480301) (lf 1116976279532273688))) (node (node (node (lf 10268844169) (lf 7084369463003828371480) (lf 10268844169) (lf 10268844169)) (node (lf 12819243183) (lf 119860189937736) (lf 12819243183) (lf 12819243183)) (node (lf 15101190345) (lf 1130511271360757822) (lf 15101190345) (lf 15101190345)) (lf 206716307161204)) (node (node (lf 10537345171) (lf 8043681221830785957916) (lf 10537345171) (lf 10537345171)) (node (lf 9076653869361651925142) (lf 9150612004428334268512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224275530) (lf 7453277316283856453644) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244321)) (node (node (lf 18143888236557) (lf 7379517383576880857140) (lf 18143888236557) (lf 18143888236557)) (node (lf 140750441873584) (lf 1103473177566429196) (lf 140750441873584) (lf 140750441873584)) (node (lf 16040911047) (lf 882806693846089776) (lf 16040911047) (lf 16040911047)) (lf 3359067)) (node (node (lf 125905692565637) (lf 8265096208204882935862) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512069) (lf 138004682096672) (lf 13490512069) (lf 13490512069)) (lf 1080995317913600174) (lf 1008905281637974068)))) (node (node (node (node (lf 1335429) (lf 1053954470104891403) (lf 1335429) (lf 1335429)) (node (lf 1368201) (lf 105565599039546) (lf 1368201) (lf 1368201)) (node (lf 129206375243971) (lf 1130500274633703462) (lf 129206375243971) (lf 129206375243971)) (lf 958563)) (node (node (lf 918828891648401540) (lf 8265096191712208519192) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 106114751766673) (lf 123158993305676) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698586323) (lf 1130534361507938372) (lf 14698586323) (lf 14698586323)) (lf 17248952545)) (node (node (lf 954862087519223940) (lf 136349911810076) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 136902151184537) (lf 131957099724906) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101321375) (lf 855766398478565398) (lf 15101321375) (lf 15101321375)) (lf 3391797)) (node (node (lf 14966579355) (lf 8043699249423435006004) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 1130493676490096662) (lf 55531042086981) (lf 55531042086981)) (node (lf 1974501) (lf 882809986475393086) (lf 1974501) (lf 1974501)) (lf 3457387))) (node (node (node (lf 9463472261) (lf 15301927012) (lf 9463472261) (lf 9463472261)) (node (lf 12550791331) (lf 7822320312737077985344) (lf 12550791331) (lf 12550791331)) (node (lf 13758980293) (lf 134702523875376) (lf 13758980293) (lf 13758980293)) (lf 2023603)) (node (node (lf 1433759) (lf 9150611964845915668504) (lf 1433759) (lf 1433759)) (node (lf 12550856883) (lf 8855446078252865290324) (lf 12550856883) (lf 12550856883)) (node (lf 14967005383) (lf 630578720528236552) (lf 14967005383) (lf 14967005383)) (lf 3227913)) (node (node (lf 48929945346057) (lf 7822320301741961707564) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638576148527) (lf 137997836353544) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504023779) (lf 104459510726688) (lf 15504023779) (lf 15504023779)) (lf 3522881)) (node (node (lf 2617548835) (lf 119858847760436) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167502018) (lf 1130493676758532122) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040943819) (lf 3187075))) (node (node (node (lf 1237127) (lf 7379472332187444281368) (lf 1237127) (lf 1237127)) (node (lf 11611185293) (lf 9150639008433912496192) (lf 11611185293) (lf 11611185293)) (node (lf 1695943) (lf 134702926594110) (lf 1695943) (lf 1695943)) (lf 2007221)) (node (node (lf 1450129) (lf 8043600157037493141532) (lf 1450129) (lf 1450129)) (node (lf 34638307680279) (lf 9150593986731289870426) (lf 34638307680279) (lf 34638307680279)) (node (lf 48933972287513) (lf 855758701897170952) (lf 48933972287513) (lf 48933972287513)) (lf 3227927)) (node (node (lf 102814874558611) (lf 8634085127377715462188) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581121) (lf 1130514566271811592) (lf 1581121) (lf 1581121)) (node (lf 15369789637) (lf 882806693175001126) (lf 15369789637) (lf 15369789637)) (lf 3293515)) (node (node (lf 11611185315) (lf 8633913996089433210934) (lf 11611185315) (lf 11611185315)) (node (lf 15503794375) (lf 16443179040) (lf 15503794375) (lf 15503794375)) (lf 62129856929871) (lf 1026906486007955484))) (node (node (node (lf 221195) (lf 100065759117336) (lf 221195) (lf 221195)) (node (lf 1958063) (lf 123158724870216) (lf 1958063) (lf 1958063)) (node (lf 13758963857) (lf 1130514569895690302) (lf 13758963857) (lf 13758963857)) (lf 141303956299961)) (node (node (lf 14295474323) (lf 8412670146501176623132) (lf 14295474323) (lf 14295474323)) (node (lf 106115288719541) (lf 126458870415456) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610245066907) (lf 855760900920426508) (lf 122610245066907) (lf 122610245066907)) (lf 3227941)) (node (node (lf 156132798865420) (lf 8633895980591412068404) (lf 156132798865420) (lf 156132798865420)) (node (lf 5033746499) (lf 1103486371706159116) (lf 5033746499) (lf 5033746499)) (node (lf 127008828350631) (lf 855780692129726512) (lf 127008828350631) (lf 127008828350631)) (lf 3539291)) (node (node (lf 10846928735012479320070) (lf 116560447045686) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490512009) (lf 1130500274499485732) (lf 13490512009) (lf 13490512009)) (lf 24696987758) (lf 864791188308672523))))) (node (node (node (node (node (lf 155653) (lf 12482723851) (lf 155653) (lf 155653)) (node (lf 12282355879) (lf 123157516910646) (lf 12282355879) (lf 12282355879)) (node (lf 1646729) (lf 1103489671851704356) (lf 1646729) (lf 1646729)) (lf 17248952559)) (node (node (lf 81000833945388945089052676) (lf 9150449835259330035736) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62126769446959) (lf 9150639012831959007304) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101141137) (lf 1103512763341062206) (lf 15101141137) (lf 15101141137)) (lf 2056379)) (node (node (lf 12147957893) (lf 8634085118581622439964) (lf 12147957893) (lf 12147957893)) (node (lf 106115288719513) (lf 9150621013826612281444) (lf 106115288719513) (lf 106115288719513)) (node (lf 1126021967331803290) (lf 999876089399148556) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3260711)) (node (node (lf 2214846487) (lf 8633913994989921583156) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 909804098395127820) (lf 13624729795) (lf 13624729795)) (node (lf 16175128805) (lf 882809992917844030) (lf 16175128805) (lf 16175128805)) (lf 3440993))) (node (node (node (lf 1335443) (lf 1053958870097805396) (lf 1335443) (lf 1335443)) (node (lf 1351817) (lf 116560715481146) (lf 1351817) (lf 1351817)) (node (lf 981897982156300482) (lf 1130507971215212582) (lf 981897982156300482) (lf 981897982156300482)) (lf 811091)) (node (node (lf 647179) (lf 116558433779736) (lf 647179) (lf 647179)) (node (lf 8855301943827497320592) (lf 126457528238156) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1728659) (lf 1130525565549002822) (lf 1728659) (lf 1728659)) (lf 3195139)) (node (node (lf 10256632915856673923078) (lf 9150395803058917769260) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1414164371814629402) (lf 138000521404464) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690018337) (lf 1071939182068957206) (lf 53332690018337) (lf 53332690018337)) (lf 3359035)) (node (node (lf 35736342749213) (lf 8043735278220454035508) (lf 35736342749213) (lf 35736342749213)) (node (lf 117111478853827) (lf 138001058545686) (lf 117111478853827) (lf 117111478853827)) (node (lf 1974473) (lf 909834882774548548) (lf 1974473) (lf 1974473)) (lf 3482023))) (node (node (node (lf 11074117765) (lf 1117021359509012586) (lf 11074117765) (lf 11074117765)) (node (lf 128655344124076) (lf 112163071557696) (lf 128655344124076) (lf 128655344124076)) (node (lf 13758931085) (lf 1130511270421233712) (lf 13758931085) (lf 13758931085)) (lf 1859763)) (node (node (lf 1140957193) (lf 9150666008041444212760) (lf 1140957193) (lf 1140957193)) (node (lf 6863008549520194945170) (lf 8855464092651374805076) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16577716375) (lf 1071931485487104008) (lf 16577716375) (lf 16577716375)) (lf 3195149)) (node (node (lf 12416393353) (lf 109962706092076) (lf 12416393353) (lf 12416393353)) (node (lf 106115691405471) (lf 1103478674856214536) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007363) (lf 130849266401312) (lf 15504007363) (lf 15504007363)) (lf 3162439)) (node (node (lf 15235063971) (lf 123157382692916) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 1130511268944838682) (lf 1630279) (lf 1630279)) (lf 15906726093) (lf 3441021))) (node (node (node (lf 79791760533807327459983364) (lf 94568200896536) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 9150503904843137646664) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 134703731900490) (lf 16040714443) (lf 16040714443)) (lf 2040055)) (node (node (lf 1466515) (lf 8264979100320919928860) (lf 1466515) (lf 1466515)) (node (lf 11437512784544503578646) (lf 126458467762266) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426767385) (lf 828747003226963980) (lf 66526426767385) (lf 66526426767385)) (lf 3244315)) (node (node (lf 120409073868947) (lf 125355869110316) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691389105) (lf 1130534357481406472) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808365607) (lf 1071957877524906022) (lf 61029808365607) (lf 61029808365607)) (lf 3424597)) (node (node (lf 125906229436579) (lf 8265042165009354391606) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 134703462531104) (lf 1646665) (lf 1646665)) (lf 132507192090855) (lf 1053936877918584843)))) (node (node (node (node (lf 548875) (lf 12886007872) (lf 548875) (lf 548875)) (node (lf 11879637157) (lf 126456051843126) (lf 11879637157) (lf 11879637157)) (node (lf 58829979639883) (lf 1130514568150859812) (lf 58829979639883) (lf 58829979639883)) (lf 1974509)) (node (node (lf 112711552868493) (lf 8412616101106624823320) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124835161333678096) (lf 8634031101774372962380) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1080977173958426768) (lf 1103492972534120516) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 2105589)) (node (node (lf 14295474309) (lf 9150611967044938924060) (lf 14295474309) (lf 14295474309)) (node (lf 12953526453) (lf 9150666049822886068324) (lf 12953526453) (lf 12953526453)) (node (lf 12913153249393756454942) (lf 738672808166719510) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3457325)) (node (node (lf 4228112411) (lf 105565196386356) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 1103503963892465676) (lf 15235375299) (lf 15235375299)) (node (lf 16175128777) (lf 1071964475802632260) (lf 16175128777) (lf 16175128777)) (lf 3457381))) (node (node (node (lf 1089541) (lf 14630838362) (lf 1089541) (lf 1089541)) (node (lf 1515657) (lf 123157785346106) (lf 1515657) (lf 1515657)) (node (lf 1053962173398212802) (lf 1130512369261789222) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 2023669)) (node (node (lf 1187975) (lf 8412724187497681911832) (lf 1187975) (lf 1187975)) (node (lf 3557187619) (lf 131955086458956) (lf 3557187619) (lf 3557187619)) (node (lf 48933972369477) (lf 1130525565817438282) (lf 48933972369477) (lf 48933972369477)) (lf 3416479)) (node (node (lf 12282175639) (lf 8633895976193365557292) (lf 12282175639) (lf 12282175639)) (node (lf 12819325083) (lf 1103458883646619656) (lf 12819325083) (lf 12819325083)) (node (lf 17248821471) (lf 101166210138144) (lf 17248821471) (lf 17248821471)) (lf 3506491)) (node (node (lf 35736342700049) (lf 8634031088580233429044) (lf 35736342700049) (lf 35736342700049)) (node (lf 117111747322053) (lf 1130512368188047382) (lf 117111747322053) (lf 117111747322053)) (lf 1630363545429098570) (lf 3375481))) (node (node (node (lf 13221798021) (lf 16643981319) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 8486511185782886891584) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 1130514568956166192) (lf 5302214727) (lf 5302214727)) (lf 991349)) (node (node (lf 3288473609) (lf 9150359765465805717532) (lf 3288473609) (lf 3288473609)) (node (lf 169332575739940) (lf 9150621005030519259220) (lf 169332575739940) (lf 169332575739940)) (node (lf 135254024700054) (lf 792708307113869320) (lf 135254024700054) (lf 135254024700054)) (lf 3326221)) (node (node (lf 50029725442067) (lf 8265096202707324796972) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015911309471) (lf 1103486371437723656) (lf 105015911309471) (lf 105015911309471)) (node (lf 8634112179769926238370) (lf 7231979450987862016036) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3293511)) (node (node (lf 1466531) (lf 125356405981236) (lf 1466531) (lf 1466531)) (node (lf 12027736542807803314182) (lf 1130525562596212762) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16175177901) (lf 3383707))) (node (node (node (lf 9731907717) (lf 8412526029114077249560) (lf 9731907717) (lf 9731907717)) (node (lf 7449600047) (lf 8634031099575349706824) (lf 7449600047) (lf 7449600047)) (node (lf 13893214409) (lf 134706147819630) (lf 13893214409) (lf 13893214409)) (lf 2023607)) (node (node (lf 14161207443) (lf 8043645193033766928412) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 136354072559706) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905947) (lf 76971719786508) (lf 52232909905947) (lf 52232909905947)) (lf 3522845)) (node (node (lf 981886983818403986) (lf 9150666019036560490540) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1153027620231119024) (lf 134699569905676) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504007367) (lf 891803991590617126) (lf 15504007367) (lf 15504007367)) (lf 3178841)) (node (node (lf 12148056197) (lf 8486421108292781178934) (lf 12148056197) (lf 12148056197)) (node (lf 48933166948361) (lf 16442392608) (lf 48933166948361) (lf 48933166948361)) (lf 1080995317913796814) (lf 864790088797028363)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117002667811340360) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637129) (lf 136351656640566) (lf 11879637129) (lf 11879637129)) (node (lf 120410416455883) (lf 1103512761596231716) (lf 120410416455883) (lf 120410416455883)) (lf 1974449)) (node (node (lf 112711552966797) (lf 109961363914776) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953460909) (lf 119860458373196) (lf 12953460909) (lf 12953460909)) (node (lf 1728595) (lf 1103503967650562116) (lf 1728595) (lf 1728595)) (lf 17249018097)) (node (node (lf 954848893111255172) (lf 9150638988642703196188) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 16711622837) (lf 128658296356966) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195727) (lf 891813891356016662) (lf 123710025195727) (lf 123710025195727)) (lf 3244337)) (node (node (lf 6375858207) (lf 8633977045384704884788) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 1130488178931875862) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892553) (lf 122058139484248) (lf 1892553) (lf 1892553)) (lf 3359083))) (node (node (node (lf 2483134469) (lf 15033491552) (lf 2483134469) (lf 2483134469)) (node (lf 12550774947) (lf 128655343566906) (lf 12550774947) (lf 12550774947)) (node (lf 182524098199564) (lf 137999850078246) (lf 182524098199564) (lf 182524098199564)) (lf 2056439)) (node (node (lf 1302663) (lf 9150593950447406153752) (lf 1302663) (lf 1302663)) (node (lf 12550840499) (lf 119860995244116) (lf 12550840499) (lf 12550840499)) (node (lf 1531287650886656068) (lf 138004682096728) (lf 1531287650886656068) (lf 1531287650886656068)) (lf 3383707)) (node (node (lf 1253401) (lf 8633941012189639344172) (lf 1253401) (lf 1253401)) (node (lf 35738356244535) (lf 1103466580228128776) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 108863999754272) (lf 7181475939) (lf 7181475939)) (lf 3375425)) (node (node (lf 87046201075363972919820304) (lf 8486484157588052852788) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111747289221) (lf 1130525562327777302) (lf 117111747289221) (lf 117111747289221)) (lf 131407546245323) (lf 3473785))) (node (node (node (lf 319495) (lf 7822122132363240767512) (lf 319495) (lf 319495)) (node (lf 11879686309) (lf 125357211287616) (lf 11879686309) (lf 11879686309)) (node (lf 7449731143) (lf 1130525564072607792) (lf 7449731143) (lf 7449731143)) (lf 2040053)) (node (node (lf 1187981) (lf 8633886960198017777692) (lf 1187981) (lf 1187981)) (node (lf 1098979476296319140) (lf 9150666041026793046100) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526963769429) (lf 1071957875511640072) (lf 66526963769429) (lf 66526963769429)) (lf 3260687)) (node (node (lf 85232590831888008332066826) (lf 8412697176895033917484) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144299262110) (lf 1103490769484300296) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1603345245797105700) (lf 999889283538681892) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3490121)) (node (node (lf 10773132750418740527108) (lf 9150666023434607001652) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490512067) (lf 137999849668640) (lf 13490512067) (lf 13490512067)) (lf 8855504637150434525356) (lf 10201653272))) (node (node (node (lf 13490135177) (lf 7379517368183718068248) (lf 13490135177) (lf 13490135177)) (node (lf 16040468655) (lf 8412724213885960978504) (lf 16040468655) (lf 16040468655)) (node (lf 16175079631) (lf 1103490773108179006) (lf 16175079631) (lf 16175079631)) (lf 1693419988264583256)) (node (node (lf 12147957907) (lf 9150485866255372320796) (lf 12147957907) (lf 12147957907)) (node (lf 9076626847213796245654) (lf 125359358771296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275482) (lf 909828289194442764) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277089)) (node (node (lf 156132798865434) (lf 7527091336166825705524) (lf 156132798865434) (lf 156132798865434)) (node (lf 1597507) (lf 1130494775330652172) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 891813893100847152) (lf 16040911015) (lf 16040911015)) (lf 3440987)) (node (node (lf 125906229436549) (lf 8412670160794827784246) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512069) (lf 1103473179177041956) (lf 13490512069) (lf 13490512069)) (lf 1080995317645164718) (lf 1116991672695062580)))) (node (node (node (node (lf 1597573) (lf 13691314252) (lf 1597573) (lf 1597573)) (node (lf 12416589989) (lf 109963645616186) (lf 12416589989) (lf 12416589989)) (node (lf 129207314784459) (lf 101166210785318) (lf 129207314784459) (lf 129207314784459)) (lf 958547)) (node (node (lf 918828892453732493) (lf 8412670144302153367576) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 132504104607917) (lf 8634103159368411021388) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916739) (lf 1130514570432561222) (lf 14295916739) (lf 14295916739)) (lf 17248952513)) (node (node (lf 954862087519273092) (lf 7822230229749414133804) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 16711622809) (lf 136355146301546) (lf 16711622809) (lf 16711622809)) (node (lf 14967070927) (lf 8781532967083465801750) (lf 14967070927) (lf 14967070927)) (lf 3424565)) (node (node (lf 12819095703) (lf 8412634130898297126964) (lf 12819095703) (lf 12819095703)) (node (lf 55531042021381) (lf 1130494776001740822) (lf 55531042021381) (lf 55531042021381)) (node (lf 2040037) (lf 8781532989073698357310) (lf 2040037) (lf 2040037)) (lf 3506539))) (node (node (node (lf 1122437) (lf 15301640203) (lf 1122437) (lf 1122437)) (node (lf 15772115119) (lf 9150485886046581620800) (lf 15772115119) (lf 15772115119)) (node (lf 13758980237) (lf 138001058758704) (lf 13758980237) (lf 13758980237)) (lf 2056419)) (node (node (lf 1695903) (lf 125354526933016) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 9150593983432754987092) (lf 12282388643) (lf 12282388643)) (node (lf 14967005335) (lf 6493929528659879837704) (lf 14967005335) (lf 14967005335)) (lf 3260681)) (node (node (lf 48930482233353) (lf 8043681230626878980140) (lf 48930482233353) (lf 48930482233353)) (node (lf 11732417495893935505438) (lf 1103472077786349576) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15772459235) (lf 107758045659168) (lf 15772459235) (lf 15772459235)) (lf 3547567)) (node (node (lf 3422871587) (lf 8412724202890844700724) (lf 3422871587) (lf 3422871587)) (node (lf 7822338331541218279556) (lf 1130494776270176282) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15772442827) (lf 3219847))) (node (node (node (lf 1368199) (lf 7822194189957278826520) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 128655746220096) (lf 97318390243469) (lf 97318390243469)) (node (lf 1827023) (lf 138001461477438) (lf 1827023) (lf 1827023)) (lf 2023543)) (node (node (lf 1204243) (lf 8412535038512355262492) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 123159932829786) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865689) (lf 8781505937789120135176) (lf 66526426865689) (lf 66526426865689)) (lf 3277079)) (node (node (lf 120407060603027) (lf 9150593961442522431532) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356162593) (lf 134699301928968) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676933) (lf 891813892429758502) (lf 15906676933) (lf 15906676933)) (lf 3457357)) (node (node (lf 12148056227) (lf 102266795671606) (lf 12148056227) (lf 12148056227)) (node (lf 13893165251) (lf 16845832224) (lf 13893165251) (lf 13893165251)) (lf 62129856929839) (lf 1053928083772227612))) (node (node (node (lf 614411) (lf 9150422813661565763608) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 9150611991234194735176) (lf 12819226791) (lf 12819226791)) (node (lf 16175079629) (lf 104461457096766) (lf 16175079629) (lf 16175079629)) (lf 17249018041)) (node (node (lf 14295670931) (lf 8634031075386093895708) (lf 14295670931) (lf 14295670931)) (node (lf 12416639157) (lf 9150639026026098540640) (lf 12416639157) (lf 12416639157)) (node (lf 122610245001371) (lf 882782498684698636) (lf 122610245001371) (lf 122610245001371)) (lf 3309861)) (node (node (lf 10537361549) (lf 100067638165556) (lf 10537361549) (lf 10537361549)) (node (lf 13356277955) (lf 1130507969470382092) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941383) (lf 891809489148756016) (lf 135805726941383) (lf 135805726941383)) (lf 3211615)) (node (node (lf 10847144907794593103878) (lf 119858981978166) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490512009) (lf 134702523777060) (lf 13490512009) (lf 13490512009)) (lf 202317723713584) (lf 900819990092513334))))) (node (node (node (node (node (lf 286725) (lf 981890277923356679) (lf 286725) (lf 286725)) (node (lf 15503581351) (lf 8486529194683838267446) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 1103490771363348516) (lf 1663051) (lf 1663051)) (lf 1974511)) (node (node (lf 81000834017446539126980612) (lf 105563317338136) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446957) (lf 128656283091016) (lf 62126769446957) (lf 62126769446957)) (node (lf 16175079569) (lf 1130534361105285182) (lf 16175079569) (lf 16175079569)) (lf 3113076)) (node (node (lf 14295441541) (lf 123155772080156) (lf 14295441541) (lf 14295441541)) (node (lf 12416639129) (lf 126459138850916) (lf 12416639129) (lf 12416639129)) (node (lf 1126020317460381850) (lf 101165136347158) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3309863)) (node (node (lf 4228128799) (lf 102266661453876) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 1103492968776024076) (lf 14161600707) (lf 14161600707)) (node (lf 16711999717) (lf 891817192172601406) (lf 16711999717) (lf 16711999717)) (lf 3514795))) (node (node (node (lf 1597587) (lf 1080980467862077524) (lf 1597587) (lf 1597587)) (node (lf 12416589961) (lf 8634058113476532584506) (lf 12416589961) (lf 12416589961)) (node (lf 1053955576194228418) (lf 1103489671985922086) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 811059)) (node (node (lf 647199) (lf 8412697165899917639704) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 9150639015030982262860) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 1130534361642156102) (lf 14698569923) (lf 14698569923)) (lf 3227907)) (node (node (lf 10256632915856606773254) (lf 98967589650476) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 172627285393434) (lf 138001997799494) (lf 172627285393434) (lf 172627285393434)) (node (lf 193520556818520) (lf 828753601236353050) (lf 193520556818520) (lf 193520556818520)) (lf 3391803)) (node (node (lf 35736342732825) (lf 8265096207105371308084) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111747289283) (lf 1103486372377247766) (lf 117111747289283) (lf 117111747289283)) (node (lf 2040009) (lf 999906875724726340) (lf 2040009) (lf 2040009)) (lf 3539313))) (node (node (node (lf 13221601413) (lf 15704580202) (lf 13221601413) (lf 13221601413)) (node (lf 128655344107682) (lf 9150539929242110165056) (lf 128655344107682) (lf 128655344107682)) (node (lf 15906480269) (lf 1103490772168654896) (lf 15906480269) (lf 15906480269)) (lf 1728691)) (node (node (lf 2214731789) (lf 131951596797976) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 9150611997831264501844) (lf 1482805) (lf 1482805)) (node (lf 135254830104774) (lf 738665111585325064) (lf 135254830104774) (lf 135254830104774)) (lf 3244301)) (node (node (lf 101165338640520) (lf 8633995055385167888428) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115691372719) (lf 1130500272620437512) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007331) (lf 828753601907441700) (lf 15504007331) (lf 15504007331)) (lf 3211591)) (node (node (lf 1368227) (lf 8486529193584326639668) (lf 1368227) (lf 1368227)) (node (lf 56630151028807) (lf 1130512368456482842) (lf 56630151028807) (lf 56630151028807)) (lf 15906726061) (lf 3473789))) (node (node (node (lf 9740205138888510980100) (lf 7379508360984463310872) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 112163608428616) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 138002266783818) (lf 14966972615) (lf 14966972615)) (lf 16712130743)) (node (node (lf 1728659) (lf 8412553052910864777244) (lf 1728659) (lf 1728659)) (node (lf 101717107957911) (lf 9150639022727563657306) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691792317210304249880) (lf 7010456379322219577356) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3375389)) (node (node (lf 837756402579759250) (lf 126455380754476) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 141300197744825) (lf 1130485979237498892) (lf 141300197744825) (lf 141300197744825)) (node (lf 65428391780391) (lf 7231979452087373643814) (lf 65428391780391) (lf 65428391780391)) (lf 3473749)) (node (node (lf 12148121765) (lf 8633977046484216512566) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964805) (lf 138001997414432) (lf 48933166964805) (lf 48933166964805)) (lf 132507192090799) (lf 1116987274648551468)))) (node (node (node (node (lf 286739) (lf 12885426187) (lf 286739) (lf 286739)) (node (lf 11208532105) (lf 9150639002936354357302) (lf 11208532105) (lf 11208532105)) (node (lf 99739700883462732043010058) (lf 134701180977188) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16175177905)) (node (node (lf 95118293049477) (lf 8633977029991542095896) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702701) (lf 9150539935839179931724) (lf 11879702701) (lf 11879702701)) (node (lf 1080987069697327248) (lf 1130514570298343492) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 2105581)) (node (node (lf 14295670941) (lf 125354795368476) (lf 14295670941) (lf 14295670941)) (node (lf 106115288703129) (lf 131956697071716) (lf 106115288703129) (lf 106115288703129)) (node (lf 1576312652513787934) (lf 828753600967917590) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3522861)) (node (node (lf 6375596059) (lf 7822320306140008218676) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 1130525561656688652) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1974503) (lf 108863999901766) (lf 1974503) (lf 1974503)) (lf 3506533))) (node (node (node (lf 872488965) (lf 14630469643) (lf 872488965) (lf 872488965)) (node (lf 828759099600830600) (lf 9150611983537613340730) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1679437) (lf 1103492970520854566) (lf 1679437) (lf 1679437)) (lf 2007267)) (node (node (lf 1302673) (lf 8486511163792654336024) (lf 1302673) (lf 1302673)) (node (lf 3557187603) (lf 136353133035596) (lf 3557187603) (lf 3557187603)) (node (lf 12544308436063486623812) (lf 1130534361910591562) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3449251)) (node (node (lf 12282159251) (lf 100067101294636) (lf 12282159251) (lf 12282159251)) (node (lf 12550824091) (lf 1130480481410842632) (lf 12550824091) (lf 12550824091)) (node (lf 17181712606) (lf 96762929217568) (lf 17181712606) (lf 17181712606)) (lf 3522875)) (node (node (lf 53330676293657) (lf 9150539922645040398388) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907840344261) (lf 1130514567211335702) (lf 125907840344261) (lf 125907840344261)) (lf 199018987479138) (lf 3408249))) (node (node (node (lf 1105927) (lf 16644104312) (lf 1105927) (lf 1105927)) (node (lf 164929965760548) (lf 123158187999296) (lf 164929965760548) (lf 164929965760548)) (node (lf 6375989323) (lf 134701986283568) (lf 6375989323) (lf 6375989323)) (lf 958565)) (node (node (lf 3288604689) (lf 94568469331996) (lf 3288604689) (lf 3288604689)) (node (lf 12416622771) (lf 126458065109076) (lf 12416622771) (lf 12416622771)) (node (lf 135254830006422) (lf 855785093397463048) (lf 135254830006422) (lf 135254830006422)) (lf 3162383)) (node (node (lf 50031738724379) (lf 8634031084182186917932) (lf 50031738724379) (lf 50031738724379)) (node (lf 7084410014100092207262) (lf 1130507969201946632) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1876069) (lf 855774095059959844) (lf 1876069) (lf 1876069)) (lf 3342663)) (node (node (lf 1859747) (lf 126455917625396) (lf 1859747) (lf 1859747)) (node (lf 12027736546106405347334) (lf 1130534358689366042) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 15906676941) (lf 1105931))) (node (node (node (lf 10268778629) (lf 9150395792063801491480) (lf 10268778629) (lf 10268778629)) (node (lf 1450159) (lf 9150539933640156676168) (lf 1450159) (lf 1450159)) (node (lf 15101190349) (lf 138004682702958) (lf 15101190349) (lf 15101190349)) (lf 2039929)) (node (node (lf 12013756563) (lf 8633941003393546321948) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 8486529217773582450784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 828753600296828940) (lf 52232909840411) (lf 52232909840411)) (lf 3178785)) (node (node (lf 981886983952621714) (lf 131952938975276) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 140750441922744) (lf 137998104789004) (lf 140750441922744) (lf 140750441922744)) (node (lf 15504007335) (lf 8191246172719034187814) (lf 15504007335) (lf 15504007335)) (lf 3277145)) (node (node (lf 15369412773) (lf 9150503894947532996662) (lf 15369412773) (lf 15369412773)) (node (lf 1477229061188665412) (lf 16845045792) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 1080995317913796782) (lf 900818890580885556)))) (node (node (node (node (lf 1106053) (lf 13422878792) (lf 1106053) (lf 1106053)) (node (lf 1450151) (lf 8633941019886220738618) (lf 1450151) (lf 1450151)) (node (lf 129206509478091) (lf 1130534359360454692) (lf 129206509478091) (lf 129206509478091)) (lf 17248952497)) (node (node (lf 774704907479523460) (lf 9150503878454858579992) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879686289) (lf 8634085144969901506636) (lf 11879686289) (lf 11879686289)) (node (lf 6107603027) (lf 1130525565414785092) (lf 6107603027) (lf 6107603027)) (lf 17249018081)) (node (node (lf 954862087519273106) (lf 128653330300956) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12953526425) (lf 136354877866086) (lf 12953526425) (lf 12953526425)) (node (lf 123710025195679) (lf 101165136805910) (lf 123710025195679) (lf 123710025195679)) (lf 3260721)) (node (node (lf 10671579287) (lf 9150485879449511854132) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 134700240994326) (lf 55530505183301) (lf 55530505183301)) (node (lf 16712081637) (lf 130854232637528) (lf 16712081637) (lf 16712081637)) (lf 3391851))) (node (node (node (lf 4630618117) (lf 15033171979) (lf 4630618117) (lf 4630618117)) (node (lf 15772000419) (lf 9150666026733141884986) (lf 15772000419) (lf 15772000419)) (node (lf 1495237412451287052) (lf 1130525563401519142) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2023651)) (node (node (lf 1433735) (lf 123155503644696) (lf 1433735) (lf 1433735)) (node (lf 12148170915) (lf 8412724220483030745172) (lf 12148170915) (lf 12148170915)) (node (lf 14295916741) (lf 1130534363252768862) (lf 14295916741) (lf 14295916741)) (lf 3178761)) (node (node (lf 18143619768329) (lf 9150449846254446313516) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356244527) (lf 1130488177992351752) (lf 35738356244527) (lf 35738356244527)) (node (lf 6778806339) (lf 12348751904) (lf 6778806339) (lf 6778806339)) (lf 3408193)) (node (node (lf 87046201075363972919787536) (lf 8634058110177997701172) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907840311429) (lf 1130534358420930582) (lf 125907840311429) (lf 125907840311429)) (lf 16040960235) (lf 3506553))) (node (node (node (lf 581639) (lf 9150287705672744402968) (lf 581639) (lf 581639)) (node (lf 11879686285) (lf 9150620994035402981440) (lf 11879686285) (lf 11879686285)) (node (lf 7449862223) (lf 1103512762401538096) (lf 7449862223) (lf 7449862223)) (lf 2007269)) (node (node (lf 11879456905) (lf 9150395794262824747036) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 131955623329876) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 7231979435594699227144) (lf 53332287332377) (lf 53332287332377)) (lf 3293455)) (node (node (lf 102815008792731) (lf 9150566939844758159404) (lf 102815008792731) (lf 102815008792731)) (node (lf 864796144030826654) (lf 1130512367248523272) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13134604253569890156580) (lf 828759099599880230) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3162443)) (node (node (lf 10773348923200854310916) (lf 131953475846196) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127007083520195) (lf 134701985955872) (lf 127007083520195) (lf 127007083520195)) (lf 1957999) (lf 864776894657298439))) (node (node (node (lf 7379382255801213173892) (lf 8412535036313332006936) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1433767) (lf 8634085142770878251080) (lf 1433767) (lf 1433767)) (node (lf 15101173961) (lf 1130512370872401982) (lf 15101173961) (lf 15101173961)) (lf 206716307144792)) (node (node (lf 14295441555) (lf 8633995046589074866204) (lf 14295441555) (lf 14295441555)) (node (lf 9076653869361651826838) (lf 8634112177562782056544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558295504352788506) (lf 7231979437793722482700) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178789)) (node (node (lf 1279039888305635340) (lf 7822239241346715402292) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4765294659) (lf 1130500272888872972) (lf 4765294659) (lf 4765294659)) (node (lf 16577781959) (lf 101166881636400) (lf 16577781959) (lf 16577781959)) (lf 3473755)) (node (node (lf 8412526040113556504708) (lf 8486457137089800208438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 1130494776941264932) (lf 110514274869385) (lf 110514274869385)) (lf 1076488969238724782) (lf 12080701492)))) (node (node (node (node (lf 1204359) (lf 13690830859) (lf 1204359) (lf 1204359)) (node (lf 11879620745) (lf 8265096210403906191418) (lf 11879620745) (lf 11879620745)) (node (lf 129206509461699) (lf 134702523793446) (lf 129206509461699) (lf 129206509461699)) (lf 974947)) (node (node (lf 918828892453707908) (lf 8486457120597125791768) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 132503030833297) (lf 9150611993433217990732) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 134703462678598) (lf 14295916691) (lf 14295916691)) (lf 17248821441)) (node (node (lf 1237015) (lf 8043591158634331406380) (lf 1237015) (lf 1237015)) (node (lf 9150449853405433594008) (lf 136355548954736) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 14967070879) (lf 891795195497594902) (lf 14967070879) (lf 14967070879)) (lf 3473717)) (node (node (lf 14966579351) (lf 8633995059783214399540) (lf 14966579351) (lf 14966579351)) (node (lf 97926090784102505085681668) (lf 1103478675795738646) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876169) (lf 891817185730150462) (lf 1876169) (lf 1876169)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 1117019160485757030) (lf 11074084997) (lf 11074084997)) (node (lf 15772115107) (lf 109964048269376) (lf 15772115107) (lf 15772115107)) (node (lf 112713566560397) (lf 1103486374122078256) (lf 112713566560397) (lf 112713566560397)) (lf 2056403)) (node (node (lf 1695919) (lf 126454038577176) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 123159530176596) (lf 12282388627) (lf 12282388627)) (node (lf 14161600663) (lf 828744803935240200) (lf 14161600663) (lf 14161600663)) (lf 3293449)) (node (node (lf 10268893321) (lf 8265042159511796252716) (lf 10268893321) (lf 10268893321)) (node (lf 11732412989545260630046) (lf 1130493675550572552) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789635) (lf 1071964470836232224) (lf 15369789635) (lf 15369789635)) (lf 3195205)) (node (node (lf 6644097059) (lf 8486511179185817124916) (lf 6644097059) (lf 6644097059)) (node (lf 8412634141899923931268) (lf 1130500273828397082) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9224444023324234498250) (lf 3375485))) (node (node (node (lf 1630343) (lf 8043555118842196099096) (lf 1630343) (lf 1630343)) (node (lf 1062946280693858444) (lf 9150666030031676768320) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1958095) (lf 134703329247300) (lf 1958095) (lf 1958095)) (lf 8121147495)) (node (node (lf 1812127763) (lf 8486322014807327686684) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 8855464095949909688410) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 8781532959386884407304) (lf 66526963769417) (lf 66526963769417)) (lf 3293463)) (node (node (lf 120409073885339) (lf 123156845821996) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926223028272) (lf 137997836812296) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369543845) (lf 909828290939273254) (lf 15369543845) (lf 15369543845)) (lf 3490125)) (node (node (lf 15369281699) (lf 105565330604086) (lf 15369281699) (lf 15369281699)) (node (lf 15503777987) (lf 134702925594656) (lf 15503777987) (lf 15503777987)) (lf 62129856897103) (lf 1116978478555529244))) (node (node (node (lf 1155085) (lf 102264782405656) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 125357748158536) (lf 16040452263) (lf 16040452263)) (node (lf 15101173905) (lf 134702925807678) (lf 15101173905) (lf 15101173905)) (lf 1153058410315284664)) (node (node (lf 10537345157) (lf 9150539909450900865052) (lf 10537345157) (lf 10537345157)) (node (lf 101717107974297) (lf 128657893703776) (lf 101717107974297) (lf 101717107974297)) (node (lf 120410684874907) (lf 7453376395475658784780) (lf 120410684874907) (lf 120410684874907)) (lf 3162407)) (node (node (lf 10537353356) (lf 7822257255745224917044) (lf 10537353356) (lf 10537353356)) (node (lf 13624713411) (lf 1103489670241091596) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 8191246178216592326704) (lf 131407143297191) (lf 131407143297191)) (lf 3277151)) (node (node (lf 10847144912192639614982) (lf 8412724203990356328502) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646789) (lf 138001058660388) (lf 1646789) (lf 1646789)) (lf 202317723713584) (lf 1116992772206690358))))) (node (node (node (node (node (lf 548869) (lf 1116998269764829248) (lf 548869) (lf 548869)) (node (lf 15503646887) (lf 9150611981338590085174) (lf 15503646887) (lf 15503646887)) (node (lf 50032947060803) (lf 1130512369127571492) (lf 50032947060803) (lf 50032947060803)) (lf 17248952559)) (node (node (lf 95118293082253) (lf 7822320290746845429784) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215908654132681342992) (lf 131954818023496) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1080987069697327304) (lf 1103490773510832196) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 2105595)) (node (node (lf 14295670937) (lf 8486529180390187106332) (lf 14295670937) (lf 14295670937)) (node (lf 16711622839) (lf 9150639028225121796196) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 891795194289324054) (lf 1826911) (lf 1826911)) (lf 3326247)) (node (node (lf 6375612447) (lf 8633941016587685855284) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 1130514566540247052) (lf 15235342531) (lf 15235342531)) (node (lf 15504023753) (lf 104465953390654) (lf 15504023753) (lf 15504023753)) (lf 3391845))) (node (node (node (lf 1597603) (lf 1117009264881107028) (lf 1597603) (lf 1597603)) (node (lf 1515697) (lf 119859250413626) (lf 1515697) (lf 1515697)) (node (lf 1053962173398221003) (lf 1130511269750145062) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 679987)) (node (node (lf 647215) (lf 8634058094784834912280) (lf 647215) (lf 647215)) (node (lf 3691421747) (lf 128656551526476) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 134703731114058) (lf 14698569875) (lf 14698569875)) (lf 3252619)) (node (node (lf 100615985504407) (lf 7822239236948668891180) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819325107) (lf 138002266234954) (lf 12819325107) (lf 12819325107)) (node (lf 193520556818464) (lf 882790195266093082) (lf 193520556818464) (lf 193520556818464)) (lf 3440955)) (node (node (lf 53328528777241) (lf 8412670159695316156468) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840311491) (lf 1130507970141470742) (lf 125907840311491) (lf 125907840311491)) (node (lf 1117024664420122824) (lf 999910174259609674) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3359091))) (node (node (node (lf 1351813) (lf 15704342539) (lf 1351813) (lf 1351813)) (node (lf 128655344124066) (lf 116561118134336) (lf 128655344124066) (lf 128655344124066)) (node (lf 1062962225558880396) (lf 1130512369932877872) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 9224480056518695862450)) (node (node (lf 3288473613) (lf 136349643374616) (lf 3288473613) (lf 3288473613)) (node (lf 1387172460461703204) (lf 125358553464916) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122059885166742) (lf 828753600028393480) (lf 122059885166742) (lf 122059885166742)) (lf 3260685)) (node (node (lf 1269787) (lf 9150503889449974857772) (lf 1269787) (lf 1269787)) (node (lf 106115691372703) (lf 134702523547656) (lf 106115691372703) (lf 106115691372703)) (node (lf 15772442819) (lf 792723700276658212) (lf 15772442819) (lf 15772442819)) (lf 3227975)) (node (node (lf 12013854883) (lf 8634103146174271488052) (lf 12013854883) (lf 12013854883)) (node (lf 12027628456416746422278) (lf 1130514567479771162) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 16175177957) (lf 3506557))) (node (node (node (lf 9740205143286557491204) (lf 7527082313574408159256) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4228243495) (lf 8265096218100487585864) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 16443179096) (lf 16040714439) (lf 16040714439)) (lf 2023655)) (node (node (lf 10403111059) (lf 8633913981795782049820) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 128657491050586) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900407449987383320) (lf 7453178237092054122508) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3391773)) (node (node (lf 981871590655615122) (lf 9150638997438796218412) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 141300197695665) (lf 1130488178260787212) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808136231) (lf 855775194571587622) (lf 61029808136231) (lf 61029808136231)) (lf 3490133)) (node (node (lf 11611185285) (lf 9150485880549023481910) (lf 11611185285) (lf 11611185285)) (node (lf 40136939708425) (lf 134703730999328) (lf 40136939708425) (lf 40136939708425)) (lf 131407411994831) (lf 11543085067)))) (node (node (node (node (lf 548883) (lf 954873081225707592) (lf 548883) (lf 548883)) (node (lf 1368229) (lf 128655075131446) (lf 1368229) (lf 1368229)) (node (lf 99740291179273090748661770) (lf 1103503965503078436) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2105585)) (node (node (lf 112710479093893) (lf 8855337958876459368472) (lf 112710479093893) (lf 112710479093893)) (node (lf 132503030849709) (lf 116561923440716) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080987069697294480) (lf 134703328460868) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 2007277)) (node (node (lf 14295670917) (lf 8634112140179386712092) (lf 14295670917) (lf 14295670917)) (node (lf 136902151184565) (lf 136354743648356) (lf 136902151184565) (lf 136902151184565)) (node (lf 1576312102422429726) (lf 792716003695263766) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3178801)) (node (node (lf 4228112407) (lf 8043681235024925491252) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 1103512759985618956) (lf 1613893) (lf 1613893)) (node (lf 16711999689) (lf 999907981276201030) (lf 16711999689) (lf 16711999689)) (lf 3539301))) (node (node (node (lf 2483101701) (lf 1026943869403299936) (lf 2483101701) (lf 2483101701)) (node (lf 12550791341) (lf 125356808634426) (lf 12550791341) (lf 12550791341)) (node (lf 42336231399437) (lf 1130514568285077542) (lf 42336231399437) (lf 42336231399437)) (lf 2007251)) (node (node (lf 1433745) (lf 8634085116382599184408) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 8412697198885266473044) (lf 3959873587) (lf 3959873587)) (node (lf 1531287650886656082) (lf 134705073340504) (lf 1531287650886656082) (lf 1531287650886656082)) (lf 3482023)) (node (node (lf 12282224791) (lf 9150422824656682041388) (lf 12282224791) (lf 12282224791)) (node (lf 1126004372998078618) (lf 1103464381204840456) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1859683) (lf 104465953177632) (lf 1859683) (lf 1859683)) (lf 3277119)) (node (node (lf 87045020344130017658339344) (lf 116560312827956) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125908377215173) (lf 134700241453078) (lf 125908377215173) (lf 125908377215173)) (lf 199018987479114) (lf 3424633))) (node (node (node (lf 73735) (lf 16643981323) (lf 73735) (lf 73735)) (node (lf 164929965760524) (lf 8486529200181396406336) (lf 164929965760524) (lf 164929965760524)) (node (lf 7449731147) (lf 138000521166896) (lf 7449731147) (lf 7449731147)) (lf 958549)) (node (node (lf 9731940489) (lf 7822230220953321111580) (lf 9731940489) (lf 9731940489)) (node (lf 12148170917) (lf 9150639019429028773972) (lf 12148170917) (lf 12148170917)) (node (lf 1108007568218308758) (lf 891813890416492552) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3211535)) (node (node (lf 50031738740763) (lf 9150539918246993887276) (lf 50031738740763) (lf 50031738740763)) (node (lf 864796144299327662) (lf 1103489669972656136) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 55531981545509) (lf 8781505953182282924068) (lf 55531981545509) (lf 55531981545509)) (lf 3408201)) (node (node (lf 1351717) (lf 9150639001836842729524) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 134701180551200) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15906676909) (lf 1053925884748972056))) (node (node (node (lf 13490004101) (lf 98966247473176) (lf 13490004101) (lf 13490004101)) (node (lf 11879702695) (lf 116561655005256) (lf 11879702695) (lf 11879702695)) (node (lf 16174932173) (lf 1103489673596534846) (lf 16174932173) (lf 16174932173)) (lf 1693419988264583256)) (node (node (lf 14161240211) (lf 105563585773596) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 8634103170363527299168) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 50033349713947) (lf 7453232280287582666764) (lf 50033349713947) (lf 50033349713947)) (lf 3211553)) (node (node (lf 1286173) (lf 136350985551916) (lf 1286173) (lf 1286173)) (node (lf 140750441922736) (lf 1130493675819008012) (lf 140750441922736) (lf 140750441922736)) (node (lf 16577847527) (lf 999890383050309670) (lf 16577847527) (lf 16577847527)) (lf 3342681)) (node (node (lf 125906229502117) (lf 112162400469046) (lf 125906229502117) (lf 125906229502117)) (node (lf 1477229061188648968) (lf 138003608223776) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 8855513644349823500462) (lf 954862086109429812)))) (node (node (node (node (lf 1204357) (lf 13422362635) (lf 1204357) (lf 1204357)) (node (lf 1515687) (lf 9150449853951027707962) (lf 1515687) (lf 1515687)) (node (lf 120410282221763) (lf 1103478676869480486) (lf 120410282221763) (lf 120410282221763)) (lf 974965)) (node (node (lf 918820095555379332) (lf 112160387203096) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16174686381) (lf 9150593979034708475980) (lf 16174686381) (lf 16174686381)) (node (lf 1745107) (lf 1103512763743715396) (lf 1745107) (lf 1745107)) (lf 17249018049)) (node (node (lf 954862087250788484) (lf 9150666010240467468316) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 16711688377) (lf 9150666053121420951658) (lf 16711688377) (lf 16711688377)) (node (lf 15101321423) (lf 1071957876451164182) (lf 15101321423) (lf 15101321423)) (lf 3309873)) (node (node (lf 12819095707) (lf 109963242962996) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 137998775877654) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175112393) (lf 7305793463174249873470) (lf 16175112393) (lf 16175112393)) (lf 3441003))) (node (node (node (lf 4630814725) (lf 1117018060974129252) (lf 4630814725) (lf 4630814725)) (node (lf 15772115117) (lf 136351925076026) (lf 15772115117) (lf 15772115117)) (node (lf 182524098150412) (lf 1130534359494672422) (lf 182524098150412) (lf 182524098150412)) (lf 2023635)) (node (node (lf 1695879) (lf 8486529178191163850776) (lf 1695879) (lf 1695879)) (node (lf 12148170899) (lf 8486511196778003169364) (lf 12148170899) (lf 12148170899)) (node (lf 134154714497220) (lf 7453115184498247565320) (lf 134154714497220) (lf 134154714497220)) (lf 3211529)) (node (node (lf 48930482233367) (lf 105564659515436) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356211759) (lf 134699301470216) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181492323) (lf 130854232637472) (lf 7181492323) (lf 7181492323)) (lf 3473729)) (node (node (lf 1335331) (lf 9150566944242804670516) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 137999044313114) (lf 125908377182341) (lf 125908377182341)) (lf 16040943843) (lf 3539321))) (node (node (node (lf 1122439) (lf 85772107743256) (lf 1122439) (lf 1122439)) (node (lf 15906250925) (lf 126456722931776) (lf 15906250925) (lf 15906250925)) (node (lf 1695947) (lf 1130534360165761072) (lf 1695947) (lf 1695947)) (lf 2007253)) (node (node (lf 1187977) (lf 98966515908636) (lf 1187977) (lf 1187977)) (node (lf 34638307680295) (lf 136353669906516) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426865737) (lf 7305766411889671651336) (lf 66526426865737) (lf 66526426865737)) (lf 3162391)) (node (node (lf 120407194837147) (lf 119858310889516) (lf 120407194837147) (lf 120407194837147)) (node (lf 860289795624386718) (lf 1103492968507588616) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1603345245796859940) (lf 855785095410728998) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3195211)) (node (node (lf 10773348927598900822020) (lf 136351522422836) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893181639) (lf 138000520839200) (lf 13893181639) (lf 13893181639)) (lf 62129856929895) (lf 1008892087498440732))) (node (node (node (lf 106507) (lf 9150404799263056248856) (lf 106507) (lf 106507)) (node (lf 1564847) (lf 9150593976835685220424) (lf 1564847) (lf 1564847)) (node (lf 16174915785) (lf 1103492972131467326) (lf 16174915785) (lf 16174915785)) (lf 17249018103)) (node (node (lf 12147990675) (lf 9150503880653881835548) (lf 12147990675) (lf 12147990675)) (node (lf 9076653868811560468630) (lf 9150621011627589025888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066955) (lf 7453340366678639755276) (lf 122610245066955) (lf 122610245066955)) (lf 3195173)) (node (node (lf 156132597514252) (lf 8043600170231632674868) (lf 156132597514252) (lf 156132597514252)) (node (lf 5033730115) (lf 134702523580428) (lf 5033730115) (lf 5033730115)) (node (lf 15503777959) (lf 7231979457584931782704) (lf 15503777959) (lf 15503777959)) (lf 3490139)) (node (node (lf 1368103) (lf 9150539923744552026166) (lf 1368103) (lf 1368103)) (node (lf 1646791) (lf 1103478676735262756) (lf 1646791) (lf 1646791)) (lf 1974385) (lf 12080021515)))) (node (node (node (node (lf 1335431) (lf 1008922873824018516) (lf 1335431) (lf 1335431)) (node (lf 1450149) (lf 8634031091878768312378) (lf 1450149) (lf 1450149)) (node (lf 129207314800843) (lf 138001058676774) (lf 129207314800843) (lf 129207314800843)) (lf 974931)) (node (node (lf 253969) (lf 8855392002071987912728) (lf 253969) (lf 253969)) (node (lf 12953460881) (lf 125358016593996) (lf 12953460881) (lf 12953460881)) (node (lf 1794259) (lf 138001997561926) (lf 1794259) (lf 1794259)) (lf 1157561459784024256)) (node (node (lf 84022336846697872777953286) (lf 8412526040109193527340) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576115739) (lf 137998776573974) (lf 34638576115739) (lf 34638576115739)) (node (lf 1008928926708908190) (lf 8191246163922941165590) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522869)) (node (node (lf 14966841503) (lf 9150503893848021368884) (lf 14966841503) (lf 14966841503)) (node (lf 97926681079912863791333380) (lf 1130500273559961622) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712081609) (lf 8191246185913173721150) (lf 16712081609) (lf 16712081609)) (lf 3408241))) (node (node (node (lf 13221568645) (lf 15436144742) (lf 13221568645) (lf 13221568645)) (node (lf 102266259734690) (lf 8633995066380284166208) (lf 102266259734690) (lf 102266259734690)) (node (lf 130305886871693) (lf 1130507971886301232) (lf 130305886871693) (lf 130305886871693)) (lf 2056371)) (node (node (lf 927837191354318982) (lf 9150638986443679940632) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12550824099) (lf 8486529211176512684116) (lf 12550824099) (lf 12550824099)) (node (lf 16577716423) (lf 8781325793804024987656) (lf 16577716423) (lf 16577716423)) (lf 3326217)) (node (node (lf 12416393367) (lf 8633977040986658373676) (lf 12416393367) (lf 12416393367)) (node (lf 106115691405495) (lf 1103473177297993736) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369789603) (lf 108857557303328) (lf 15369789603) (lf 15369789603)) (lf 3227973)) (node (node (lf 1351843) (lf 8634085131775761973300) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 138001058578458) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16175177963) (lf 3391869))) (node (node (node (lf 1122313) (lf 8264916047727113371672) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 136352327729216) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 134703463465030) (lf 13893198023) (lf 13893198023)) (lf 8121147447)) (node (node (lf 1237139) (lf 8633895967397272535068) (lf 1237139) (lf 1237139)) (node (lf 65425170161703) (lf 9150612001129799385178) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287234073) (lf 1071931485487562760) (lf 53332287234073) (lf 53332287234073)) (lf 3162395)) (node (node (lf 120407194820755) (lf 8634103141776224976940) (lf 120407194820755) (lf 120407194820755)) (node (lf 175926223028256) (lf 1130525561388253192) (lf 175926223028256) (lf 175926223028256)) (node (lf 9003074083391570215076) (lf 101166210547750) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375445)) (node (node (lf 99517413499043) (lf 7822320307239519846454) (lf 99517413499043) (lf 99517413499043)) (node (lf 15503843527) (lf 138001460477984) (lf 15503843527) (lf 15503843527)) (lf 62129856897071) (lf 10469212171))) (node (node (node (lf 42334217805837) (lf 7379562404179991855128) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583343) (lf 9150620998433449492552) (lf 16040583343) (lf 16040583343)) (node (lf 16174915729) (lf 138001460691006) (lf 16174915729) (lf 16174915729)) (lf 2056427)) (node (node (lf 12147990681) (lf 116558702215196) (lf 12147990681) (lf 12147990681)) (node (lf 136901614297269) (lf 9150666047623862812768) (lf 136901614297269) (lf 136901614297269)) (node (lf 1126021967331868874) (lf 909804096448970764) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3211559)) (node (node (lf 1302559) (lf 8264979113515059462196) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 1103490769752735756) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 999895880608448560) (lf 135805189808295) (lf 135805189808295)) (lf 3318163)) (node (node (lf 10847144912193109417990) (lf 8486511180285328752694) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13490495625) (lf 1103486373316771876) (lf 13490495625) (lf 13490495625)) (lf 24696987696) (lf 12214255627))))))
set_option maxRecDepth 524288 in
private def p31037 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bf677c8e6d089e01ec76d8c3b0d0619fc13b8243048e092401181b7172e3a1c0668b9303023a9277dcea71db63b0a77cce6d1d4e30ec76d8b9b089e01ec13286830cfe09dc1218247004607647438bf5177606247618bd31d4608ac5a04edb9d4e3b6a77bcc2f0ace326a77aceb301093bce3dd86c29ccf399c1444ef18d0219fc5dd8bc70ace385c5e24dc98c521a146e487a69ddf2e042608b8c9ddb37fc2a94eeb81a63ba602180949db73b6c0cd86870d0608ac13b8e569d5b3ab43804ee7830205c405480831dcb1b343dc86c09dc7034c2218ee1808a026276dc6830cfe09dc1218edb1d313b7e063824b051139e622b8e789d5703340658b388d53113c2298c9a8d431bf438286a10d521ad43a58eaa9dbb1b440544edb83361a0c33f827704860d5c12c82e704593b6605486cd0da21a8435386b50e8e3aae75580649daf1ea43a34ed58a3e1312769c7050efe1d2a768c05300aa30aa767c1b7048d3b3631e863309893b2e22d8ebd00a639e46258ec98982311c74dc5671d353b1e1f58c4e9cf31a0433f8e789d8b03245eb4ec38d0e1a0c31f863305e63b061b8834e9d370de41e74c3b9cda3af47538c1904d23a6c0bf819b032e2ef403c8c3a9d371a1c34182771d353aee0118246987730ec110822b1d753afe13b82469d7b1a0433f844f08a6312c70b8c469d772f5c5fc8b451d462e7a75cce1719453ade0308003023d3ad604082871d671b0c3dd87109d63115c05f4eaf8f521b62756c7a90da11c5e35487169d57001c1e44ea98f721b5a753c27b1d2d3a360288e8c9d47014401780c9026a399603080a91cca1ad274bc6830cfe3a5a736c6830cfe39b413d8e97838a091a737c3f1077939b67378e6d1cfa3a5c12a8c569d2f3a8c60a8c37037239f412486830cfe09dc12380231d0e2f3403c8e971d4a03345f84e978d0609dc33f8247003e3a5c2248e5f017e067c65a4ea584c2014c34180a91cd21b441ac86a7069e1c0416a81f89d4739b412c8e7c9d033a0437e4ea184f60bca74fc7b90df93a7634386831d370d5c1a9830106e139fe3dd86e09cdb2e4473e8e9917e20314736827100ee092434186810cfe094c1238c150046009c0198e87179a05c404086c10d421b7c73f83530176067c0cd842b196a2ed465680dd09da054a73fce7d1cfe3a6634486830cfe097413b8e929d2f39f434486830cfe02b405783530532034c74ac25d1d2706fc1234e918f721d0a747c6ed0361396e31f863300b2016c1798e5a9d1b0374745c0a90da23a2635386d902413a1e0cb8e529d0b1b6c3ce87029d07047c03086d71d031ee435a4e7f86c631b273ec6830cfe39c273dc45b017d39e621d84269cef1aa438246b38d661e4a3cac7c10f2939d638280a90d521b52739c6830d0239aa738c277048539be5f88e6d82fe1a0c340818103062f345da8e6b81ce05b2734c2871ccf02a43878e658f721b32731c21f06e1398602080949cbf1a0433f8451089a39766528e171959396e34180b3016a0d5a72cc683015a1e8605783568d5f1abc3d04e5786e20d4a72ac1ed1c29394e341868102d9394631e863307c2119426443518c7a18cc265434f86a202e41a74e4f8d0619fc13f85f501760d4a726c657075612da725c6570cf9071e0e381c90c8d149672085248ce712bc3b386730d631ac43da4e4982560bca723c65d0cdd39160a681729ba31eb4355c6ab0f7e3742715ce2b0e45390e3d687198f821c6271dc6850a4e38ec3df46b38d661ef63de86849c8338d43c04e3f838600a2399c6b30e6538f624a84f28ec71acc399835e8d5b1d8c35687c38f861a1271dc7c10f0137f6164871b8d0a37f438d4e3983520d7c71bc7351c6b1aac3df86849c670f741c64e318c9619c2717c7b10ec538b63af87718f961dc2715c7cb0f5538a6341832f057e0902713c7b10e35389601180250a95388e044817c9c4309dc11f4e1f84ea0902248c5250f5e1ec43c14487890e02c42484e1d802e00941dd4e1b865e06fc70cc277048137b61c18dec9c2f117c1c1842a9c2b196418582d29c271bf43dc870e9c2302b4058851e9c1f017433383e09c1b1e7436d4e0b80ba117c704c3e11c0f15ac2ba86469c0b0acc1694e03816e00a2700c64d0aae37fe34287891bfb1ec43e141c38382070c32344c78cce131c02e845f07c137ee230842a9bf311a405f4df78c6a19042644df581be044a6f9c45b091d37c633f8683146537be13985f29bdb117c21144cd899a18dc2634deb8a561a426f4c45b091e02b428f4de796b213b45af4de58d3a1a426f1c4c9098e199c6f04dd986fa37626f0c4591bbf01741f8837b07c1375e22c8dd69bbb116c28f4ddb80ae035c1ff80749bb310e422b84229baf0fe42474dd58942128c322862f03c60b4a0f9c68506ba1efc3e0873483c707cc0f180289b671f0c356871b0f7e1aac3d68db29ba7197c27086729ba3192c3424dcf8c5e1a426e6c40909e2372e34287711b931f2c3de4dc7838a08fa6e2c64b0ce2154c6e1c7ad0f0f1f043c34dc1849a1c2e342870b0f461f126dfc63d0c5e36f62e886909b77102427a447188e2120c05f4db981de059a6dbc64b0cbe19ca24ec49b093a00a26dac64b1b6719cc31082c68bb717642ed80a89b630a142ff4daf855e0ccc1904dad838a09d41044dab850a0932337c64b0cdd) (ReplayFast.packedGroup 6 0x2fbc79080e116da05ac03b816f1d061c143bf8f509d0702e433f86831f0d00360278eb70efe1c140fc800d000a3a0a7bfc0a1033205fc05c804f0cfe1a0c79482671f0a3dfc5f781351d6e1dfc3828f879d9e07e275bc04f0d7a1b7475b4f85817203240618f839ed22db27bfcf2904ce02840bf80bb0172013c33f8f7f0f3a1b4c38181f903fe00242b080a90bea3e0622a8e5e9eff3ca413380a11ce6065c31f863303ee0bdc0a3875902fe02ec05c804f0cfe3de43ff8f2d052e17c45088bf10bae176c756cead03fd3ca6050819702fe013c7948bdf019204d403086b50f721b5c0914f7d8d0227ea7bdcbe91c2e2f927bcc6db02fe013c09a8122814302840cb8e73009e1a1c5cb8ba70192099c7bc836f1ee60d6c4068f339ce62e5c0cb8ba706b606645d98f1302fe3ccc7344f799ce606645d98f13032e2e9c1338b97019205fc05c804f0d021a0c7ba80a90d9a1ee43608f2116ca00b4070816b02de3ccc0404f779db62ed27bac0771ed22d92789c6810cfe11342288bad1c2e2eaa050c1970172013c340867f0d060b747948bdf019204d403086b50d6e1ee43dd86cd0d863c4c0508261187e3cb47b4824704922dec011808102de05aa789c19717be03240cc8c8102fe02ec02786810d063c840708b7b02d601dc0b780a9089a11447898c789ee730fc16e8b9e9ee31a0c1388f349edf3abc3714e938cfe1a0c7498bf89edb0b9c3b14f61837e3d8239fc7a90e7d3dae06f8f148e9b1cc43a64f698cfe1a0c12a82429ecf09cc76d4ee59dca02a27b2c6cf01513d8e0648bd29ec319fc341825304893d7e78681ae97632fb45d84f5d9e161b1208fc0dd023d3d6e34181971eb309c41a94f579e6e02a27aac26d048d3d4e33f86831e993d4636a86c9015211342288f1317d11c963e087249e9f013c0648183035e047c774ceaf0de1096e068825b1dd13d360e28275048d19c633887bf8d0a1eb43e087be9e8f18f42624f378f3a1b4a5f6cbed172e04ec5984bed827204dc59c4bb197622fb409a8b5c9db718242f846738c96125426d86728d631ac43b347638d060d8c1a747238ec61c8a3d7c7b10f5d3a5e36a80a89c9f39cc5df47618f821d823acc6810cfe1a0c3ac8e4f1db639cc79b8c3f174e2f7c0c18f4b017202ec0cc8c81048e3a5c01381bf184610ac600826118f201ec2268f469e971a043418f4981c205b27a3cea318b63d061158b4c9e6f39cc3438f411e6e0dbc50a4f438442097279bc63f0c663cda7a0c63f0c663cc479bc2f704063a5a798c3591e8237c250ac67f0d06285276dce4f0eb21a1c1b78eda942b3d0450a4edb976e1d645de8e4f178219fc1ad8a5a9c9f1d647278e571779393e78d863f0c6639cc79b81971db6393c17947598eb23cc478d863f0c6619fc341896905260d3c1a9819b044e3cfe10a82f29e6337c431f86331e7e2f047a182931e82089c7984f45844e0bba7a1c67f12d13d0633f8f410666296a7a0c67f141d3cfe1138f3e8e670d7439987229e7f39cc33f8f3f052625a279fc67f14b618fc31982f11be219fc62d8333141d1d663ac8df09e7b066c17942c78ca20b1a3acc2491e5a1d6279dcc79089e3212796c67f1e593ce60df82449e6f1a0c78d8f35832e0d5a3acc759049239f45e0475984921a1c33f868306621d6416a8333108a296c79982450486008c0e280b904da2eec1b582dd062a04c45c94f338cfe0924796c683048a090c01180b91ca51d6619882490cfe1a0c7968e730eb206dc122475984921a0433f8683048a090c00c8027037e071405780bd04be09b413c842b17722eec5de8bcd178e092c02981f900f6113c5b3870501321dfc2168759081e0ddc2218bc29e6308541774f2f84422efa10dc21b06dd36ce6d986849e5b18fc319867f141e0bc410b82f69e5714c46e24e73832a39ca790c6810d063c82794c6810d0600b45bd8f2181c205ec0b54f1b84fe09c461d4ec18cfe09fc22e8f189bcf379c59a4e579e360a0434386831d823c6c7908281187609fc31f86330d0e1a0c179819b1cad3c9e2b885f49e4b117405f4f2388d2147a790c2811c9f30ec34383710d060d3c1038e4e9e0711442268f029e3f03847434f1d815a398278dcf1704fe19fc76d80bb1e3317d42c685f09db71a0c76d4f1580b2066c78a4f17850230ea78ac2e702613bfe77f8b9303022e5a789c6810cfe109c77e842d1e2300b40414f0f8f521c02786c6f11e171ea435c4f058d0219fc22784531e0730bc70b8c2a8d4f01443534ea581b603747524ef98f961c8a76dc35306020d5a761c3e919513a967438bba98773a9c61d8ef91d863b6c73686830cfe3c0c61782770486091c1a98249036e2fa40bf819f032e03346558bc708aa01e47524f0384ee19fc3408e170d0618f43198f0506a53b0e77c8edb1d4e1a0c340867f1e063b0c5d64f039df23b6c61d8ea71cda1a0c340867f1e063b0e13b8247004e3b0c21583011e1302ec1ab4f0786ae3c160cf84ce9e071a0c33f8c2f04ee090c1238249004606dc7618be91d0e0c040668183178e0d5c03c819f1d4a11546554efd8d0219fc70b842708762e0277dc67f14b53be677c8e7c8d4f02a436886a70db2049277cc2491dfa3bec77c8e6d089e01ec61d86830cfe09dc1238023036e3a1c77f8ea5019a032c780c22b16713bfe0c18189176d)) (q (ReplayFast.packedGroup 6 0x3b3c0508b9300f2067c5d38267172e032431f863305ee05fc05d80b9009e1a0433f85db03f615842f085f5173e2ed42b38bab1c2e2eb422780a90d9a1ee43608bfc8bc33b3c0508b9300f22e5c0648ba702fe013c343828106de285435c8bb50bc21c0a2edc04f023e06740cf8ba701422e4c5cd8b970192289c03c82670c7e18cc17b817f017602e4343867f0e0a1bf43bf87b90daa1c3c3648f7306de0a2c50a85f70bb617c45da46c9823e1c143bf86c917fb02840ce8b9300f22e5c06480b90cfe1a0c1218f6904920cdc5b24a2780f2099c0bf80bb01721a0433f86831d061c1437e877f0f721b5438780a9048e090c013824908560a1c5d68b9f089e3dda3fcc6810cfe113c2298f7a8ec702ec33f80b91db51c0e134804f019602a436686d10f721ea43878701051607ec2eb8efa8d73098405d80b90cfe17d42f885610bee07ec709828a8673175461d411f823e0ce435c819f17bd1b761f083e300c91b6e0fc87050efe1b7409243398672047c05086db176d1b8e1138c688db70b7413380dd02fe013c09286db0f3a1c0c74146b9823a1776319863d09910ce608f8bd2866b1a043418f7d0666289a0fec6811491047e19a811f03fa0ce42ee82d50ec6307a2eec339066a047c0fe8ea501422eec09a80b91e9e05c47b48b728673047c0cf80bb017219fc61d85f5023a18cc31e8571099d07f609a80c9009e07f437887a90d721b64030813502fe013c001812083fb07f409a80c902fe013c0d7816f06721b5c36d87b90f3a1ad438786d30e0601840158001000a00b401886e302fe02ec05680b90cfe0984143828b015207ec12485f70bba02542f88b908dc702b45ba8eb718850ce60bf80c9026a06d40cf80a1009e0ce45e5852317910ce60bf80dd024107f60fe82d5026a0324050817f009e1d8c5df80dd1ec22ff47a88151809e3a4a08fc335026a0324050817f009e054419c8f030dc62f0461f80dd023e3d3c36b816f02e21ee47888b7b0d6a018c12d802f18011b8e0bf8151067204d4064826700190ce60a880a1066a04d406480b91776308c06e87f91e9e0ce45b94151866a04d406480b90dc6308c3fc8b7302a20ce60b78f1d0492013c7b4825918322fd4131802f050e0184785871282a31fe45b980a117760cd409a80c902fe02e4027867f0d0606bc0a886f306721e7438a82431ed209241438c188ff302845dd8079066a04d4064817f017219fc3418171035e1bcc3ce86c704860924016808082a3037403c81508dc7028409a80c902fe013c16e8bc101ba1b8c0b78e89035d1b8e16e8f32866b1a0c1ac833505aa0d3c37182dd0ff23cce78880a11782037409a80c902fe013c79980631ea31ad43dc86d702413cce056802b005a00c45bd8eb718e13b3e05c867f0d063b3a788c3e31e2231c4794c3eb18fd3c460508bc101ba01e409a80c902fe02ec056804f02421b5c3dc86c10dda3ca40d88521091210b42218f1116f53ca6056817116f63c4e0208eb78886025a3fcc0a10d060b541a782dd1782037409a80c902fe013c0b787f903623a2674486f08ff302840be868305aa0d3c16e8bc101ba04d40bf804f02421b5c3dc86b50ff231fc1f18521017602b41f58489088631c23fcc1350192013c03446e386b21a0c19a82d5069e04d4050817f009e2eec611807901ba0ccc3fc816f02a3054474486e28ff302845dd80ad0d0623a40b881a916e628ac02080971866110c23a8c2707d6286a19ac135019202840bf804f066a07f45dd811f0dae1ee435a87f917ea3a4e01780608ff30324056804f00c200ac0168b7304b2025219bc02d1d2507f6050817f1e060cdc5de81fd1ec22ee20fec135019202840bf80bb0172013c33f81b9001a3adc134877f179a1c140fe433782fe3c0c19b81350192013c08f86d70f721ad43fc8b75005a0182781c1350192098400647f9809e04d40bf811f0db61e7438186d70f721ad406480bb017219fc006806104d2001401787f903fb07f42b085f49d2705c404047f99ec2305219ac335014205f419bc04f026a05fc19b811f0dae1ee435a8135019205fc05c804f001a0184130802f1ed23a4a19bc135019202840bf80b9001a09847b48bbc866b02840be816f026a032408e817f009e2eec03c80dd023e1b6c36c879d0f521b4c371815102a60cd473c8c2e866b01e40bf863f0c6613b461a819f05ee308c7988335081602a2050c17f017602e4340867f0d06065c05087f9066e3d4c7b18c2317a63c4c79682470492008c013816b085605bc617807b1e060d6c60c8f791ed21e745b986c701013c0e09a8f131ec606bc379879d0d8e3c840408b728d87013c73243378142066419b8f5318690cde3fc80a1032e05fc05d80b9009e1a0433f86831ea63d8c6118bd3026a3c0c7898f2d048e0924011802702d610ac0b78c2f00f60cdc3dd86c301022dcc7b48c1906b6098c73443378d9e1bbc0548337035d3c4e0168f2116e53c0e340867f1e053aae1ad828a8ff302847398f53173507de2b985f4814306640cb8e7302fe02e402780a11d562e5c5d38bb30192099c78981f71eea02a436887a90e023a0a0fbce73032e3aac5d38267172e0324050863f0c6607dc17b804f0d0e0dbc5cf835b0ff23cca755c05f1efe3ca40648eab17ad3ca6050819902fe02ec02786810d063ca4133800d026a) (ReplayFast.packedGroup 6 0x2ca41228249050e0a2479885d70bb607fc0dd82dd163e06f2594c6d10f521c0436687b90d6a013c01381b7037e07ec0fc856105ba39445cc83e319192c960278f73189e2e7c09c81228e5f1b443d487010d9a1ee438786b504d60284027867f0d06311c37a8249048a008c0db81bf03f2301c16a82dd02a22eac09981308deb09ac143835b17c9158e050867f0d06090c1238249036e06fc2b184651d25158e36887a90e021b343dc86f504d6013c5928c07005e074c0fd81f9054e158a203c26b00f2062c02780a90da21ea438087470786101c6178ef703f600441e7440780f2013c05486d10f521d1c1bc84070e5e0f1a4ecc6cd0f721ad4027867f0d06091c0df8bf5005e0194397c3e91865101e1bc804f01521b443d487471d6d052e03c804f01520b5c050867f0d0609b47b0833d0486091c124801f036e052c36e840719351b7623280d9017d101e36787bb0d461b343dc86c100f2013c6038b81005e101a0a5c079009e02a436787bb0d461b343dc86c10dba00bc1708c2f16e60de40a542e1809e0b8236ec6cf0f761a8c36687b90d8201e40278c0b16de0de4016814b82960202354c2d71d060cc431f86330cfe1a0c6568f53186e1b742f0840b09820bdc5da8f3101ba0b745f889d9029a1aa236ecf53186e0cc408f818b00f2013c05486d10f521d1c36e8ca509820c7c5da46dd86f21b74371c3e919651b7602783c683ef09f40fb400d85ba003236ac26304ce3062353c67f04f23c9a19dc67f1ecd0c7e06e82dd0d4d0b862b385da85af3a0c19d8cb50cfe1a0416b8e171946114c03c8f53186a09a42b386d5063e32040c582e08dab0cec16b80cb0dba09b462942e18daa19fc3408e1705c2328a36ac67f0d02385c65183e71bb2325216bc33b05ae032c3718c52867b09b47b442d7867632ac16b8c811d060cec61d80a10d0609c47678352863f01e4050804f0cfe1a0c7a98277186a091c1ab8269036e0b540fc87050efe1b5405482df83022fba16bcf53067630d47418cb5089e01e40c5804f04d602a4369879d0e5e13bc594831f067a37c416f82d70b52372218fc079031609ac18f856303793b663d487471d353ade2b383ce880f13ac04084070297052c0094c8d805e0192642c6810cfe115c06c8eb7085531b61138c6c964f39b4642433b8c6619fc340833b1c2e3d1a513c04f194a289c64c46dd814219fc34180c1048e007c75844eb805a021219dc6dd04be3a0c2768f81031a01e4027827704da31e462580cb01521b4c3ce872f09d60cec1ad8be889d73a0c7c08079031a1b7412f804f09da09b462580cb01521b343dc86b51ea630bc656827718f22c9c275831f037a158477b8de1191a00c403283eb195106f605486d10f521c042ed81ff037a0b7c6e44e1388b23b322b2ccad0c7618cc34185648dbb3a0c2768cad1f02063403c8ed91c261b7276cc0cb0186312c7b48b868acb160477b8a308ac715942b18dc88dbb013c33f86831ea6091c617801f004e06dc0df8269181602a401786cd0bb61ee42b086dd1ded384e05b8e8309da32b47c0818d00f20284027867f0d063d4c1238c2f004606dc0df8269181602a401786cd0da21ee43d486b50e0201840fc813305aa04c41ab8e1305ba31e2767c36318d13ae606580c316e93a4e33f8683048e007c344867f0d06090c12380bf037e3a4a75bc021017d3a9600f80b5048d3a4e069825c9d131a0c33f8279048e009c340846308553a0e22e8e758cfe09e478c4e5f84f2091a72ecbe50bc205c477e4e13976613b45d64c15976a113c5d64c118f521a92600c6810cfe39725fec0a90d9a1ee435a806492031a042768900944f00c41f3806485c3013c76c42d985c20b646e447039c2e32aa2ecc67f0bb2296a354c1351e9d02867a980a08bc31aa4652844b1959177636680a8814302ec33f80b91e32028219bc297048502862ee819b0142047e08f826904d6308a08fcc3704ce3212050c5e1023e02840bf80b9009e19fc3418337179a2fc465a8e5f00f202a436687b90d6a091c0df8c1502a204ec65946c99cf22e4219bc5e1023e0cdc3648c348dfb3ae465546c981422f2c03c817f017602e4059804f0d0219fc3418247004e06dc0df842b182232ac017844f0bb602a42b085670d9a328c3dc86dc866f17842ee819b0d021a1c19b836f144e1b2437e8bd3184630bc3818c1897470d6c52446fd9d9e1bf2381c35b09da292237ec45502fe013c03c80a90da61e743be86d10f521c04343819b06de07e416a86fd17461c0c5f484ed06691bf622a817f0dfa31e25d1c70306b62e8c19a470380f211543408a490e062e8e2768c4a944f1a1c2ee819b06de1154050817f017219fc3418bbb17822edc5de835b048e20340db8702866f11542f080a1066e2eec050817f017602e4059804f0cfe1a0c1238f69004e06dc5b38077005a02a42ed86cd0ac2159c3dc8bc50dbb1ad436e433788aa17840bf804f00f202a4369879d0efa1b2419b86fd17d10cde22a85e102fe013c03c80a90d921b4c3ce877d0d9a1ee436080b90cfe1a0c51384ed04863da41248337170d289e0bf850e8dfb13b428746c9817602e4340867f0d061ae62158027048d178605c80c90196030c7c18bd68bbb047c2ee45db9cea07ea08fc11f033a067c5d38b970bb62e8c1ad8227173d176e08f819d1736))) (q (q (ReplayFast.packedGroup 6 0x2ba473385a304920f8401382448deb1b343dc870f0d0219fc57385d71d562f9204ec26b00f2013c05486cd0f721ad46008ca5013a37840328c9907d632ca287c0a90d9a1ee4387867f0d060c7c2ed82d5036e0cd41228249050d0a2e135867f0d06143a12dc6331d0618ec1e1858102921a04145825b18451b8612282491ccd0a2e7418b1f00f2013c08f80a90da21ea43a3828b186e1bd405e89d8851705240fb8e83163e01e4027811f01521b443d487010d9a1ee4387826b014219fc3418b251d2602bc37085f71cce0a2c1248335048a0b540db81f88dc318cc31d83c30b0205243408c0b02920f0c03c804f01521b3c3dd87570d9a1ee435a8681144e3764656837907fa1b82592ce83163e047c135867f0d0602f4287c2470a1e090a58fc18b03022f7a370c40d085a122a287c1b704922c92135c1f704d630ec760826b83ee01e40278c3f03163a0c62b826b01521b4436987a90f3a1b643be86e1188e3d4c61f818b0292306458f850f18a51b860fb8e8302923d4c478409d80f2013c05486cf0f761d5c37081490056001c0018005005a10340a98b25172210b40b7824901392c9603c804f01521b443d48701029239a40fc82d506692c7e2608b2491e30f0c319863b0b021a0460c8c0b18ad1b8e03286b50f721d0c1e341f79ea607da2b1c45918e90b7e31e83c3099507de050863f0c661a0c0fb827106a60d5c1b182f305be112419d82711cda3e042278c850bc2130465542df85be07dc341827101422c7a16fc56308b60b7a2b1c1f70d0609c4050835306c6158c22c8c608daf0284138868306a60d8c5ed456388ba07dc736868304e202841a98363183e02840fb82710d060d5c16a8079009e09a42b3831f9d5a02a216fc18d05bd07de0fb80d90292028418f833b0ac631d402e8b7a8ac72c9c5da8c22863f07dc61181490d0218ec319845908ba31d42c0825b98162c9a0fbc14901421a0431f86330cfe062c0fb844904b6147c19d85210dc61c0c70b84c105ee305419a831f1e0a0b744fd431f80be0c7c65986d717da2fc43dc85628e071a0422480a10a3e05240a3867f0bc2109c73c8dd908ea05f46448e5d193e0fac47846e381420f0c2f0826d1909096e22486810cfe096c7c08cb508a6113c381829c84b7112419d41f7831601e40278c2708b60cec08f80a90da21ea43a386d903ee1bd40de8c2708b6062c03c804f0142052419d811f01521b443d487470db207dc37a86cd0f721bb435a86810a3e148402f863f0c6606ec12d84c105ee2e5c5d883350369096e5f28c9f027606c40a8816f02e2301c12d8b8083ef013c18f86e303ed309e0a480a10d02384c06c882b16f524060b889009817159c5714bb58d0218ec31983c30ace16045714ba78e8a2e663dd875696f709b405f429d8d0218ec319867f194a16045718ae71056175c574826d05391cbe02780a90d9a1ee435a8065000a176a14ec67f0d06090c14e80be8dbb143c61a4339808a025a19bc0bd02921a0431d86330cfe1a0c652858115ce2b8c2eb833715d10b5e19e8b7283ef0f0c1e383cd06e60de45b78ef71959052e19e8b7a8293028434182d70296052406080c901962f7c5eb827106a60d8c22d872e82933d4c36e814903ee0ce22b1c6ed036907de0a480a10ac61a0c1388b1e82931b742ea814902961a0433f8c7503ee385c79d46dd8ac6052c593833b0dba2c9c594c27f01423a7236ec14b0ac605243538c7483ef047c0a482d7029601e40278c7509822e9c63f80dd031204e474541498ac6052c03c804f02921b740fb8b271d4e114c61f8c7f17be09941f48181027602a436686d10f721ea435a874700c6001c1e346dd8292158c0a58079009e2ca459384530dea1b743a387a90da202a40c08c3b17bd2ca62b18e748d9309fc78c4149842a05220a7c2eb06ad05262b1814b00f20284027833b164e114c59486f50e8e1ea436880a9030205245f48bdf04e232120a4c14b0ac60cec593845300f20284594804f0dea1d1c3d486d1015205240a781810e861ee436081470cfe1a0c364807d005a020c204817d11cd1bd622983c3009e1bd41b9837916de3bdc76183cc96df1a0433f842a96531a0c12f811f163f0d4c1b180d90e5f396c05f46f588a6013c1e383cf07d2159c61946dd84ca09a460c414b8296032406580c317ae1b2619e8b6c8d530cf45c8456388b60b5a203c3e907ce32420fbc67f03ed0c7e027828901ba048409c8cb2851332942608bb48377062c03c831e8297062c16b80790d0219fc341814b080a385c2308427085610b4013837d03763a24123824504da09241448c01188e32240188efd1dea1bd2144c67f0d02385c2298c990d92289c0188f5d010906ee34084610cfe10ac1be83730042009c70b8331009e1a0c7a98e89048e047c13680a90d9a1b443dc87a90d6a1d1c51381bb0e5e30aa0ddc04f078e0f3c1f38567184d052e0c582d701423a0c354814b0bc2113c02e84c11ea6305478282dd17d23c0c625826d0db9052e7a986a904d601e40c5804f01521b443d486d905ae052c20381bd0376326c260831f175906ee16b818b04d601e402780a90da21ea436c81bd09de06ea0dec04f185613045cd80dd024204e461941bb84d6013c05486d10f521c0436c86cd0f721c3c198863f0c6619fc3418563016a1cbc26082f7164a) (ReplayFast.packedGroup 6 0x379c5d1411f8d0e0dbc0be81f7023e0d6c4048406823f05f40fb868706de18fc3198bef09da047c0fe82f70076050c06f82fb0221101e1ad8407089e05041708b8c880f1a0465a8b9109da05c447541f780122ce40fb8b5e836f1a1c1b786d5031600245a28c1917ae06f462b80530282314c20381b70a1613045cf8f7301ba1b6a285c6330c7a311c26585671d963b4c0fd41b78cfe1a0c0db81b9048a09645fc41fb80a607ea203c053031601e45ba80c501521b443d4874703763b245cf41ab8d1219fc3418e950485050636a818b00f21a0431f863309da047c0fe8a4905ee050445481ad03560cee28580a91e6e1df2170c17111dd0b5e0d988ed11d61bcc2058f56829313b4115811f8c7e18cc34382ef06d607f2015c67f0d060b8405c80ad017605fc0158bc1178e2eec03d805304ce1d8c5e68f61067a090c2278bb916ce0924019811f014203145db411f80122cd4216842f17860ffc14b848a80570524015800916b20894632402b853a047c31f863300560bdc7b0833d02fa08a403c80090d0219fc5a08b3116c62ce459e8b2d00a60b74227803302e2031446f8ee708122362015c02b05c202e433f8683033a0b5c1fc833b0032091a19dc0ad016604a403a42d780122d7c59c833d02fa07de4808b2c805700ac0a4c009013900ae170802b01760cec6568ef70c6618ec2c086810aca2b8c0a68911067a05f2015c2e101760cec08f86330c7616042f08ed100f205fc05c863f0cfe1a0c01582f718da3d8419e8243048e05f412481b703ee101c6158b9b17a60b5c5fa837901ba05c401980c500260524040440785ba2eac5cb8b650ace03142ed41f7801207dc1148b4083ef08a40048b55165a2ce42b3817111b900ae31982e101760cec31f8687033a07dc11282ef06da00ac0fe42e18d0619fc1368247003e0b8419bc0d9063f116405f42e18d0619fc1368247003e3b3416fc0d91cf507de319863b0b0200243408b4116c62d546f38c0a8293304436240a19dca021204fc291017d02761148b4c805713b463440099ea600ac0048c3b001200ac59440699eb63dc41b182f28057002404e80a10c7e18cc341827106a60d5c1b18e4f05e50026004809d05c22f02004cf530cfe1a040158e17013a013c004809f014a05242308b6f06a20dcc1be8e7317862f1420380310dc5002633f86810056385c04e80a10d0600247a48bc4801307dc015867f0d02385c05086330d0618f40048e7302da00942158461099d002636a8e89080a02740278bcd177a2eec77884530196115c5b7837d17860f9c39786a1001207ea015cf5303ee01a416f811f00560b86340868301423d22015c09d179a2ef45e38bc5177601ec227802b031e05242608b928057032c04e8759009e19fc34180a90d9a1b4436987b90f521e7435a87010efa00ac5c982dd063e07e42eb81b70dc100ae06580df00ba027402782e102a201845dc802b006206fc014837b17850b8604e80a109822f2c02e804f026604c416a81f90a1a2f2400284df00c90b7e7a981f700d2047c17086331ce60b7a170c3c30bc202745e68bc717760b840c28bb685c3159c03d809d177a032c02785db03723cbc5dc406988ba01a41708e7304f20cda092c2dd02490cde33f85f50ae20d42170c09d0d4e2f12034c3c300d239cc1a84069813a2f1c1bc844b03ee02745de80cb1792027402783e9078e1d0c3dc86b500d204ec5db428b88ae10aa0fbc1f704da0a2a0fbcf5305c207dc0508f4b013a028433f8683178a01741368243052a02fa170c1f70d0219fc34182e10856009c7aa42e187860a7408f86330c7a0b8473984ca85c30f0c2f0809d009e2f345dd8bc70ace0de47b083cf17721d2c0dc877f0e0a07ea0fbc215013a116c05e80a10d0219fc34182e103ee11645e242e1817a0284642809d02920a7408f80bd01421a0433f868303ee112405e809d0cfe1a0c5e68bbb178e01ec19e824716ce06dc06182e0866b3a4435a429d88ba0cea145c09d01421a0433f8683178207de75d816c8293063c0c98bb31ce62f2a04ec09d0192032c5eb8149013a032436b414b8f4a1cec39c83608293052404e80cb03ee1a040a58f5311e2311c1458de118860fdc7638a7085171a0404e80cb029607dc0a48eb91ea623c4623845901820fdc2c6848b14e2110c62783eb1885052e04e80c30296085404e80c305ae07dc35480a10292030431f863305162ed414e805d017e0a447a281fc851705240fb86810c7618cc22c858118160cda0fbc45d067602740658ec4813b07dc1458c3b013a0a2c33f84490d9107f619a81fc851702740fb81490d021a1c33f8e831f0206f41458453089e143c381836f0ff2385c1358c788a1f1a0433f86fc85171a1c593836f17e209ae1ad81fc84b70c1417741bd9d7a315a04ec1f7013a30ec04e81f7165102767a9809c8137034c04d409d84b62c7c03c804f1d06047c05486cd0f721ad413581f702920284340867f013a31d42b18c231c2e3a4c63c80af037a378463880311e5201920dec0a90d9e1eec3ab867f0d0615842ed83f7036e0044122840d049210b473385f70915027612d8b1f00f2013c741811f01521b4c3ce877d0da21ea436c8149013a06f436e409d84b62c7c03c804f1d06047c054826b02921a0433f86830516143c05a80bd0ac2027437a8ae70bae)) (q (ReplayFast.packedGroup 6 0x1a423d8c0c3005a01823d4c0bd09111e9e1a180be8f4b09c40cf82de8f471724348477f833e1dfa3cec1130236038c1694799892e39323c9c375078d1e2e77986ee8f131cb41df478588d21d523bfc27f1bf11df678681b08eef36a422a8da68edf1ad4754873a8edb116424447678c1e182c348476386ca1a423aec02707791d6e29181b11dd204823acc5dd1d1d1d5e07b81db00511d5613f85f28ea704847b781528ea31c6c163474b838607d23a3c37b07c11d0e32c865306391d060cd873d81be04c239dc18901ba048239cc37b07e60efa398c5c30d211cbe1bd83be8e5b0e041bf86468e07031c019824b0e051c86218871f8d9e1592386c66b05ed0bd633582ee85db0bb431c82f48e0b3b4c1e4470380ee3ad2050c07701411c0602e8e088d43015435046fd83063a8a263c4c709911bee1c18e0a8df3098c75546f780ba394237ac6831c350cde02e83368de7060c78144eb80ee13aa032c04f00c90186027806080cf013c0334063809e018a2aac64d0aa907e602981f8810b01dc042415380f2054a1e5c05507950f2602a83c8810301dc040440f80f6103a1e3c055078d0f3e02a83ce879b01541e641ff80a607fa090c0510241048e0288122881b01ec206408380ee020a164c65105910b2e32882ca8967193c25944b18c9e12c2257c64f095d19d63258674895b193c25645578c9a155a2a8c64d0aa1154e32685528dd71ec43a846e98f621c82373c7b10f111b8e3e086e680271ea400946e18f521be22eec7b90bb91b7e3dc87548dbb1cec39c46db8e761cb236cc73b0e3d1b5e39d870c8dab1cec37546d38f0a1dda368c7850ecd1b3e3c2875c8d9b1e143a946c98f0a1ba2354c7a30f311a9e3d1875a8d4b1e8c3c5455f8f96157a351c7cb0f251a16398876e8cfb1cc43a046298efe1bea2f0c79d0ed9176e3ce86f28a1f1eec28745d98f761cf22dec7bb0ded16a63e486848acb1f1c34245638f8a1a122afc7a70c51004e35280128a1f1a8c00941b78192013c0db450d8cc6392a285c0d71bad082602d8208865f1a0c19745018d021402281c6810a051416340850489ff1a0427f43e180ba0f82098c059026101d602b807489df19542af44b78cae12da224c67f0b790b4e32c82d28817194c33e4069880a01a2203c13f1ed50cf632c8e0485c3016c6d642d980122d7a16bc00916b90a760048b58851300245a8426b80122d12109c009167108460048b2c83fb002459a41f780122d320dec5cd0d2106ee09d81b0836f3d7c03041b38a8e00a20d5c263019a0d6c14341498d3a36f204ec51f093e1412034c02b0c7e18cc04e8e7300d102761148141005609c403d868306c63db41a98eff033e02747b0833d1cfa09241128009166a2ce46f38b3d165a03740198171018a02040a986c10f721b7a04ec02b1eda00241128b30805700ac04e8148831701dc063824b006602020a4cf4b01723c840d5409d8012027410882131691050e0cc82de828300245a4409d801202740158e730c7e18cc17b8229028e1d6473980090d022d045ac8b391662014c133807b030a0b7414e8b63089e3cb47b0833d04922cf459680c50066028420489fa80573d4c015412587b2132a015c02b177e00241158b34823f00fc6ed402b8056316c054c0091e8100ae741802b0daa18fc319868706de02a408f8c2f18962fa4029835b019a050c655819d05ee2eb416e89dc823f02a405c868700560dbc74180090cfe1a0c08f8507033a090c0d58125167208ac5ed4125849218fc31982f703fa13bc36a818b00f204941ad80cd142a102c0a485a902822c845cd82d913b9052661b814180a639a2092c63f0c660bdc0fe84ef0d0630645918f7313ba3cc46e689db03fa0534470809313dd047e343802b06de3a0c004811f168a30645eb81bd18a6014c0a040a98d0e00ac1b78e830daa062c03c80090d0204945ac8c2f189632b45f4805306b603340a18cab036606dc28f81490de61e7436987150152176475541b7889207da0d9cbe9170e05f4170414397d2062c03c86810d063e040548a4914321b340a687b90dda06cc2918ca8824b1a1c015836f1d0606dc08f8143024a2f6c0048f00824b1b540c5807900121a041ad80cd024a30dc5a08f0508b6147c0a486f30f3a1b4c05480511da213045cd4125819a0d6c0c580790d02014c092844f01521b343dc86ed037607dc0a4851e83ef014c33f8683017a090c1248e688377062c03c80cd00a6113c05486d10f521d1c00481bb1662130474d8b54824b014c066835b031601e4004868116c6116c28f81490de21bcc3d4879d0db21b4c054844b0512037409241498a42033c01c8057036606d40b78133012e11d403a41438a0e1b540c580790d0205f40d580bd0a3e14840a18bd317e21fe45b68053018e02a40dd86d1172e1ea426087471d362f920a1c18b00f20d6c066814916e605c43ea81428293062c03c8053028605c45c8844f037602a45b286d11db23bba0a1c6810cfe0b5a08fc68700560dbc7418681023e050c0a4835b03ee30dc7828c3509da20140a0414982922fba0fbc0cf00721a1c1b781f7031601e406680530daa113c05486d10f521d1c36687b90e1e1bb4343836f02820d6c02b826b07f201d409981b51d5614842fb8dd684d7113c0298e9b194507de65a84ed04d5050e00486811672) (q (ReplayFast.packedGroup 6 0x2e6437f42db8372098401780c9026a1bcc03082db0d6a1adc1648e9f0b7a075c7bc81fa9f1b3dbc4264f899ede3e2426e84d109be209c3e881071ee21fcc33586510ffa3e2e38d8e949f130f8c16c80b70156017464e8f689f0f16342474f858d363bfa41ec49110793e0e247860b1f05124624886749f07183c3484f818b320ef27bfc41b08913df61aa8d9c996713ec28f440d86f232cc5d3840c964b02dc0108b249d1b0de4206483783123a3216cc0b70166015c340851f05b11f963f287f303a220da2adc021002a17242ad83bc964b17242df8424800b00440028b249ef70a9c7644f798a6215427bbc6b51d220f1a7bac5cf0d212c7e1ba8b1e9ee7198c7b84f6d9d9a313a685c0b70166017402c8f6d0a3d33166858cc5026a34a27b8c05d00b2125c2654f6f991202dc059805d00b2147c3318f6d893e132a7b5cf6b00b2015c65eccd1026e32f27b5c0571981182e05b80ab0c153da63b3848e9ecf389c3c14f63881210ca7b0c1351a653d7e2e781ef17e32fc41694ec3816e02ac76146a18d4207ea7adc2b9065d3d5e1ba83e5078d3d560dc8f5184d207ea7a7c4b7022d029e1e480a703f53d2601c80cf00e93d1e70183e09e83119c1f0414f84f6053a79dc0b1015e17d279bc37d08453cd613280c71db913e627c816c9e6712841c586469e6302ac1be804900513cbe27d8dec9e53104c50a4f27876e011c2774f21991211c278ccf4902f93c06780872a8eeb1aa43ba4f11810e05f2782c021002a120423d83bc9e071eb43c385509e031b4c2794eff8d061a4277ec4971df719ac3234ef78cca3bd6183840a9de30e5c777c5330aa13ba633584c89cf3187c3108e789dcf0e542a8471d8e3a1a942a9861d0c4a38c4772ce43058d1c7638e87b3058e18847184edb82fa010404c4ed98836111a21bc07f0ac61a9c21b4ed38cd613125efce270dce2f7c1644ed18bae14dc2d54ecf8a66154c766cbf50f1d3b2e32584dd16893b2633085371b913b1e1cc8e009d8b14c43268dc89d871814247460b8c16123a760c07302893af61cc85509d771b442564eb98b8e1a4275bc64b1d6b38d4756c7ad0ce936b63378dad0f593aae2698b449d47197c6e24e9d8aa63a6e352871c9d2b0a9c16441258cce0492617cc2f0b513a4e3258b9b89a615943e186d117353a3e20485aa89e310242784e8b89aa3a0e24a84ae9d0314cc73ec4090b6139ee24a84d51cf312bc73ac2c90db21da2739c31b182139b62b186af0bf139a62b18e678d4a154272ec5390c8d396e32f8bbc9ca31acc2d64e4f855e36a2725c5330aa5375e36c8dd69c371ed46db42a9855237f2709c49f0a09382e01680631eba13aa704c6590d21381624a8df997621f0a6f8c6ad095917f62fe8e350f3d379e3258b449bb7198c34b840a9baf1edc7184dcb8256125c25b84c9099611946ef4dad8ca238d26d4c7bd1df20c826d3c68b0d0e34060e58cb5839a191a659c44f06f2159c1e7419384ce064c76e4cad8372074a655c0d104aa0262654c19706560592652c1bf047d328e1cb8e00993f370c7184c9b894212fc1c3864699330f4c0144c8980b232222aac5330aa932563df8db699230a140f94c8d8d5e1eca342c4e70d0a1afa644c05d0999321602381168afb15f41044c8184ee02fa63cc0ed02d931d60288e8a98db012c0144c698a8619a43234c3388be30ca1a6c197065609dc1a64c618cca0bfc2054c5784e20d5a629c4691bdd313e298855298970a4c1b84c4783ca0b4a08dc0e102c9045608d80170229310e13b8354987f144c2124c378b7e1a4261ac0d3091930ce1c183e0985f1b540bb47a58a5a0dc43d2836c9857193c2b14c278a662d242a88c238dce1e5a60cc6810d21305634986909823198c2054c0b8d5a12ca1e0c6510ac50ee61dc801b0781301e2b186af0bfd3006069809897f30a9c5fac6d9058d2fc632184ee97df193c6e54bed8d4e10d25f4cdcb16592f9638f843497bf18942a84bd78ec21e1c2a8862309592f4e3b084ac8b5f1ef435185ae85e319ac1784bcb89a619ba5e4c6990d212f0e2b186a90b612f061d884ee977f19ac09582f0977b192c3384bb98a7611225dbc38f096d2ed6335812b09912ece0ae8500976338bc2574bad8c4e0c925d5c69b05420dc25d1c27706a506f632a81bc973f1a6c3484b9b8f5e12bc30f866e972f06b42944b938c3a15425c8c53f0a7a00a25c6c4d3095d2e0638f843296eb126427f4b7382ba2db624f850096cf18ac34846e59df21b925b2c6d50b512d8e3288b5f8f7a0aa477c832496bb195c3484b598d4e1dd25aac2a906492d460df8240969b01ec03b8432969301ec5984b458f7e19ba5a0c1a902e92cf63d7866e9673116c59ac485017d2cc629985b0965b125427a4b2984ee0cac79a4b279c4602fa592c3c916470cd40324b218a82112258fc03107ce0f2419a8062944f34042b38cfc943300e404b4a158a36127c27f49dd832a039c0b249db8ba2111a4ecc4f91b711e2e040878b036124060ca88f1827e04c2476c35b030a06da475c49f0a2213fa46fc46707192376049817c836715240d948d98a96191a404c271054520161c383850c8d1fe622c83e08fab125c25b47cb8372054474081f88f930ac416947c780b2066c05f47c580c61f067ae80828f7704fc08847b9833a04c2306c6150c1a) (ReplayFast.packedGroup 6 0x2f0a3edc7db1c83193c6174dd380b201742674b418c9e01f40a386810232008c00e816301ce057c0768c81048e09d46e98cad131616a436a8b4111ad05d64698987035205d2656c69713ae3904656417582ea234a761c65f12f53a2632787bd1df21a8c4e88e858b62189429983251301390632f865b05ee25ea6e9c64f0d22194c3158e40995b193c34b8dd31959390e0d481749c830bdc6e989d71c3f38d43d68dd79b6e25ea6e9c4d313ad372e26884d3132932b65a289d68f1703143c5475783d61d5a3adc1870eb52f3624f8bb4978f01dc79a419380a6064a0ddc0c9037502160198084978b195c77e4bbb805e32b237cc0cd0df123c60cc88f08afb06643e6414f8336053a13ec27d0af92406073890089d7030c275481980f219fc340807b178e385c5e28f5317763a245e6863b0c6620620b4c6810d0605ac012867f02d202ec2158197005537263258dd2977317045dc40ef833203ba6e3c69518210c6618c8dda93b306644ec4da184ea371a385cd7d1b3e0262128c70b04a1367e00c801b1b27090405e8424800b159c0024d8f8c4613d26c6c15d0a0535fe03c8b549afb02bc0588241004e10926bdc4691adf09e405f4b4d8a6e2f0a40cc5670b0221023f0c7f70ca21c7c3fb8b4d0fc105d65b281748fc7057469f46b38ca21aca3f0c7e10b9a2072127c70b049d1f8641d86510fc61f842e285d110311f8e03b81d104a21b5c32885a88fc319443f085c30fc52d2615c82ee8fc72d243f1481990322d263598b489adb0acc19746a186ea0f2a2f7c46304f216e42f74005800a1a826b5c19f0a3d2b2e023811890a70e642aa485190a6214426b885495432a042eb8a8489f32b2c1cc8aa081df03bc27c4d539d0a048a6a8c1b904ce07e250cc0cf1431350601d80df027a044a69fc4990a01046e0cc811a9a43191c3968d1f8a8a00a268ec5711e81341e0e28e1e9a0703bc27e816c9967340432385bb048d23c62308cb28ffb170c2a38419089117b634c87fc85cb037c17288f08bd717ac05e85ec999316f437f403f807e100403a483d8cba20f263ac2a71b9120f62988f031c61209e2b38f509017199c2d34807892a12b23f9c6ff03f11f4672085288f9b13ec0b347b58c56133a3a7c1830e9d1df603b807b19dd0b6e24a82da8e9f033463a47039792122a370c24b03720984381874f06b21b143708f0f195a07e416282d506391d3e12580808de70a141b041b7830606da358c1a3050d01860c180c900c1182e30285f280c304d43be8060810b092c0424557837207e2293c6b10ce90fb602e80590c8218d426743c58c8a18e426742db8d6212b2004c0090a0e322216cce4305910a7606582610bba31d435a800300c1013678b826a80130a7402680090a4d00360e882cb1d36155a004c3e307ce0fa416c800d00110b663058c8e801300241f180b7016a02ac00f86910ece1f44245404d853a016402e804d1a3a34fc09a80c91b1a0b6416d8da10062018402c805d1a3a34fc0c181350192016c6b580b501661aec2ed81b506b2089c6bd86f306b60b547be42db80b201740268d1d053a34fc02d8d6b1b1a0e3c11083ed1aa21d3c3c38719044e0b6c6bd404d853a0fac293804d078a1ed23e5c66b1b951ed6004805d190e1d9a1e2c5991e09013614e83eb0a4e00341f1804d00ba321c05580b7091600243f9404d81560f8c05b848b0a4e0a7400680090c161104348400d80ba003402687b50a56089c6be404d87d214ac6c982271afd003634c83e3016e02ac02d8059009a032c00683e707d21f2c2958d931b4a3484110848b1aa635042168443005e060c1e28d028f9714ac6b7400d80ba016c3da800d0a5635b23dac52b1b1d00363e582611016032c02e800d04423542006c1390f6a063c00647b58d3a02d4059805d0f6a0d5418287d28f97098440580cb0d3a02d4059805d100e1f3469f81390f960b5416e83550f691f3613087cd0df9202e02e80590a56347a403c26101961a740528827100e202a413c69d016a02cc02e88271a7e04e400687cb0f6a0b541aa482780ba0164683480784c2032c34e80b50166017402c835b0f6a0d5416a86f30f9604ec68e47b58a56367a14ec05900ae0a740a28f6b0fa50a7614e80ab07c602dc245880706a21ed43b3480781560f8c05b848b004200547c047fd8b961a421e2c2610372092c0508085078a1b1478781fa853b149c644829d0f6a14ac1a887f3816a007c34887d18ba2170c12047b580ba015c5ad8b5307ca2d3a1a8c05d00b20d4214ec3e30c1611042218527191214ac1108eff0f6a37ac02b829d04d51ed6140825d016a007c11f47ab8cbe375c74a460b8042005432b8655077d0a7605b805b00ae00845b780690539157e31082c88a4f0b6441944918cde157c3d542d98a420b6424883e3016e02ac02e80570a4e2d4c7b4452789223dbc305852707c60b6405b80ab00ae2d6c7c1452789ba134426f87d1104e041c7b887f30cd61ff42938f671d291b3632086350995182e05b80ab07c6123c307860b05b21b343da87dd8cae1d9a3dac01d002a382408b46cd816e02ac1f18491091e3b0c7b786cd0f6a137426888268f6b016c02b8cdf1992159c2c6883c8d9b016402b81451ede040418a87d5071e1f7426e867507de1b343da47dd8fba06a440344919f120fa42488f8c9f1f))))) (q (q (q (ReplayFast.packedGroup 6 0x233e25886ad8da21e3230dc46304f21ae230cc52902be1014356897d1346233c4d5814d1302186430d85b10eea13d24c0c7bd17861dc46c746ad82be14a43568599080a27442c488238c9e208c4ea46ad880a1f6c32787bd0ee21ab477e8c89130226c40a688d08d5b260c4da88d3029a2cb2294ce85080a14a432886ad15ae2b44589ce3517861eb430e8e3091cf199c26246ad8a5219440af8e850d5a1014473870d162529d626984d714e92c4e70b8ae71f0616245894f838cba19cc71888c10f5a1c642668e950256283a7b5c527095d239e328840516361f0c5e18e271c5e14bc311862511cd38163208635098914a64d784050a523a1435687d713ae27442c3c9d5104638d45e187ad0c3a161c4cb84d70cdd2ec60ca80e702cd239e16384b1039e0e3c27748318c3a19ba356ce8502be101435687f10fae239a356c83113a22b4458486ad072e11d45424b5f8c561312418cb5f0ca2381441087f58ca220c432887f517861f0c2698623176138165688afd0ca22c6c2698e0515cd2f2e3288efd1c6a2f0c5e5890a8abf38d43e187ad1c4e157c7184bcb8c3a1eb45e54e8588ae3a120bccb6502f13d4636884b09d1314c47344e2d9c5a12c2356c65115ce125435684b091cb0a4c4724c75892a31d2742c15f1d123a12782c66309893a2670b842b071219dc2624e858ca63bfa656c64f11cd308e3318646982b389c165452988de14a25ebc6511ed52f4e251864692ff14cc4bf8ef0905f0e5c3dacbd70f5914a634185290c2b19543b3452982be1ed423d842b0b420084117840508fe02fc29487f10c291e06012801b023118563c0834b0c291e06341832f0c621d9a294c47b0b4220bc29487d7080a239a294c9ab136a234c4c389bf138e273c24a81a909a611dc29489930f020e5c5e946158c2a2b423dac15f085600940b3819507121a0c70b87b50ecd2e7e3298c1496bf1f5c514c8e713a120be117869b053611bc2158021105e1a0c5cf863108fe1e9c197482f86560dba0afc82f02bd287626984b2905f024c0be8b730826105c0ad8157012620bc12e8ea5052a2dea417c1bf105d0a6614c825c905f079c417498596f60dba4bfcc230b61057e0af8b6c91cf3bf44e5483385260972417c247016a00a23facefd161d185658d858f95fa283c26982d9854e0b646db4325876a05d60f884ee82bf10140a3815f02ea1a542c783250ca21c3441743258fae101419289d08b1f185420984050b1e194438688448c2b104c3fa858e82eb05d430a8681080a051c41986909073389c16448338caa19444178efd0ca22d7c517482f8ca23a1230ac17508261a0420286910b1e19543288839108905d60a3840502ea274430a83250faf192c32789ac864b16a45e186db0c4a0c944c24615828e10142cd8e890fb505d627e84130d021a440ba858f88fa1f5a0afc147080a057c2c7861510661fc44174833880a25fc4d289bf0c9e16a45e186db0c4a0c92417cb631451185620984170c2a20cc65646158826101441786150fae19443e18e27103e073c16548319dfa2bca417c40514391fc6328870d8f862f0c71386250591185641887f11e0a20ba2c7c15f0826239c2c789dd1ea21c3430a848f1ea70fdc2664cb38c9e1fba5a0c1e909dd208e2b186a91da22732386c58f08263d445a08405028e32cc7a689dd028e1c347c1864f028e3bf44118f8916be1f0c2b18a2d1c5e1aa42698f53095d3e260a386971ba63daa7c1c64f028e3a165af8a329ba72d940b9470d8c9e1c34644c5a90ac61b6c3548e848e1b193c4c185a90db60c9415282af0e1a25e22c7c413082e163c6568c890156123c30ac61511c91fb600487ec995b08cc0b187d7005203640f8825c9913104c23c8c890fad1fbe38d82ca8b1f08cc0b18413082e10142c787ef1ba5208677e8ac68b1f08cc0b18413082e20842c7848f015632b27c0c4d109a629ea7bec4d109a62a0a7b5cefd14a5163e3278233065a13f420984170d02101423c87d70b1e3dac32d8f7d10733bf441c4f7d8c9e3aac4214f6b8d16191c2c9854a8b1f1a2c2c7854b1ed319dc323482189fa104c20b847708fe20843eb4f67872e15527a9c6230b6123960f4825c90472d7c472482180b2131a407c009101d1fbe3f7882310423c163288efc82e706a40b948e79e0a13f434088e69ea302bc05682470046059279ac0e102313c5e0d48a5c9e0b057c27e8413082e1a040b182330d2205d46e9c7d7195b00a406c88e383ce097240fc29504b905d63158dd282bf051c209841700fa10f4048808b02be05d43eb89c30ca2238c3288e41103d28764dd87d9137d238e5af8a1c903f2d7c47147d7845e058405f41758fae390440f415f84b2051c0af8175195a26ba659c7db195b19445af8a22968309dc6548197003a02fa473c9dd11cd287e3288b5f143d1f6e4d389ab0fb3193477e4175880a058c119802910461fbc3288efd10420fb4277415f84b201f40a386810fb21954277869102be05d43278e410fb505d627781cd02c60fb4014415f839a18d4321852f0caa13f40a38681080a0fb4014816301ce057c6598c8104ea32b43278bc302e91f6603e87d916813c0e31382c891cf1a4431584c88fb72d7c47447d98c9e051c20287d91c822d7c4738efd11c91f663278147080a08bc0b080bf0fb639043ec8efd8a66) (ReplayFast.packedGroup 6 0x29d63ec89ca938f1d943548b30937711ec213494d8c9e2bac5808a89092a13446fc48fb89a627f247ac58f0e37115c21345af88f626ea2c7c5af0b1e17242e5840516e61c6c47a8a8b11f6253403f86511701257e15386510ea123d638d85af0b1e19442e38ac7128a172c4a8471b935e16be2c785c91dca171c2e5840516e616bc47a85c90b8e172c327895f138e24ac38d495f953639044af45af880a2bbc2d746199cea12ca2d7c58f0b8e2dcc48685af0c3201fc3278405170116be2d786190b1e17242e38d92937b3e343c649118c9e3e4230cc6190c9e101477e46198b1e171c2e589628b6319a43418abf09fa367c6808f69005116be202858f0b8e32b22cbc5310cba37122cac4d31379163e2d7847b0c32165430c858f0b2e1014488865115a22af456b8a6f0ac63b2c354861d0b6124462c789ae8c3318642c786d485973a6c16546d5935e3aac568458f8b5e11ec2c785950da91f460d687d08dab18642d7858f14ea1b5448c8583122129d60ae85010c82191437a84ef087a05f236ac5af08f61b523f8c66905e51b562c786551f0a1fc436a859514bd1b5672e87f10b1e165c32786d50b2a1a0c2d486d91d2a29d450046d58c9e1b5253ac2b914e939763f8858f0b2a275a53ac6551cb91fc62c784051f4639e42cb87f114e93e8e7d1858e9cbb127c769866b1cba30ca7d1c64f0f861ebc4e184d31c8e160c4e64fa18cd639727c4c6e71de137c63278df0943f287c6db48af8b46265a2c7c5af0c323e847c4858f0c9e22bc4958683173e259a457c683173e2c1a2c7c8af08f6163a5e6cd071f4522be7498e7909b611ec5e688ae9f1316bc7d084050fe11b562d486d51f1205ca7d1c30116913e864e889cb1f4216844eb4fa19f42193c3e186e70b163bc44cb4fa19f4211ec4e14fa18c9e1f0c3d784d30e55096e103825a9f3f07442988e9d9d3a0b1a7cec1d1054e3b3a7cdc64d0ce13e663528eee9f2f19747184f518ca22512763c9af1d5719444a88ac7128b07445aa49118c9e2444482865d1d55214e7668852858f0a9c163492b83a21fba38dc64f128a257c1cc871b0aca3a54368892b0962124c7694d938c9e16a436c8d929c8301fc7c48e409b272a7c5fcc1d105952f963338e5c97971b9c2a84aef8c9e3bf247ccdcf0a0116be30c85990b5e2bbc47c8b7311f523e620287d90e1623e457ac15d02f92b065fc85a891eb234c46488f5121207447634abf85720cfc19749c58cd22d222d7c6190b32341c77284050b422bbc4e2864f0b5e244c5528b0702ba0e64280856509263d422d7cefd178616bc485852f0a6e17540ae8af51605271657786190b32341c77289c516e62afc47a8909073220f4560890e957f10142d08bcb157d27167728405138a2dcc46949c58c9e16bc5e18efd0baa14bc46889c502ba2bd62c086370a012bbe30c8be51b3e05bc08c425180fe094255fcee50d0610145b684fd0fe2131431586670d221a6454a8aef157e2bd24e3c64f138d2f9601180251b25271e49089c7133a0e6403f8be49f2b14cc75e4f9381a6025a7c6c6d109650e2e1c5854a8c33166430c4f89828e2db27c1c6991dfd2d3625381630a012b0624f88e6957f0e6441e49c5938e2d344e2461982be3b942028619093e3e0c55f87d915a12afe3288ac1169a239c55f4f83893e1864328815f1dca10147c187d91f12131431586631dfe1a647c683991f2316a42b286d90da23c0e78184b09f1b2a942698a949f133c143ec8f89073219446054f899cf22a927c1c49f0c32057c77284051f06131431586630cce3bfc34c8f89160e134c5774f898ca22d345818e9315d93e0e7828f831cf22c1a7c1c6511786159431186d1095d39e673c8dac96bf18bc5af4f698d060ae46344ee58706117c2124e8593921f644e74b558a663bb250fc2a71dc9260e22b848e8c23287c4c18e170cae125c3cc84c5096e2d5431986630cce10f40df85a70d22184412e4d8f893a12dc1be8c8981f200a25c6c233143e260c5c6849d1c2e2d525c6c01b05152d5625b84cd07660df406f802891171374270888a968302ec1aa4a2981c228a40144b13839e3802514c37d096d287e24c8439096d204e325864d1391161e32b8c188a530024409415f82be14a404985870d7210ac4d5c16d02f910ae0118025048e02f421546b9817202ec35c49a384ee065c1a94981804a006c08b472b9c8e27322c3c52902be10142c3865113462c4c395482189a619d2395c9a30b0e1944202872b1042287c56b472b9302268c2c384050e5626ac32885b10c4a37f2395c6510e55268e5688587012610144d18ae6944b11e405f49818466024c4c18980943f1a0c32a86910126115c2158389071605f41968f68930700844c149b58ca61a5434849a38ca21ef43b889a29363128401449819302115c215838b168126ae04984050f361b4c4d1cb2d1063051c0be48238cbe38c23edc38f1ddd161e34184050c321954348861513a21f6c34a87d713ae161c4d747db935e193c4dc8495104616144eb89c309a61f6c4188bc28c2b1a0c30a4983816e10aa4c0c3a7076a00a40ac817c8fb71eb43b08b8c8c3310143ed864f145114a620286190fe214a24bec6670b011cae77e8ae08a5314a430c897d122a1014519814d16aa1cac3698b2d143d25f60af85290c322894154c6510551)) (q (ReplayFast.packedGroup 6 0x5ce08687d502e612643f1815d0a0a118438f417382e61f541d789bf0202270c4fe899709ba137c43649fd9336275a4dfc7d5076e0ea415c84970cd616c440d88d51266055405b83ec933b14dc2eb85ac9337192c70f43ed8a3e0fb205ac0b50481086e10d836c92b3244c1974933922600a4490c15911a9244e15f82c10051239e694835b1a8d0a2e1458446908b111c069848e90571ef43b88dba8f5f19443108b4482e705cc24c815d0a0a1f8c23084b70e3f0ec430ac37d084905ce0b986151056194442287af0faa2bac58d838f0e3e244a422c1730c2a141c3288a9915b62bf42048dcd0c462f0a415c7d5076e0ea424b86631ede03e4014881b8caa1a0c15f853f0c8d18563cc86151bd105ce47387af0faa206c575882b02e5206e32883b1071e158c35388451226247c1d8881b02e5244e48f8aac908b21140b98b1a8f5f1f5432887c30f5e0ebc4898674923f1024218491389c2137408088929213137c3e8488d89c21374080888c920719ac5a448e78ca22bf456d87d5071e0ec454c856308121a9c218425b8cd2096a0b9c3b7075e0ea432a8683092e05cc07c88e70cc600a415f864691cf14fc29c8f4691a71a0c3b348c98172067c71448af8caa173477f483d867e19ac5e64813850a301a3d1c3311eb51b8e14285fa8c2319442c5ce3706c110a63418029057e3482163c37d085105ce24b8f0482bf197c507402182be0084457415f8b1627440af81730b92166430841738ca216642c5815f0042385c58489690f86074471382c7141e125c769402182be195c0b986990932140434187a300411b260e88ac082e716840af84990a02051c3f1858b0cae1b8c0b98f850b96171c41e88d3133a248440986c8907b194432b8f850b8e172c3f1883d121224ac464483d893214040a386571f0a172c553896900fe1944617417382be126428081470fc6162c0b989cf130e234c4fe89be82ef172c77f417382be1b8c0b98499169a12dc024837d084a08cc701417382be162c3f184990a02051c3718651120605cc552891314b2266c4b3417382be162c24c87e30a02051c37186510b32240c77284b7071e05cc473883c82e7247c0b98177147e01fc499491f8ca22d92481ca9512061b244ac490f960e259c5888f9f141920f6487883d12111b8e2c5815f123e12643f18e4d15fa126428081470dc524563338d208dc7296c58d8915150a137433a87ad0dc605ca2d8c6830b61162e2d0858a8ea307443a849658ca237f22d7c1d10595162e2c5871b0b5e25944eb4b2583a225ba551c1d112bd298633485450c8d25960af85af12ca2e34328894512dd25962d78599161d235670c832e8b5f057c2d7859911aa272a468c64b11a1247e32b85c91f0922be457815e91af0ec43ea45af82be16bc46ac64b0fb71f0c3738533092e1f6a457c42906fa0e2425b45af82be10142cc85ae8b630ae45e245af8c961f0c7138683193e0ae45e2852f1785162e0af865709321f8c28081470b5e3e142e585c70b92162c2d8881311aa267c36489228b63162c0af85af0cae3e142e387e3080a16c43ec890a8b63162c0af85af0cae3e142e5896f02be16bc2c58f510ca2126432b8f850b92171c2e5840512c22a7403f84b70ac60e3c5f6458b82be1f8c2c588d70b1616bc0af84990a02195c7c285c90b8e172c0a388af0b61236e25b838f170122be2e489a10a66192c3e186e71dce22ba2d8c64b123e30ba2c5c5af02be162c32b8f850b8e172c3f1864b1c81162e2d7815f0c96126428086571f0a17242e38b250b96051c5a68a6112ca16c4299864b0f861b9c46d89451dce162c4a149658cae3e142e5864b0f861ebc4a28f9712c9298654f86c912c528a624c84b713df0df449ac0490779236e54f894913de14cc0e88ea291a336b43e186211071232e32e8aa28b5f16640af87e311b616bc514865114c223444658651126a1264280847b028e39d44ad8a7583a21fbe32887ee94c3057c24c85010b5e28a4010847b14a21f8c4858651093214040a38dd315e128a62028e84933701fc721470d8cce191a165c2cb0aa916be2d784050c961c32468c15f0932008428046c98aca01fc36481768b5f192c0af84990fc616bc46885330f861b9c3edcbb70aa116be0af84990a0200844c5864b0f861b9c4cd85af09321f6c25b499b8c96159436484990a02051c0b9402188ae10940138021003628a248fc99b00fe247a46dc8db0b9618440af49fd8c96374a46dca6102be29d446d840517ad236e2e5815f0cae3e0c24c8501028e1f8c20287d90ca2236c73a8f8b13f9236e3288f8b11b539d63288dd2993f3a545044a759dca12647694a61880a29d20afc5a102bd23d6329868305721994323415f82be2b5c0af8a6111e92e0664f8eee94c316343288acd0cba19c247ac15f135d1e361cb8ef11d761e322c7c64f1c69057e2c7815f0b921c6a0afc5a102bd1fd61cc839714c1057e47a87f502be1664584864f13a225a458d8b8115f9057e2cc858f0fea2c240af8ae716362bf4553849509a639761cc8df08feb16843fa49bb88ae26ea465c8cb128a242a49ac94512693906486894511991fd63fa88f588f623d26d9c04b077d1fd62cc87f49b3f0e4c2688d93892a37c2248c2a70921271610389c4995b3e643b284ac8feb10143fa8a749703134c54dc1d11b65) (ReplayFast.packedGroup 6 0x25a443188a512a107ce71a87350de606b444b88c103e6228a2c5c0ff0b152ede07f8aaf821a290c5248a5b110a291c452c4d5138d1b56044868317021b5458686d50112229455789cb179a25d45044aaf914a1b540448a530c23258c45d89cb050a06b430848a58daa02244cc80ff021a294c4528ac701fe254e3278bb7117522964a988a5155e06b43278bc28dab1a0c5c089990daa2ba63268ae912da2c642b286d117ae25144ea4bd781fe04344628e8b15a92f3633182b90612341c724498b83a21f541c78e008dab1934044898b179a040436a896912a2158c3528ef10daf16944a146d5820203fc32685a90ac61b5c35286d517ae07446d54bed8b521b5c6d54bd793a23bc42d28996971b2e344dc4bcd931619344cc8bcd17ae218c3e18e2f1212250c3cc8e8b12a12f5e5eb898b0c9a38d439a8361118225144374361850a0d825ebc99913162f340868bd710c604344a884d5035a0c4c69a4bd78c9a38d43de87350ee21bcc0d688a3092a2f5c71e814702fa01f41274bd78c9a1f0c7178523095d2f36326858b92ae22a4142858a978738d439a86f29317193449b8a5b178603fc4c54bc39332292452d89370c9a2f0c4c5c94513152f0e442810d148e19345dbc7c31c5e3a2a4e0c1cf13812e36326894515cd2e062e48b9e96cb14cc2d647758eea392a4ccc65302ba2d943318b73093e147428d8505144a109415c801b133202bc04c817c96cb05743298663093e14147b78417144a244c047817c944b1a0c65a88d493cb0c2420547758dae1e3a127c285049d17fe08583a51225162e0d6858a8297052c2ff4737850a36c439b835c88d711ac51245ab965a1dd42d549938b42174a49fcf890f851b264f2893f0d92264a4e3c4090732271c4034afb8e5a0ef24e6c64d16a92706189833c915f132426584650a3d206e020811682e7225c3538892811302240b9815d139a0acc6b681090dea235419e8027103622bc1b289c0903705cc159815d1ada09dc46a8afb16e6206c4648354938319544e04afb82ba1a0c1a18edb016235f404e8d8c95b3137c53647378d5e1cda549c0bb091107ce14281f29043193c26a87d082e716740b941f38f7a07cc3b8833110422b624d9c2b31ca910c6230842682e7166c21882b31caa05ca448c4a10c8d20860a38d6c82e7166c448817310422af4410859b136520860b9859b08622d944108ae715f62a9a410c59b10422a4c5758a710726137453fca7f1bcd2086327859b17021a9c4108aac9703193c4108a8896cb2b5c5378a470c9624245a6c0ff114517f614285fc93fb1dc427944ad935e27f4256899293fb13444fe44ad88121254256899695f7367c54247ab98860cba044c59b0112275c3d5817301123a4c4d749958d1a0dc23d5c9c30113022421887ab0ca205742b286cf155a05f424f807d0a0a101421947ab886226543d5815d157e05cc7498a1d8ca21f0c7138e9513f11eae218815d132a2afc3d58a02932b02242188b7302ba23244ca8a019db602bc4ccc3551c5126560ae82b911aa206e24f866b103525de230842492eb0a9c4b24971860a39224a6c2d913f510c62ce843086c306b41b04431811225340b9898d12e2267c4ca89ad136e273c24a8409086125c64a6808902e626644c687d712ea25c44b9cc9512ed25c63eb8973140232544b84a01892a0e4c218880708121b4470d897893fb125457d843092e732544b94975929a05cc4cc898d0fae1efc6db89748d4f125420484ad89a210c61c984ad08621a9c3b249b393fa2c024ccc173129a26340448a010fae0ae434185651c6a1b443d68e83136e26644c783931c8e37c450e89b295f710244e84a0182e626ba4a6ca0102e6253456b4903867e240a56cc4951b7528762498a78940302245008a1c94ff187c6f84a798caa3e8250ec1730ca229bc55e8e3509ba3ab2500c651104338d44fe87ad104127f653c8adb13fa135c6c949fd95320e4c53c499195b221b21d6c4d309ae136c44440ab8cbe19744fa40898b3a22441d68e230caa17347c280891e52123a044c891075a2afc0b98589140202241c780ab13ae2bac4c8849513fa37c2055c71f0a4e19bc3d68761143a201c56d40898b9a19547c283ed1c46273427780ab0dea088410f8645122602241b44a3f9c2e1312044c341068602fc208808894032b5c2c48b65135d0eb60ae83ad07db173400d808f076a0a2a1d6c15d112205cc1f6832b147e0e3c1d68589107a28044c689af13ae375c3d68761100e26e2500c651169a2b5c4c88aeb092a37c44f884d11efa0a9c7648a7e932319445008af713223dec57d4b4d96ca149c5a64b6595822d3638f8dac95b3135426c8a7695832af426e8a6e952b2af427088a2947f17342778a0d8442087c1b449fd89a22a224f8ca0109a2279a293c4d309ae29e218fc52709590226223838d01120c7a1f6c15902aa057429f853d1c060fb449949cd8c8614fc46a49c196e6127c28e89c10cd6310a4e0c6830c8e342c48949a58cba27324c8cad9092a2aea4c6c98d132a270426889ac931b26446e584dd131926464c884d7134926fe4f884d713c5224645785990d3d21b6459889109a2228205bc01f047202fa05ac0b5126502ae05580b68e3f197c32e8a0a816f02dc24741dd8a7e077427741738faa05cc1d483b7092e3dcc331881b1265))) (q (q (ReplayFast.packedGroup 6 0x4343d7c611107a05cc05b808910ba02dc0448a0902e6197c04480b70c222a9c07f8ac715c219cc45d42d985b2272a308c173016e022430882b30572217408088428c2305cc05b80890f5e04043e7861109c222ea308ca53139618446d68b0d0cba1634582484393960b644ba84e110e91f3e08687af82e602dc04485af108621743e7866b13962b1c57087af1b5a39ec32e88bb12e22c1242ec9cb0f9e0b62421c64b0aca1b4407f884309a6138444d4843958e3a0c57047cf89a62b1a16cc2d914111d464ba8a0682e702dc0b98089161d02de05b8a750ea2257205bc751016e0acc4e14751816e0b0415f864502e61d44499885d096e04040858843111a13841d187cf1225210e42188bf0052137c1d18a8290bb02dc3a8885d10ca21743a8817314ea259a42ec751016e0acc0b9885d139d219615c896903a2287c507485d857221744bc4751816e0ae41528645114e21943a8893291b707444b947518ea224b432f88da90cb229c05b82b305820afc31c8645123e219445380b705720acc4a64953874a38ca4a6c64d1c3d219608084dd09c23dc425b886502160e8c0144933914e24cc4e089509267247c05b8929854a1d4248fc0b70566229c15c8aab09a626ba3f4cc950fd1229e05b82a512ca02dc15989528ea319343a848698cce191c248c5431a3d02de24880b70c9a24ac4ae45af9252208205bc49110d202dc2d78491157a270c26d80ff116902de05b849110d304344e140b7816e124455e8867892a19346fc40b78922270c05b8ada8b5f2994248c96d10d213842d7849114ea1f6e08088628b5f1f6c4e8896d10d2138426e85af0fb619342488101092e219425b85650f320e3c367891f10cd21a64cc896c90bb193464a45af92da21a455384910202125c499894d09c212dc42e88a7071e16ba4a6c869107a24cc4348aa7129a25b2499c7db10d22a9c4dc48698922125c434866b0cae28940ae87db126629d44ab4933892e19ac32b8a2502ba26e2494c15d093e2dcc19788d50a0a147428d8349003e009c5938424923b31a45308932904305744108b7290d325b42488869020224744c5892910ba197c2708dac92e73b342aa4869892225b43ed810110d224763f1815d104121a648e886909c225ca4b6c1730fb6275c32687c3164a30524a9c17313ad208628e87aa8fb7043424846d583b607ac01440b782ba235405b895289231b5441087db12da2bf441e849112d225165078aa313a11246269864b0a6612444a2899a8923255c24a864b124a1244496496d8fb6208436a8afd153e03fc4b68ae702be19cc460496d953e14cc4b689fb0cbe2bbc6e24afd954e20823edc8210daa02245688ec715a203fc54f88a313f2138432f87db15df073c70a48218daa192c5cd88209557192c2d486d91c6a1eb46eb82d917f224b2410c64b148e254471a85a90f5a1b6441089af03a22a8c6da8f9713f2138456688a30cce25c610389709043192c71a87ad0e6a2aac4fc80ff0cd6228c0d6835f06622082555cdc916991b560b980890daa2c3a553c15d11aa02de0ae8027065e0d0c5b9849f0a36141405b8e2308491b560b9896f02e62c6c0b986d50c9a25144eb4a9b8cd625c2532c17316011b560b986d51601254e0ae86f5067a0bec159815d0f5623245b946d594ca254c54d81730da9229625085430e191b561598b1b15d6385437a86d5037e090413682d106d11b560aa849501fe231c4528aad0daa2a24426834108d52a6e1598a9a92a729944a981730c9a2aac5534ae9894231a2555c2b30cb205746b686f5067a0ba424f8a2492a705cc53289530c9a2a9e57585650da203fc74588c692a70acc0ae8d6d0f560cc44648503080a19343ec8952953f0cfc17c866b12412a6e0ae86f51c2929960b98ad68eeb1dd46d549c189a626663268eb492e7193454d89728dbf1b7c36045538dce2cf430e855292db12542698f6a92c719343de86a316c9254e52c8e350e6a0d7c0d680ff117d25264a289ac90430bec49044918cbe12423edc66f1b86392a379c5c91dfd1ab6356855482e71bcc0b9808915e51bce379817315f91bce32681730de620843ed894a904319342b186a51de22082379c6f302e627340e889c29243341c5a448218b4a24f2379c64d13822d5236ac39709b232b2353c0231241162e3268c9082e705cc256c3171bb507ce34b82b3061e398c16941738112266436a817314a62b840f98a9f1612272c32884ad161a167c53e86a712122b1c08088ba895b272c3288e350f3e36c44b141f395c203fc0868953158d05ce0f988210daa07cc0b986f30c9a158c3528949095a25b42cf858b12861a9c4a844ad8de61b540f98173133219342b186a5129210245778ae90b3e162c2568a6f03a20e542aa494993422a9c555894903a2167c2aa858b14ca2abe1cb8a8e9043168458c46f3933205cc379458b8c9a1f6a0b9c1f30daa162c410810d01fe2abc5c688c51182228c2cf8172971b043432687c31c5e2f5c2cf8909150a29bc2048aee955f168455548218b1603fc4cc810d11522084559458b81fe1b544cc8aae83e71b544cc858b03e6193444b894912d21024390838f07321f544a848978c9a204a0f9c99903e61bce5c689568b1719345218a4914b610243908aef071e1f5452341f38daa26645db810d01fe19342c581f31292) (ReplayFast.packedGroup 6 0x2a242798f890ee50b6604482bf862e371a05ac08908f602d415f865705721a0c24b866b178a042c25b8f7111920e9439542bf85b225a400a82d9057e1a9c4e8871d83a21c72353cad109b603fc46042bf816a0b643358089057e1a9c58b42bf802a02d433582d9057e1dd432687db139e07445f647db8d4e02223bac64d1256261a16cc0b5002a1f6c16c89510112135c23a8942895f04ac1828ec085b3022416c84af14ea135c23a8996895f136c07f88c509b6225c44242d985b214cc4d781d11b8a188476742d98cd60224257882505f60b62257c2b9148e12bc3ba47db8fb602d433580890d4e19342b186a501123bc443547db816a19ac0448ad70d4f1a5477a42d992420d2c1a480b6857f022415f80ff15ae11d42ad42bf8d2a318205ac01501121a9c05a8475057e250c27187da857f005435380b5021a022423a8a75132e138c080886e816b1a9c43280b505b225a4326853312a2249449689570cbe31d205ac8650d4e00544a282bf016a135c4cb8f9d13d1216643a84d709b6216243ac93909c6216a432c6a7002a0afc07f885d90ba135c26d889290bb29bc3e7c4e311451a9e3f187cf16361a9c4eb47cf81121a0c4da890110ba1f8c4b485a50f9e193449f89428f9f246c49382a70f9d21760448683136a24043f185a510ba21944e88a8510cf074465148658b4a29d4326893f132d217605a8ad0803f0cbc00f88d48fc7005408682bf10ea2b5c07f855b918e13645444485959e22fc26c8a82857f11d4044401581121a0c00a8657057e1a7434887e30ba61a0c04486570d3a1a4424b84810a5a12dc23984850c1a20f42ad88668fc700542ff82be8d4f25bc7ce8a128bff1a0c04486570d3a240434842bf857e234442e86a7002a191408582bf0572040425b82c10c7219342ff87e3077a1fa61bd87e589961ee426247e38c8a12dc15c810b07461fa448945ff87561fb42ff472b9a02152a353c2bf11a21a9a379c65f14211a9e15f885d002a1bcc4e885330d4e195c341810b092e19ac25b8f71071e34842a88dc30e551bce15f885d13350b2e1c787d4857f217400a86570112243c34c86f30596191415282bf057212dc080810b071e16840fa831d1a921f944468d8f1b2218043f1896703a2273a3f1c409136e236c4aa460182ba1412165c0150cae022448786990de61a0c24b810b096e0b2c335872d09020ef2165c85d0d06005432b890f01121a64379810b092e12dc48e838f02021f8c3538691063a12042968d350a5220f44dd8601023e2ce448a81311b223654668825f10ca345403d89d7089e1bf4165491d8b3e198c57d47e3811212640ae88d5004e1f8a00fc01f1901243e42e890f002a2c6c24b84b713ae0e3c59282ca921f022434189b50ba60054480c4410fa91f8e3f18c3f0a09239e05780ad06a92326341891c914f0804179488d928e07444cf488b88e62cd2432c90f139d2176086801490a71c7c3374807803e09023b4c30b1755154e2a987c2802b266400a46c98daa0b4a257c1cf10b90b663af8088802b022400a82a50c620acc16c86c90d321bcc445886513ae12bc4b38aa515ca07441cc880717ea1da2257c8530902184459284ae8c230e64308485392aa2a440e88852911702244a78acf151a26b42408a6d072a236a432c15d090a3b6a364c01505b218c434188650ba61a443648ad715d6364c1cc8aac8d93022434e82b90c8a1b22432c0890ebe0ae4159886515d6364c1cb886b88ea2a22432c94f135a2a8c4fb46c982ba2ecc28a8a0085b3022415c82b30ebe0b642d286c915a10b6604482b90ebe0acc15285a50f9e219416c8495125232b41cb894285b30b644ab4865937212546568397132d1f3e4d78ecf03a22542364cae7092a1b2216cc1d110d607444af89e0816b26bc7ce89f8802b022400a80b50ebe1f3c4328ae5092a0b62433c0bf06820dba432c015016a1f3c044875f10c91f3e00a80b515ad1d7e2888b72816b022434189931369005600a80b48d5b25ac0e889d28b5f19344a4894e816b02d456b8aa710ce2baa257c6ad100d02d656b88670b5e2baa00ac6a701121a5405a81f306321f3c29681550a2e11f408b8019002a09041a08984816b02246e38307016a022434a86631b8e1a0c4da8653095e21d423a84450a5a05f4480888b09261b263268df1072e1b22257c0b50b5e022434a86630d06371c329887508ea14b4283883d0f56051c480888b0926223465684af072e1d7c4fe893a911b32b425783970eca1d7c35287711c9613cc0e8898e816b02246e3830701691ebe1838dc6816b022434a86631b8e1a0c5c08653114e0cbc0aa84750a5a203c28b847d016e2dec11c89011116128405a804712a2223452387af11cd229e3418b8106622544446cad50e6e291a445c6470996326c2b587f890eb02241898dc690d70e5c4b9486595d6271c556485d85f60b4a421c20f05e520f60aa88c88f9f022434189b5088a05f23d7c1cf03a226bc18982d28c230e5c53142d9959e397455241738bae258a05bc47d08da02fa044c0b701122bcc30886390c8a05cc05b80890f5e040416c888b096e3dc408583a312250b66044861105720acc0b980b705b11ebe044861105720acc0b980b710b91846308883d0f9e02243d78173016e040442184e110ea25d44354843811202dc0b982d90f9f)) (q (ReplayFast.packedGroup 6 0x14243bd4d8f90ea0bc26c6c12f1dd135f60618e0a9aeb010408c4d49809204625fac04517e9059607681649a8f035c4e34d2993f2288c1998a469a43006401383be9a3f14dc7474d11892e1c32472c669040e0ac47244733850a1cca46dcdb71c5636ba384c5cf11c9093612688db0e11343e69781351a21342e0b881b09a0f112c1e74b9f8b962e7a668c25d1d4a2dea667c025094a2c362828b0d09fd332e014816312b105d62e783b702e90b2615682c8997b195432b8c410e72311265dc2150b0132d67ae84ea995b16042d34ca38c262fda3b5ce910ed50cd619a8a62993f10ec0698457091532560dc8c8d84c207ea63ac20904593186315862f18870fdc2624c3f8d1630d628c852c985f1a2c0cf852c982b30546438c5d07d208ac5a74c1587ca0fac62f822b16a5302e32c86530cae263432a888703a22ff65628f8115e129ce26b8bfc94d329cc7c08a6897fb137455a4bf58caa195c3974bd78a2e3c8255bcbd70d1614b428c8470913b2adc270889c915b134c26d88ac9163134c26d88b097af18ac317805900ba132a5e9c0e10af92f3635380289783141408d84fe8ebb00643ae415181960542462c8c500512ede20d8d8c92bf06644af4bb5893e249a155c2ab0591264e24b85f18cd604ac26540398072264a021c043180114d6494837d00550e4624b8bb483ab012425b401188d217c2003c24b0022001c37f8ef30b7a02140ea8535072239a25d9c43b173701046004b8d85f61f222f1c5e3164107fe13381fe800b114c0024b8181860192399cdaf06661cca5b9c22906e12d561688370969b00bc03145f184fe17c238ac5db0e292d2665e813b026a34525a2cb45027604d46874b45997604dc6654b3d9a0208fa59cc381077907f60b481fc966b05bc65447bb81be1eea593c37908960f22592c02d00c52c6605680bb0915185622b86149613005c5844323855e0c8a586c19902c92c2601283bc8d97009c01282c30e5919f633e86ca95fb17144da4afb833a3772577c03b022d215e42b8a4d110a069c477485790ae24140d288b490af06b40d4885692ef0df44bb4ae79e9208b2572c41b0a092b660958144959f03cc01445538c9a154a42fc681173d216e322863909911426284885f09a6216a3bdc94f12b61354430450989c2136c4a541538a12054c73f877a9583127425b4aab83da0be2553c42109fd2a9625184ca85f30be43e44aa38d522d9251fcdfb147d2a7e21d8c349527172c7c24a91847608bc0444a83809e2ff2533c5771bbd29962288f5684eb09d405f4a6388960de41e347c587d610bc3e241cd848608fc0e684488377148c0c381ba9487039c2be4a339abe0b746c34a1f81960192382c45303721c1250ac3150289284632e8bbc9403323471849fd8c8618d417949f1998e159c66749e78126276a192c5d10649186e2dc861a93cb17345e04085818e02124f1c5c31db1278634a852c92571a0c49549d38cca1a544f246e181861b823d2c69d0f491c162b38705104d20de03c883693a33e0c04449cf8c9e302a4e3c03b00e927062ea85f8877701241dd4299810e0a624dfc0b9017617c24ddc12d136f132c48f84c8934b04b417948c590ea23124cdc2e90c8d266607880289327033c04c4991892a12c24c7c19f06a5262e27f8505142a066405f4915825205123d3c9150f4d261e0be80e1190926160248116901f203c52f4979805205644ac497389420e324b8c2b90fc522463358890851f0974147824692db14445b6426b9cae09aa4b5c66717a5258e28f88f112bf067c197495584d6395c015448582b612124a6c49f1df525263488f4b02f9251e136823e928b02b454949419b262baa49dc19501ce04c249cc19702d90d461a8817d1256038478f8049005624ce1be80289257009c011868102da3a1c05d892996de00aa493c389084524564df84dd12291f5e32887d6924b18d436680ff098a067407b8130923f11941f0480f946e0ccc50942db901e0b6a48ec9770a09246e0ab8500922b277c4f184d313cd078e07b81e2921f19a443a864692030ccc51948db8d4616b2468c37b111903ae17980eb0c8d232605780ad06a523163358bd28bcb179411f489781ee00a2449c93d09a624e2446c2b5056e00a2444c64b0e3e2d1243ac2bb10e9221e4a0895b09a2253a43ec0bb07c121d615e802890db116c244486b82f60272433c867110e1384533486789b6134c444429d80a60a72432c99110da2b6455d48258cd6128c15e86468eeb1dd4293c5271581203e51e8a430726291a403c12903411f8e3358e488fb704ac17647a793e227da3baca8915ae134458042db94be295c5238a4905b6391a3afcd871aea0d6c69a472b866621f2353c0e317a517fe070817c8b5f03a426544f3817e021c78c4485894e14021a0c9a51c610b661a087a683e7171433f8de4816b22a426c8a70803f005405a801f01121a74296883d08ea11b423e85ff03e6135c40780b706820b620f9c0890d3a14b441e846d08fa07cc16cc36f04da201c5bd41f388ea0d0440a80b6803f022400a80b508ea17fc00f81f305b22b3c4b389cf10ce2a0a0f9c1f301fe121200fc089016a1a74296875f107a141c23a846d08fa17fc3f182d9003e18c456b8eff15d6111424a817d1512051c1cb8e2d09e5007e044875f003e16bc0a38aeb092a) (q (ReplayFast.packedGroup 6 0x12da426c0090212225a41fce550b4d1c161ba8704861b0c345b4481583de0972408c5c916b91fee34e83708ea717243a947ed8d323ae202bce9f0d6a287a004c00900ae20fc2c988148a5310144754057942221342d28d151422015c004852906260c1c3fd87ed001220443268f8a9a2b28442ce859b0a511f4e0498e1880b314c473340579f26016402b81450fa528ce5198d149f27016402b8b489f23172c7044f8d8c9a3a22752c3151d492cf61078cac8eaf112413c8b3c803b009400e8757171905360a68b6299cf01dc03d8ce689ef13dc23089269ce319ac26586cd0c7a19144624da18c9a193c56248c5912223126a9c4a7094a00a26a1c30d06d12b2e5658d4909dd0b7609c8d4283f3368473882ee831f063c16e8d5303f13996065804f04ca114c73248e9815a02ec24748e191c223a249ec4d709a624f25e6c05700762f327c4c49f0991266e56b84d5160105961a789130f5503b643a899a8167059407680b3199e22327c2c0d9091d2e9e7468ba714c53e0e1cc89bd1d793e0604985d105153b9e2988ee69eff01c41164f7b892e12dc4c98f7b07213df60398ad89d6702147598ede9ef70dec48f4f75892e264c7ad837b096d3dce4c983f30fa9241648284d311fd3dc629c8ddc9e0337642244d8d8a323632191c14d092a0c8a477c8ef0de10c8e78083229edf37b449384ca9b1f21d46c74f6d8096157439c4d1d87ee3472750c1d903ce00a238ac0cd050e1c540da48ef9d5e1cea470c8e111dd363e3358ea11b1d3dae24b8de3096d3c5e24a8df883ff063c0ff48e1866623825b6c49f16da13fa57fc5bb0c8d245e57f8f17122d2db624f8b6d13ba131a7b4c5110a593d7631c86310c7e191444c40ed81da05aa7adc0f5020a00a2685c1811a153c865df8f209d1700c474541f984ce07e2688c6571a21333e20b8cce86a31a0c1a8401f8a9a007a00ac54d00293a362258e8c855b03641564e578d3a14b25c0c69b1cad2bf633f8afc964b030c5924a9f805a2e0213ac457153d016e02d82748bc716fc2f14e6b892e07520cac1951cd53c4e0698f1292c711844b1498b893e262a075c2bd01d50a3e2e5828e929b1a044a64a61857629826b7c44908ce35ba71fc0471c7d342e0628d0a9eaf0c6c6e34e9780a2063c74b4db788ae36da7a8c32b01c224e27a5c197190137ee27d8dfa9e8f09e42dc8b508eb704dc3ad4e6f821603e424847b586f639ba2afc64b0abd17ee32587c31bce1b9c30e8ee68bbf1ed433a42838506177c2fd4f259d6a14326f8c5cb16b91a962b18df10d4a188c2a84f219dfe022275cc6551d713c6e2e88b5c930f261c12e4eff8ba23bfa786c6551ee93bf62e58de49df719342988dff1dcd3bd632b8bc89ddf07447b64d37962a2c742eb8b1a9a1f343c6664d179a6e345c09a8cd28c13173420b83a7088d0ab622e8608800f06e4029824b006601dc37f80070b7a143c0e982ad12c93b6633384ca85eb0bd40984ecf9316107c05f891b8a3a246a2a2c5410a8a091a074c0e905853b3620d8bc1094e044c024804113c53b2e22482790be5185630a88ea9d8f132c06f87e49d8308b4722c27b04111f2617f87c88dcb05340d283331c8a1b941914ebb85a618e42054df98c9e37e275ac497096e01241de802507020df41bd84c50996067409f8f1502620b940158bc4977f170c77f4865867e0ae45df46d78b82219233ec67d0dae14844ae4a018cba28042fc467d89a225421cec035073a19f40414ead872e273a755c30918213a9614f8370997304d409b8cb89d47060c0d841b7826a06da64cc8ad0a96389400c811091a33ba4769812d1931017602e88d09d37006401181129d27042407b84908f1301243c4476b88a2148c1e3876b09c93a3e1fb876c9d170fac0dd8f0d1b592c8e1f38b229d0f01040be4b239646298a742c04f04c2399273fc2010fc526c607289b09cf7145c22c84cc9cf30c4c6234e578b96161a726c0e102cd39260208f929c87010404b4e418d3230da3edc8571a6901b633382071c921f6c09589710c8a18fc31886430992132c4648465033e0f7405f890f04e201b4023822c9c7b170c7bf41498c5618cc0a44e37804e08fc12282790ff938ce2e48bc8986f19fc61b4e2d808e0be217ec2b105fa2efa715c61f1bf138a625083dd0995387e15882fd0fc5386e0f28b8c9c33174412e48ad804a006c088489d915a2272705c68d06d52da634e836c82f32da40bc4e038b9617442454d0581b237ca5a4cb491a0937f62eb85f89bbf1a0c78d83529bbb173c27747538d3638221b2c0dd0ea50ba6174836506a9375e34684471b9b034c04a424d8bae14dc126443d887a0b1a6e5c08f12f1372620a8dc58b862c826e1c43d1dc136de21c848a8c5318a435e4db596520da2432c53b09dd15fe1bd886484e7036413941f985ba07e22bcc5790afe191a139c2731e4936b6064813b00c507fe16e8d5303fd31b616e8d508c13182424748999a02091a433c18504c617722fac72d18d9118e13c84630b7217d230ac4390c2921961f98d1c875b219443383ad09c6137444c4dab85a62ad602381129463136c2708ab4926f295c5188333141524c65048a53066628ba496c937125a0ccc498472b90f21cac4424d059a6a330409c8d0492bb25bc4ae84d312a1367e5a1835b169536464ba8a128ef7) (ReplayFast.packedGroup 6 0x38aa3e2c2b11b55063601a87c482a706340a948818c82249243fc49f1d9d219e0188b2284d30334433400584d2001243cc879110d078e0f18fe082ef1a640bb4879912624f426e894a903f01243ce45278a4e136c26b887e8a4f22042718a388863172c77a415f90f2057c188810308623fdc0f2808b188e18e4322810701fe386c2c4859307ba149c26284cb0a32145c6a080bf040b0814146822c8863057c2c488790622041c62386430b260ee470d86390c8a040c2938ff707ba10c44b945278a4e27a2218c4c50a2210c2045c5d10116207a507c10f0d060acc7ee49c580763d34116497f8cce190c3e7888c92d3239412e49018fa62396146824690f3057c70d859310f1236e1ee897290f327a475b8bbd09c6197c43c489f999207ea0afc5890b1a057a439ce5b0f4d1e367ff84b68de73adc2148e5b10e514a632c84971cd603ec434415f8a520c44472815e8a53057c33482b1040e0bec179852901be1e32294c15f0b2614a20afc15f0de62ef230fc4d709c6227a0afc15f0562081c17d87e302be164c30f47cf87ba16023c6c2f903b638b44d88e2d056219a417d820705de3eec24883dd1da600444be461f8c3e14a2399c681093e21a230fc9c51e720be2294c2b10cd20bec10382ef05e6066c6ef85290a6a0cf2294c2b10cd20bec10382ef05e6066c6ef8f59119214a429ac2b10cd20bec10382f30cb204b457486d48a530bec1efc9c70459057e2c989e90c3e057c3c683df020e3f5c46d87330a6a0e5c5078d930a511e3626b873287bf3f5c1ef4733820e3f5c511895113f21ccc52383df82063ebc1868ff718ae0f747ef415f8b2627a41ef815e8f0f10a475b452993f614a44bf45358cbe19bc3d687b70a6a1b744b4890114b514d639287871de23fe20afc15f0853135c3e743df8cce125c73584b701f63b1c1ee83df0f1a10a41a785350cb2017443444298cb210a23c6c30b00ba1b2230fc59313d2401408385278a4e057e6f3861f0cbe057c4fc878d141140162c989e91d6e137427188b49fcb00941ee8fe4a0070f747f14901850a24041ae458f8b1e228a7dacfb506793fde188888d1fed400624d86c89fff0e8c7de4ffd9cae146428b848308e20b641488fa69ff708cc0144ff9944636bc5234ff7959e008c36445438a8625ca7fac19f18ad399e1888e668b5f16bc3234ff385263eba7f8c3a30fa93fbe6b68155152202fa502c65f0cba28120b0c1611fda140c322895e9fdb05842824e5d8252257c26640ab9bce187c32f865d015627ac72e8a0489e312542784feb958e136c45d49ff959a136c45e49a9959a134c57c45958b2a26a24fac9ff09a627d246dc8db1411226e518889a9fd3125c7634fe79fc2076c4264fe589421f927f1c645056e1f927f0c2d3021222327efc19f033613325a8cb5106793f7607d8fa29fb70ea47ecc2b51f793e8e32b8fa2945f3f141ee8ec691b7294c46d8a2e9faf0c4432c868305660cf40ed81eb01e612443864fd5875232227e9c6a702253f460148b9111213f3e25189ba98cb07b45c64ab985261fea458c5cf1bc913864588ab909c2227a40ac5cf10290d2e05780bd09190bb624b8d8c824f049c1a582ec80d301a463249bb8cd626ea7e6cf3b0efd22ae23f846f017d20967128824913722ac269889a9f970e8c6444fc9892e133a48dc49f12352f0624c8bc09f8f07540144fbd821e3ef27adcfc7096e0e947ad4fc789363d6a7e2ce6b077a1f527e1c87505dd3f060cf80be80db0c140364fbf9bbe24a27dec0fb0051271619f830113893eee15889a50daa0be27d6c2b31c2a076c0f58fad0cb21a0c4d8870d10d23a4c2a080fb01e63eda386c9b10e193ee625088689f6f0acc70a8fb583d61bd47d9c0e102253ec620c8dd69f5f0c543fd4fad85660c2c6234fab8a8234427c4c5111f113ea626684c707ba30ca7d3c69d06dd3e9654489e99cb627a24efc69d1ed121ce4ef84db10e517a62f385e9017d0186017806082f33404122407f80fe05e2734c64d1cd13e8e24b88689f430a34696c295017d24e649c836e968b2d146964d7b81aa01d204fc29f013d00260048d7a9ce300247384d538012354a462c00911893dd60048f749c7f002471f4ea180123a827adc0091eb503b600480ec9b1f00246c74165801205926b7c0091add39be0048e6e9d9f00247674f4b80123d2a4d8c00913611246004849090d300244344e9380123a4a468c00911a101b6004806c9b9700246e54eb180123ac22fac0090be909ce0048272921f00244874ccb8012332a5c8c0091721027e004809e958300245604acf80122b3a4bcc00912f126660048998931700244c54933801224ca0f1c00903c50b6600482d899130024644488d8012223205bc009016d222e004888a90eb002443a44f3801213ca235c00908d51b5600486d492270024489495980122562214c00908512dee0048b7a9903002464047a580121e923bfc0090efd050e004814285bf002416f4dd58012375205fc009017d11c6004847080530024014449d801212727cfc2b30622311a61bc659186d3e7632c8dbc9f33073c5c645b58b6a1a427c9c3991d113e2e29d86551c7a180c3984a7b86220cf204ec469013929b6536861114f52a9e0048d53154e00a275cc647036700240d94e6781e61b2600486c89a2b17143484897874a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc418782cf061619ac27088429103149444443718ed20dc226dc4db1169163e2a388c086e30c3c0f281db06e221340f589b10b1e022444084210c0122061b8858f061e07941b581db109a022407b8319026201741e9830b06d213347088f230ffa0cac76d458f861e07940ed8371109a01741e980f70f420dac185858f123604c444084cd0a36091421089951d95163e18781e503b60dc4426805d07a604343d0836b06161694440858f10a633244cd8ca5015e02f47108e0b1d95266e20e83690e8235ac266458f86e2043418781ed0f42163a460c44904f23292444cabb152e2bc47158af68f43164c02e407f80fe25ba1b8c30f03b607b40f281eb00ba26c41b88fad09c2044c7db85a501c2163c3d088539336231a3d0c7a115ca2bac78b8ad68f432c545878ad71c562ab22c7c1cf1112226c2cb889c834f2b0c7418adc80ff24640d3807f1559138618781db0f410dc618781db06d60c2c1b887a100ba07941678ab507b22d5434b822316e63b345a488c70b1e138444e8a010bae23022c7c8530b1e1eb25b9c30f03ca0d2c65244e189c2230a5aacdf516aa147c7a94b5581723292555c89b189e22724d9cb1b139a2c3a3d0c05d0a6b3fc47de436b843e0c3a18cc155068635b2187c30b05a60be402e821d8c720fdc7f141e38e3e38c202ec05d0c7e1a1c0f18e15043a2d5202ec30b00b907be12e85c5113101760f1805d04460be202ec76900ba03fc7f3801b03c63d2403a80af015a0a7c1b4835702fa05747a8405d83de078c32c8e5503da375431c8643056a2f34187813d09960174277868d16e50c3e01d8fd300ea0ea414f899509dd07be0f1822303dd0a8640284ca83df078c32c82d3007618e432181ef0d2e0c642868fd283df0b4c0f1803b111a0cf410c82290b4e25fc1b483dd04fe3f7c1ab41e386161e940f1853501fe0be415081ef1fb90a863b481e31556078c71682b10a6a0c2c07b8ddb1c89078e18587a5061614d40f1863f01fe3f7416981ef843e0c3a0f1c5350616078c1b582a103de03dc7af8dd501fe0b4c7f0837b0c721f921b5c69b1f210a8629a80ff03c614d41858fe703ca311c1498027004a128431c836a83c70a842cc82a113660c2c3d0853506160a840f18027128d364e01286671b252da661b808885430c2c1508b690d360dc25b4c53506162da408480f705420c3c722c6590b4e3ee47f34b698a6a03fc15b86390c8a14d41858fe71bb62da21b5c36b045a1f942bb85a68543087c150830b0a6a0b4c07f8fe101ee376c31c864516d32da43f248158faa1cb47e24535861614d440a87fa96d30f742d34815843e205241fc7d506f63f1240ac53506161fec40a82910a6a0c2c1698ce10a32066c42d481586162da429a4753923e216a29ac30b02820c2c6ed87690a6a1d4c63285a68a6b14d43a9c8150ea6401240ac8151c8a20fc40a830b0cb237a402382cf03b615ac3864de98aee08b240ac815107f1da46f49005107e191431c82b70fca040c7fb9007061618a42d34de98b1a40146f481db03d6199c32c82cf136221a40798ec69bd33eb4333830b05a6191415b87e502063fdc2628ccf1bd1210e55a88428a6b14d417c5009825228527aec79d0036247c1f08f5d09913916722900783da169a722c30b05a608b415a8e44a00b1da42434df59bea0da2722ce4506d10176024805c9ff30be4158812b0cd6210a7eec10d075a0b5a306c52d01b2183422d848a9f77385c3f28025147d23f6333811313623f4c06f856b099d214642884d909c623f27d7c67f0a821c3279bcf371d953eae33f8faa90b321647c1c94f09b221827aec0bb0e7933ae01283be99c30be419e83569973338465c8cea9b033d540fd82611b013d660038f549e9b0df47de4f258ae608b2758c4191fed388616c8e209b8b121c47482ad1d6237121b5c6970b220daa784c279047d0c3e187869706e13b0602483be97e30b4c15a836a8f431e841b449f3804a006c08947a19bea23a43d0848e8c5317341d38bf083af18a40eb481588b23e1204bc103067a19644f98815012e02bc44c4aa195422a1a1b5cec106d53bd608780749dcf3f643644ecf8762121a56fc1b9000e32324dec397137a3bc20d3c8c71602069c48c4323921628b4503832315bd37d605e8f08956b0b4c0238df487b30f643338fe309960b4c2518ab4999334dc664455d8aba3f6c1694e859ebe07bc40f4e67937a3de2352c64f0d4938ae2988f82923b2e4443a8bc48c2b18543ea4499893224741be8504921f31a4248890e97271f0c5de86e7172536ae2ea85fc9b43162469fc71f17792a2e5458097051d25ee4bd8bbd02be1c7a4bdce5b0abe25ea4f9c1ef1ebe0b4c0818d3e91f723ec4f945518aa2188e31184b09b2b0c446ca863f188d29ee0f68a7a886b102421a4d958cb2172c7cf81e5052e311c719810304ba2a2c04b4d3f874e223248ec499123a34fa447c61f111d364e1ee87e493cb2794564c10b01f22e42545c0af1eb929ae5648a8b1dce29aa673c6391fc533262f58d94991318e47f183d3111928be3338497145d315e14b85cb14b52f26170822c964719645e44ae78b9e07a46ee81dd0a7a042c6444a5b84ba0b84573418d8186063251cc2b31ccd252e3408730927b01e467349258c963682370c02d0dc1224e3318f24910f032c74246178c2e) (ReplayFast.packedGroup 6 0x252128c65904a1025602e81fd13e60d3c0e6809508e624a4460425190b637dc26686c912d61fe2108cda91441025602e834f03fa1fa45a4872b03ee27cc0e686590aba025400b80410d92191415284c70b86084204ac47d1f4a24944f98113012a0394070896d098e1a342e1852d12f622fc2838251127e2282263cdeb098e111a2aec05d069e07f43f48b490e5607dc4f98e9b039a19642ae801703d61b24322863910b6116c295848b0c1a02bc11682090aee3b1a2aec05d069e07f43f48b490e5607dc0e68659022621dc6f5855d0ba521de07289f31cf6133470784c890c33ab445047318cfe1cc242ac80f1a6e36222aece9b0cb21e741678faf0b4d07f60fe891b188d10de34a8eba83fb03ec21b84b70aba07f221bc645200107f607d81cd0cb2371c3ea838f03fa28bc43b8b490b4e39044bd88b910c2215444a864d086d21de39e8c350d322c620fec3a51dcd07360e681fd188e079415a82b310ee1e7447289c490ef07f462381e5056618e424482b5039a3ef448288770b22102c34688e514b521de2d387db8c72400a0fec1cd03fa1f6c1598fb48fb707f40e6888d00ba21dc2d083ad0fb521de02e834f12f619643f48b490e5621dc0fb859b0b2221ec0f581131c4a198c353487b85a61e743228639056e006c43e4877875a21ec43b8c7b1c9d1fa674d805d156a1cf431c82cf1fc602b43f4488d80762226111879c8fd302e44218de9061d07f602e81cd12f622240fe82b3067a1bd45a881ed0f42051c0578ef50b422d2442a88b3110622e43268dd284871fa444641fd839a043c0fe8095015e090a0fec88900ba351c0fe88c18cb21d9a109c223169108464bd872b10f622e43268da883fb0d3c0fb81fd042608440b888e091132514111894503b63ef40e6802503b607ac24e8947169223043318888928f00944748130928b0b4c48dc0fb0c8a18e415a88c11f7924163228fdb096d23063f484b6911325ec4634323843225fa0e6c1cd188e07942e282b709120c8c3ce801b0082097411882950b0e18e43228dc510fb1d4c3f2458791d21cf2244c1e50b1a315a191c1cd188e191415a8fbd0c72190c2e2830b9d8e0e0c1ed83dd1d9507360e685a10b0d073618581eb11122304191811301c200942e1805d091216440e6887d065d07362c881eb0226039401281cd0cc63b1a460c2b31c6e2232444c5870b42121a440c64d1dd907361f08f41186602f40e64587861607ac19184890b7e161c1d681db00ba1964440888d00523ebc070888910fb059443e8fde9113088c5a4821f041e21c2440c0250225161e33f8659156a191431c8643056622347f183830ead122618581ed03d6076c2d38659091222347d744898942364c2d3432386460c2c0ed8fbd091216fc0f588890a8e220421085870c061122444c67f074a3ec45ae488180ba009415989450ff51226191830b03b63ef42a385e51e9a076c2a385e5070610640f5849d091202bc11f45e58b7e179422444898a8e0e3420e848890e31d7c519887086470c2c0ed81eb03da0c8a421c0b9015a0a8a3fdc1670f551e8649d8741065d0c8e7de8547093a19fc32c82cf1f5e191c33185a686170b4c19e80e30c8a18e415a830b06451da666c83e71b390c8e3ce803b0fca3d744a38de8861f0a8c63a430b85a60c2c7ed86d686170b4c19e82b51f7a0c2c32186390c8a19fc32c830f0b7e1d5c20e84190cb20b4c32286430c720cf433f85bf0eae37b40718323015a1222191c1310a3e3f22187c2d3056a3ef416986430c72191419e867f0cb20c3c1c183dd0eae169c346850c861f339c169430d9c96313c588430b88422f02128c32315890176187830b04a21fec186829100ba01cc0a2819b043e33822c7c5630d5e17e42a9cb17139a2c2a128c30f04a213865c6820f1c3d0946128830f0f421da402e859d020e169469f8b1d1a6e2494736446b898a0dc657d84ca84a30c3c08186590cfe0dc41598a39004e151c4628371061e28e4013810313620944210858f06561412128c371061e0acc02e8a3907a639741858fad0aa60cf40e7802514f603fc7cf810702ce0cbc13b846b0b4a249427085a5124a26a44ae89051086134c1288a8e90872bcc55e8f931531154e02e8371061e28e42a383d30aa610841fe89728b1f0c2c19e821f1a85154e1b8830f0566017451c83d31cba009407f8167065e09dc2358371061e03fc02e85a5020e29ec492830b067a073c7cf855309c313844b74553861e0dc47d6810714f602aa270caad04a224621b8c30f06163fe43b48371061613843468e6289c3079418781031fee009c2c78eb10a490dc602e830f00e60c2c1b882930b262f221b8ce15061e040c7fb805d00e60c2c27083710c7219141e984c51fea0db2270ce150c72191418781031fee151c33f86590d1a1d5c7588383084210742704525869608fa270c6390c8a3dbc57d84c486d72224015430f861e0c2c1b587fa86e32e3402e830b0b262fc20a7c14f04f63c1a187c76900ba0c3c0ed81eb06e2138442183450b260d1c2d281ed021a24940e788c10c822344283846b0a4a214c6ff8aaa8a4b07b4492888103da24942a9852515e5154e0e7855291830c3c421805d03b607ac1b8859311120b3c32c88c4916b06cc46248898cfe17ac10f8c3a90870dc4335830f059e0c2c10782ee89c3)) (q (ReplayFast.packedGroup 6 0xd3c0358133058a0f641f18073098e25ec40785930421131e035809507b201bc62386430c7218fc32281030cb217147fb84c707a215422cbc469098915466f584c489f31b9c7bc43d187060f4476544c78b260f6603783d9188e0ad431c863f0c8a079432c88e5098e13e472481ee89f302bc05e8e0287b301ac03781e5188e040c7fb85a70b8a0f64263ce4904b90f662e286430c720f64590838319750f6614a85e7091502560378095188e0c3e31f88c0812b01bc04a8c470c7e017434f8f9c848b0e8432186451d620e341e883d51d950736498880f1a5218341cb85de812b01ac03781e5188e0ad4124805d069e040c09982c5012a25ec545880f090e0f8c03981cd042334dc2f58d4f19b600bc03386b70b7a2eec1708d68839b01ac03781e5012a311c15a81031516164c24341798b2e174c562409580de07942e28095052e09742c68a191791025603785c5188e18fc02e869f1c1101be04a85a10b320254037847b00ba01ac08380950422168c7d283b9124a0d3c122897b039a203c1ec859718e205e2122c06f012a087632c8e408423163404a41cd92f6203c187409580d6040c04a81cd03da18a47fb41cd80d601bc04a8211020e07346e3805d12f6249469b896f163a17f452f421182063ac410e8ff703b6151c24441cd8b2201740358095039a25ec0838925101e164c1878107124a1f0c71786e712f6203c7d28211039e273458d42438a222db2108c92505a60a942638210839b040c7588541043a076c244409580d6040c32c809503da0b4c07986450c7e18e432182b50486091204ac06f1b8e025458780ab9cb6282204ac06b00de041c04a80ab039a10dc2d283d9839e0ade32687c3139a380437387f514d507364bd864d0f861b9c58d8ad71f2a2ab2055c09500d6041c0e685a50156073c32687c30dce38044408c4f0c3a189427c8de70c2217ea055c1cd0b4a01ac04a864d0206041c16982a5056e1f0c3738e2f01560f642a8861189560e643088ec509f2396c4f54611919613e433089ec87b3169430b40ab81562b5c7418aea839b01bc6e385a7012b01ac083805d012a16442c9864d12f61f0c71786e7101e3e942cb8b130c9a0b4c1528551042102562c9806b020e16447d2809503990ade32282b707b102560e780950c2e135c3088e00839b01742c88fa500d6041c326810305a603cc32283d90f8638bc0e6861709ae1844258849515d5185e4fc8e5b15ad183640784d70bf7396c4fc41cd87723e941a781cd101e165c6cc4095812a165c700406f80de3ce42fd41798cb20b4c322863902f1131e1cb8550843b19fc16981030c8a18e4321821c80df01bc0358e730cc61a34263860d03b607ac567460d85a603cc08182b50051131e33f8659004e009400d8547094208fc1ec8757017202f41c18ed483fb1084252838c80df01bc02e81fd039e07b449284c712f6203c18787c30dce392c58d44c7898e01ac30681fc861f28b450382af061d131e0fe806f098e07b40e786170b2619be4928b0f0f861b9c7008c4f09f1185e26385931a7d131e0fe81ed039e01bc7d284c70c2e19ba372cccf159d19be4928b1b0f862c3c3738f6715ad155662785551621185e3378616898f185c2c6806f098d19be33f88c08c2f07f40f681cf0cde26cc0fe861700d519be0fe806b12f6185e243860d83d6076c75884890a8e2b3a244c5c31e1211220fec4890b4607f42fdc2d3056a09120fec48900d60b4c322810301e60f6403982d3056a18e4322810300ba164c0fe8ff70abb0f4c262448985a60a9402e806f091216644928fa50aba203c108830f0eea3ab22e9c393072e2a722cbc395072e2a322aec58d098f1c7c4398de689130b4c15a86430c720a9431f864500d6040c079806f0912131c2438629159d131e02e880f124a3e9426382110f861b9c58d8ef1161d131e10e8486891319644bd821d04863e9443981cc87b32c342108ff6861f36a451642438dae17044998756843b196475885c30ead07363258e350f5a02543378617158d02562fd8ead151d01be083806b80ba01ac04a806f05660cf40f581cd12be0acc3d08f5280df01ac2d2806f043a311a037c06b0b460254035806f03d60c3c12183d91a7e231a187c09500de07b40f581cf00ba0d3c035824307b20c3c1118d0e861f24c44078597126d01be187809500d61674492879d00de1fa41ec8e350f5a231c7cb88bc861f01ac04a879d00de1fa45a442519e56226a121cc89156907f60fe851f1c2202f418741fd817202b4187409580d602540ed81eb093a1e3204ac06b05a6043c644406b812a271c0358889012a271c035822305a603ec3228639048612da0e6c2b31f661eaa04ac1cd1b8e025415987a1067a07ac341805d03fa044c4f980e10f56257c12841fd812a1a0c32c8767012a0cf40ed81eb093a3ef444b81ed145e169a04ac05d039a07f404a8c4703ca1224322863f0c720adc4f984c710b614643f28465123e08146968de8898f3a1421b8fa50f3a010440f834f0cb224ec39e896d017207bc14084c70aba361c49285d3180e230a2e9cc07111d15766c384e310a2136452289f714421b9455844c78e562384498880f09c634a41cb8d2719f605c469d44738d2a102a04ac1fd13e602540f682d30b32191431c85890fd21d4c763409583fa27cc0e68ec11b8e) (ReplayFast.packedGroup 6 0x10c19e806b00de01c42d282b301fe1e847f383d3099a02544bd8213118d02564af823b08e101c6021833d00e201bc0f68dc70b4d010e0378dc700e2010c2f5805d12f60d3c42a404380de371c0358fe700d6025407b82d303d6076c07f8c4700de09f413f83d308ea010c15684cd0a3226aa156c93b02f909fe035809505a607ac07b867f03da391213ec511154d025603580ff00d601bc32286391b8e01c43218fe7003632242d385c1061501c6035865900e21a0c159833d1fce07ac07b8fb880e301ac03880f705a607ac0ed858900de371c02e859304460d3c32c8faf1c8a25ec40781f680e301ac07f806b0fb63f9a037c06f056601ac7f380ff0f42311c0448547012a01c42df8449048a258c1c184cc848b057425284210a0901c6037806b0566311c0448fe70a8e1a0c32c821100e108fe05e8b4084231284611407180de0cf40f68683056601ac08680ff03b607ac7f38c470112151c11182110b4e083c10f805d0f42073c32c83d30942191c32d8a91099a257c1aa8b4910e201c446342118cb21c3204ac0950b4a0254037806b0566311c044868300ba19642d1869f0b690256035806f012a168402e85910342084422e8fee84231d5413f8b40812b01ac03782b3188e017432c80950c062da204ac69f1e42121a037c06b1fce0844037806b0b4216342cc827d012a25ec11f838f021a24945878e89162908fe108806b04fa017403785a3012a25ec12285990b423e941a78659021a2c3c56b839718e21d9a04ac01b004a009c3fe8095084208fa13ec58d04f908fe11f80af017202644d5424580ba16642d185a11f4a16344078937126204343068d29105e391a108c21100d6009c03787fd1c6e0794480421180ba08444bd806f069e121c2d2859310a908460378547042211242e280270a490846035841d0842009413a848d015a26aa037c06b00de08441228fe706f60ad2122c06b1fce01ac0378211004e0e1c12282ad07a60f7479d876c855b178c2f2827d83ca03fc2d18c56848b01bc013827d00ba0d3c03582110056091415685710bd50ab62d283870422119c32c83dd034237bc765868d1ce6198c4e38805059e08b2122c06f048a0f742f5424580de0dec122825183da1b5a122c06f0ae20f4c2d3421187063f9a037c05d069e01bc108802b04a217241224251842201bc0358251055a16442f542ad8b360ad4024810d055a16941df42ad804e0e041d0848903ca0ab43e942b593ce38dc7f3425180ba0844035806f0cb21a7c39885eb04a203fc0358fe706fe364a128c06b0a863f9a108c06f0422168403580ff00d601740378fe7083225ec086880f0422168c2e4834f075a31fc122c6031c1108460358fe7083225ec20b80250bd626fc122859100ba0d3c407869f04223822122c16d087e05f2108c63f03ee088c1694205945629341998a02834302bc05885f280df181403740958a8e1792037c06f090d01c6128889c80df11741a585930be501ae03782b30d0619640358a3900e220141c281a1012a00947cf805d040a1ff45a880b90ff612fc27f420580e201bc0358a3905661a0c32c8c9b00de01ac51c8071070a068427f805d00d601bc51c80710cb20acc0128683100a15ec23387fb0172182a04bca6914e62ff2038c1a100de01ac51c80250566017403888eb1cba1fea038c1a1012a01bc19e81cf00d628e4012802714f6041c1598683020619644d8886900e216941d08925071a168c2a3820480e301bc03581031472009415981a1012a041c7cf805d012e18d43318973071e08440388e5d0ff63ca405f823b0eea25ec4e78ad684230174035810300de3e7c51c8095012e009c4d881a1004a0acc72e87fb09fe130c0a241a1812a01bc0358a39004a3e7c159810300ba3ac420b8b5101721fea04bc02713620acc34186591e661cb426286471bae151c5a880af0d2217246f9409580d6025c0d085a500de0cf40e78107020629ec4928a39004a009c159868300ba19644d88869012a168c3fd88eb084208164bd8d370b1d07f601286cd099a25cc4af857d0f5506860d0812900dd068604b8dc700de01ac53d8fd70b4d025e03780970253196446940b38b4a121a04bc06f00d628e47cf805d06962d442a3848707fa0fdc0fe802505661fec04ac3d31cb901be035810300de311c32286390c8602542cc85890b9e3d7c7fb837d06f6025c5dc85971d95025e0f28c47056a18e431f864511ca025a04ac06b00de079462382b5020602542d085a5086e02cc04586e51fee311c31c864508d60f6c24740b380de079404a8c470b4a0ad40598ebb0d1a091c05780b9017a390c66840b380d6040c03781e50b8a311c31c8643020e02547fb859105c208c42d083b901661124210841d02522864114825c825308b414a8b7b02523dba059c6430c8a16e446f85f2812b01bc623863f0cb202541088e33016611d42d340b380d601bc0f28095188e084408180b3056a397c1918205122a02da059c06b020601bc04a8c470c7e08447fb86591c66174412285a700ba01ac03781e5020e0254623821102063fdc3fe80b301160d3c2f483d903423c921ecc63f1fee196471985d1048a3ac431c864504aa276c3978550834304f428c81a0842302540378c47056a07940358211052e36542e5825d0462163450c8c74842301bc0f2824900ba))) (q (q (ReplayFast.packedGroup 6 0xdac2fa415f81f6043c158867f03662f12075c007056201c432c82410cd2081c0af867f0a8203ac57486c884833adc120825084ff333c2a5894c8483090400382b100e2196407f810304fe1a0c19e8a3903b602e46a9866b055b20142f8427f800e040c12085eb0562017432c866b05fa387c09580f3119220241008e71005230ec40242419d6e0904128ca1113fd091600b80e5025a26ec46882f11b1e263a120c67f000e0ac432c81030476076c07988b484772e34003421d89c2001a0fec15f0cfe15045e241cd8f32169a0d2c4691d9504a65028bbc81532ef432e865f13e901c617d8007800e166402e8043025201c4189880f1262001c2c681cc80e307f400381a50d320174094834f00860c4c58780a9186e17240388b1b155a1ca43548b311d0210144758aea815302a459141fd800e069410e897a834b01740218313025206944bd880f062208ec0fe8b00847701740218313034a25ec52f41fd946e231c50981ad0e4636ba0f2cefb1629074e1d68a291781073638f8f9a834b19fc4608006825304a400340b991aa3934037c0b90481001e021831300de25ec58e8043062601bc4bd8b1b000e34dc58a8537039a16b2003c589000d01be02e806f000e16742c4825100860e3c1898311034a203c5448a37162a231c52f8a13055e198419087270e4a1ba4375873505c60d7c09a813707dd01be021831300de2c740d2cda1000d01be00382510092017411e8237071e16742c4804306260c4403781d3126600a41d4837f15ae27cc30081a483a70e3c07d80e501c2387456b8ae5034b156c4a0406f80921c7c71887b30f6e1abc36e806f034a24cc4e08bb8834b0acc07b80e1065e0cc40d2406f80920e3c51e888509c601bc01483a9074e27cc12282da80df03ec53f8a46800f001c4bd804306262c74021831300de001c4bd8d3716362c545878b65039b1e543cf8dfc834f05cc52c4007800e01740218313039a07940e981fd163a203c58781a712dd07f611a8534834b0d741af828510c6069446641e5839a01740218313124a074c51b8a5f142616a436d8dae83a701bc69f41cd846e074c0868043062607f456b805d00860c4c0fe8b0f124a001c32c81cd03c9084e1cc88cf1d7907360e68bbe83fb01bc38f80430626249433841f787a613320e9c2b300de001c0218311062601743d081d3047a3ef47ff83d303f9074e49281d308ea34fc56b8b0f03cb1f0c3738e2f155a0e643118ebc83a7249442b8d3f12de2c745e18a5e839b11d434f41a78b16297a037c593000f010c18985a7008608ac00381cd0086089c32c82cd021a042407b8ec106fa25547dc4007839a0174021800700de25ec0f28249021a158418982c5044e085c3e981a7069e3e94407817919aa352c6b28d77177606e4130889e834f010c0e6800702120b3432c86831d2608cc386406f82120b3432c82351f5d005606c826d0545001e0e68043059a0174003897b062604340e985210622089c54488c7002a0d3c407821303ee0b34168816f0cb201bc6a68cd91c0e12f468c80611a7100563d0897b118e0ad400a8b45161629441428960800f073407b810900860b34168805d062604347d281d306221964113821704fe0d3c2a0867f0cce1ccc3238493000e25f42ea81a7101e01ba0d3c429034d001e33f85410cce191c1a789250ac215c422c84bd097214b43468b21124e2ecc11d8007055a3e0c10988c30e6e220a11dc72b0c1a08ec49642ad924a001c30f85270e6e21620d3c6750f661abc3d687610bf22b540d38397063d09fe08485410cfe196411e870c84273e0c26c8ad30e6e2912003cd671af2353413081b903f6001c21d8cf8839b010c10b8221044e074c188831300ba0b340e68213069e3eac4bd880f03ee14a211dccb9198a092c5a2421380ba010c189831103a6089c1108217059a073408780fb0425073616685610cb2249404a823b069e3e940e681f700de15ac2b885751fa60104156827f02f2352c6cd8d651aee3d6467a427f9f4a249413f8b0f163624fc56b427f869e3e940e681f7012a01bc2b585751fa6010432389250b86097425e827f10b20ad44618c9111050ab63c38fa484773a6c1668659055a1e8411d42ad8de61a0c15688c7059e3bfc2e8852b04ba010447e42cf9f4a1e8446a8fb300820ad46628cb9168a092c4b3894f137a2582156cfa50f421a0c11b85c31bd60ab446382b589b22b5a156c4cd04ff3e942b88b21193e09fc43088b884ff331465c8b45049625ba11dcb190f56393428884cd0aea3e220e9c0430626169c021822b0ac2010c189805d0d3e0c4432c82270442085c243823b03a63bfc34f86590ac208ec0e98f211d361cc412080af017a123a0e9c3ad05ae1a7c32c82c5069e3e940e9816f1c121cc44bd880f1ace35e46a68cd90dc2111467c41d3869e24940e68d671af234e46a68cd904c206e401781fb0dfe3a7c00385bd0d6a33e40e98151049204d478e873d1a3108ee507869f092e0d3c32c82cd01f6043c398897b101e07dc43442138d063e8a04ac9f31d8101c64bd8a3714be36bc509406f80e201bc3b440719b2e33541f48d9880df0fac1f28cd680d7260c2234043808604a402185a300de010c23d805d00de371c03881ed1f4a01ac32c80431c8225ec407810d069e0ee40bc8d8280e3010c18782d28087) (ReplayFast.packedGroup 6 0x106624b8a611ee901ae0358486871b0af44d2438582160e121afc5c306be10641c644298832279a20ec2bd01be0fba1cccaad07322b5a126c24d155d0fbe10387f087b30aec73f43d58572243a1e8c23506d50e5631f86311b790e2e33f8d14870f191446243859f962b021aec09306ba05f20d2c1a508910dc620c8028813b0c3c320809c864303f4078832086d71214553410382062a521b1c23500510d7e1ea83d086bb03844c24357844220ca145c981130a0a2a191c63316cd0c863fe831f847a00a2188c5490a8e25e402483108627111c2018f48862315242a385c31b9616ec223430f8836180204ec67f083638f45db815d02c20272135c26b19390c3611e89788617199c2678641042e25f217ec64d03a23702178c0070abe08ec17889ca85f70e6425842f1800e0bc42af89a085e3001c2af864b1c6a0bbc3d683950682164c4cb42e38abe0b8a177c64b17250b8e0038ec31f350b8629881d111010b6e2c9859485a701cc06b848a85a3075425b8b0902210b360128fce856f126c44b42af8d0219fc70b802b033e1a0c138898f06c618fc26086331e7e0d5a156c0070e950a8633f8f8a84d70f9c6474251965205f2126c399072a29ba11dc5890475091605681551dc205f211dc0070c96157c71a87ad068108767bd81ec84233cdc22e8f00841b125c1d489bb04170edc1d4891c84071a9c56541f98e1a00a432283dd099d07b67358497115a26ec08841eb860208b20efc1751fa9076e1498c3a839b2b246ee41a7846221fa06ac0d504b9057e65a87b0821f098c1ad87148207134c26d40ff8cd6191c26582e7005503ee33f8eb881731cb403840a98ad61b3204acdb917621322038c1c311b101be0548eb680bb1904224404385a6077c7de401d95e2242c0d48a50800f001c00e82b10cb2017433382fb040e0bbc3f8812f1bbe2ba409686c8803b196400e83131b8e010c7f3806f0d060acc1088e7900e101be00e8313008601746e38fe70036009c33185a10cb2001c15887c91dee1694343820f118a20141778e05119237ca021c01d0cc60c4c32c80950d060acc19e81db03d626c40038043055a28e2021c23b000e0ac4021801d0cc60c4c0814043803a0c4c021849701f6225c364401d808601bc32c80b90d060acc0038e1b18ca2e340ed81eb118a03fc00e81b3003e2c3a07fc0b9000e2e340f581db0cb20acc34188c505f619ac6328e1b00860b34412854b071617d46eb86910b9203fc107897081ff07344f940f38bae394205cc04300ba196404a800705f60ac407f8b8d0cd6042407b81db01721724079884d1362168c03f8fdd118a17d4799880505423814223846f025e21aa079c47b008502e602e806f01720b340038b8d039e386c6328925034e1f0c2a986e7061a2c0c4b08b07050a093205cc10d012b001c70d82b105f6025433581f8812b001c15882fb00ba03cc0af823b03d63a6c4f98245022501c62a38088808701c402185a11b8e02ca03fc20d043a01d2021c071008601fc5c681cf18ca0434037866e80ff01c432c80950d060acc19e8c4703b607b40f580b91aa6010c33588c504061bd42a5880500fe043a101c09500e2010c157833c820f19f44ad40b980e202541598c47067a076c05c82af0085040e1078202812b01c404a81031efa010a081c071008619ac03f8251040502560388043012a0b3408182cd020e01c4021809500fe19ac158865904061f243e28ab5041a082c412826b05e1080e02182b1156a0bca083c06f012a01fc13f82cd00e2010c7cc820280ff01c403f87d500863ffc0ed8b8c80ff125c0388043056201fc2cd850d0d0e07545e28b390fa901fe15b80710086041c02e8e1b056201bc32c809b18ca169c168807e856f01c4021866b0562196433f8c65102909fe0bc8a6c84072c3c3268dff0aa9074e56284d515e1069e52e8a51034e2952037c06f1c36001a075c0291362037c264406f80de0256632800680df03ac2c680070cd601c404a833d05620b3437a80e103b6196434180eb00de17d43ea81d280df19ac4908349067a076c037888b0111074e1668007012a01c43358683067a0ac437a80e103d6076c0148659100a26c4087c5f11f65025600380eb00e2074c04a8107021a1e6433585c90562196408780fb1a8e373410183a5088e2e347998613041e09ac177420380521b541008202843b2324177409581d6074c23d800701d6074c2e482b100e219b404a80ff05a6168c10e860f1c1108761118fdc812b03ac0e985c9059a001c038821d0b460ac402e865913e63a6c04a827f048a0a2c02081128207040c5c642038c2608b20e9c2cd000e0ac407580710cda017432c8203021a19ac24b810705a20adc07d82db03a61b243ea837b06e23b4a16dc5a301d50b4633586991ed21f5417685a3058e2054167cddf00550ade083805d0b46192c6f3865d117a295c540890915f1080e00382cd0476073c07581030b463adc15b8fea8207076c32c82fd1c3e080c105820d04d6209433582b100ba196408182fd0256263c46289b100520e1c26742cd8476001c03882af84a207ac0ed867f0562196433588c505e6151c09686d484a3083c11d40f381e6040c33f82b10cb2387c10088b48483035c11641fd9efe02fa075c007056203ac0fe800701d62e340ed80fb0cd60ac432c87d51e9a)) (q (ReplayFast.packedGroup 6 0x35f21e8c4c11ac10ed606f80071ae90eae6ae833b1ab2068c1f183f70806357c6ad8cc70062298c3a686bf1b5a34aa1caccc701ce019a19dc3fd0345003e7488ea9078e003c090418d81be00ec09e818c834700fc0d18d5f000e26341d6896512ea0a943f187a68347304434981a3010237ca0d1c66d0102304434981a3198e00ec03a813d0a1613320d1cd611abe068c6ac80e700620fac69583398a461a146d641a38676356c6af8395198e0ce40738443087233b40d18d5c86730cec6ad83e9007e039c04083bb06fa35740d18a6319da1d2419c85db1a5605bc0dd886d1ac10e5619d8049010201d409e84cd007e357c0408df30b421dd21bccaa10bd6358a1b9c0071a910cee01f833580921cbc1bd85890ff100fe01f87d483170fe4663403f87fa00fc60e8c1f031500fe040803f1ab611643ea83ab1f0e3782192c24b02bd00fe3ea8d5f01ce110c21c8ced1aba00fc0d781e9827a047a01fc4391aba112c221877d19da34ac02a8d5f085a12a40408d0d03d203641f4803e81b334ac68680e701ea04040a28223045235146aa80850d8a1b0475782690e7603646ab41e986f2039c3b58a63174e35843a484e908b6147c70681990e7634920d7ccc703470fa41bc844b1eee2c92073c0e71a55062e3b38486807f00fc66340e7831604cc0738cc7023e037c09980e7198e001c3ea8aee8343001c08a418d800e045a0c5cd5f026e3432060c007023102567268d248103034c06b8ced198e06343d880951ac6035c66380810182357a06ccca91a4903061f583e91ab215fc6ad40819abe1adc77986b51d2202546b180d7198e034c676802d1a5603646aa80c1015a06840d18d5b03d20ff46ac8a651ac20c94040818b049206ba192c16f02e2349407087cc83d302546b18c1b0c0a07a20d7cf471a89068e04a8d63070634720d0cd5d066a356c04a8d630c0a15c40d0418d81ae331c69580e78276357a04acd5f012a356406c8d5504ca035c663804f01a633b401680771a5603041f58dad0d6a039c6b08455030e1772073c0c101b2035c0698ced1a5602546ac8cc7005a0fac6d681a30d76176c35b8ef31e1604ec0278d55016202bc60e8c1f01ce34940b88181031a020c04081af178e3574216824906b6114c27b8ca51aae356c193838307ee1c02073c6b71de61ad404a8d5901b2355413280d7198e013c0698ced005a01dc69580c1064a09a42ee8d5703063434073833b085e357427d832b03290cee59a8082864b030406c80d701a633b469580951ab2068c0588c1d183e114c2278d5b1aba0e0c79784791866383c25c856b0d4e38fa0d1c6bd0e2e1adc7798f0b1aaa0994663804f1a8a02140c5824b085e05bc0b882871aba34940d180e1178e15f422a8d60812b03646aa826501ae331c02780d319da00b403b8d2b0182307460f80951ab6114c6af83e91b5a1ad435b86bd1d2217747798717030e06040c18d611a4a34341928d450316092c358432581ce130c25d83c706e638fa04ac3f101620dec7078de101b2355413280d7198e034c676802d00ee34ac6af813b012a13046868325089e357421c8dd90a22121c2c18934864b060c06086c2812b035c6638d2b1abe04ec06c8d5504ca013c0698ced00ee03040568d610a4611540c38759067605bc0b884e9012a34920f7cf8f1d19050e04989e3064a106c3408e3d046a1904321862d0c6a08c457281430bea07ba1aec62d1c790c960ad84a715c9027604e80888647171412e808d07a1023e04783b5088d03ce29b80f283d339b454341db8b9e18f433f86330c7618fc34085890b3207a42f5857b03b600ac21e825d0452089c0a041db8c7e18cc34181db1876377c1a78ea7044e3cf20e6c5cf0caa024c0e68dbd1b7e0e54191863b06a207a42bd41cd864a1a1c46e80e10852024c32a81cd03820e9c30489e71e660cb435c8c78839b237407084290fa6073425e83ed172237741d38229005208cc1ae44bd8fa609b446e80e1064a1a1c214865502ba127c44c432591ba18dc0f487d304da0c940ab814308263e820a1c14309fd0c9646e80e10c6a0c940f48ddd074e00a411987d304520734214835d832a001c113814506b910a6214853b064a0d8a214c3a70851127634186b91ca50d7646e80e10126173c1ae828b093a057425e4595880a1c8200fc233047a007a2c7c3011895162e21c8db70eba2c2479845818a0e11343bb457b8caa13bc34486468aeb203c17189308ab71b7c041455788b63f0221fc64d087d07f604f81fc8aab00a443a88a6879b1e4c1e68d8b0ace35622a9c3010f491546180833f06d20c0410a89028a93067c64045438caa3f420f8c591123d0786718865d150107060f881e10051040e081885281d30704074454180aa01ec2258edc8a7f09842ab45358996133424f8e1087ab1a0c1ea452b837e001c0fa430f8d02170c1878bb70c5e37aa294c5331b762f2c3b945278bae2a8a292c34f0055138600b8cea88473ccc21144db815e1ea226ac5ff15dd131e22e85f280c301845d04337866e1602228cd5b08a2358225fc4610a3d12f62e786d712d112762e7853f03c213ba0bac64102ea127220cc4190f950e36335838c839b0ec40e644b197ae02fa239c66508e5128629b8e508927195c244c4191ef5119e22f8d6e887f193c32889a6886f171421081a506d5) (q (ReplayFast.packedGroup 6 0xec686800f1ab2357c001803f0a42039c35d85e1006a1f546a08cc707d6139c0078d591abe000c01d8d0d0faa350466383eb000e045409589e8806b00d41fb8d5a8077003c6ac80e700760384692804300be331c018876f0729017e01d80e501c6009401a8d5b183a307c22c83f90e01010e07280e3004a00d46ad8c1d183e0f8c031403b801e35646af800300860fac01d4043823a003c00180831a4a010c01dc03b198d010e695800f1ab2357c001803f0a42039c040805f00e6051435d85db1a1633b40208e611c86044c08882b71fb2010a041c0951ac206446af811d001e3564001803f0a42039c695803b198e0514018807306721ad435d8ea90bc2048c27282d5095225ec041816b1d9a0bc201dc03b0faa030204ac11d001e000c4ec811b096e020c0a2803b0181020e08a8113008e0cf2039c0311b5900d601a800f0fa900d6001807319da00d41da8d0c806b047401a8081000601cc6768e610ba20f0c01f8c1d183e37ac26640738786000c01f852101ce01cc68684cd0a2214647268d2b012a3492039c035007e11d4007807d08f6357c6ac83e50006039c6a08083198e357422380c30896170c58f856106f100d66af800301ce02047218ced00e6357401a8d0d1a8206ba01ac0731aba112c04080031c8633b40078d59085e00d41ba8d5f07ca00fc29080e70f262e9c3a2874909d2176470685e103420e7c39d84e71a4a0b8c0708e4d024e05aa039c0810006390c67683c3007e148407380831a1a01cc2288d2b012a2f4c692409591de342a041cd5f001e35641f2800301ce35046638b250d6a3a445328d6114860d92039cd5f001e35641f2803f0a42039c3c987490bc20bc4273400f9abe000c07380731ab63c4c67680831aba06bc05280731ab6020c6ae844b00063c4c676803f0a42039c0f48d0d1a560314007817111d6133428c8094814b01cc6ad80831aba112c0018f1319da01dc02a80491abe00fc29080e7183a307c1f48cc703d2047c11182291a1a001c6958d451aaa060c019824b021e1e2c6ab81711a4a3cd40cb8e4d01b22dd4289842d0ece0b4a041c0731ab6357c0408083198e0fa40408083198e0df421c80031e2633b40738b250d76178405284a907fa0eea052cd5f007e148407384e481070df421c8dd907fe0eec51485991b6d01ce039837b0092000c60e8c1f1bc20dcc25a8e07039600a2039c00300e63c4c676407381be34340708d250312036c01f852101ce048475786f10345018e22c8700800701cc6ac800319da34ac0bd8d25030200fc0b7852101ce020c6638031019206c43788f0b00c60fac6af4083800633b40bd8d25008205bc01f8081183a307c041845907f201d409e8d0d014a02642f6848a814b03742908c1d183e10ec2228d5d1bd63584276844d02a5020e0018ced008200fc0408c1d183e356c0418475088a01d46f5813d0999020e0398d591abe000c6768d2b02f634940c0804102de00fc0408c1d183e02642f68cab0a42039c0408d55019a06c43788ed714ca358422d8403091501ce0018ced1a5605ec6928181008205bc01f8081183a307c2218ee3014a17b40398cc704520ffc0f48d5f1aaa122c68680cd08b603743ad8d6080e7356c29080e7019206c43788f0b00e635145a683e91abd01ce12c8ee280070cd46928d2b0006331c0398d59009200fc6af80c302de14840738081010602946ad83e9164a1aec2ed81b1037606146b08d5708b63d2a052c3f108b20292041c02d0186307460f842d0882020c6f586c71ac2176c0dd433580fa20c2052c48b1bc2160c3da400f83063a8c00786ec800701cc6ac83ff023e040400183351ab5000e0398d5903d234340b780e7007e148405283ff1a563a8c3778ef30de23abc376818300a2047c08080810f4a01dc60f812100061e2c0418249085a0eec1dc837d0fda3574245844b017a11742ee82a31ac609946aa407380e602960628d2a80e7357c1c780731a1a02941b2833b198d0d96692803f0a42039c1f58b250d76176c0d1cd0b1a55062e6f684c4814b01cc686838f02de00fc29080e7183a307c695818b1ab60f941ba81a3085a10bc6ae833b198e3a2c5928d610d6a1aec6f584fb1d22176c38d81b10b6602941e6433b8faa06320d1c03501ce0fb41ce8cc7095206320c5cd2b00e6343401a816f007e1484073818b085a020c36385db0362061c1e8418b9a5600d40b7803f0a42039c040818b01061b1c2ed81b1030e06146b08d5708ca3d2a0c5c42f03163572039c03502de039c0d187490d8e01cc0418d5b085a10bc6ae8ded09d2062c692818906c9062e772845902de00fc0408c1d1e5e35846958e411d16062c24541a382de00fc29080e70bb63a8c695407386ea0f941e583c714c615842298d5d08c6358a01fc0e703460f8c19d8d59075600fc0b78073085a10ec676803507da100c66343ed964a030c3e040738756115c040848d183a307c3b3403f8756020401f843b1c8500fe0d1803f07da331c03981a087db0cec6ac81a307ee356c1f18ced01ce2c9435a8e911abe29946b086bd0e2e1adc779805f0756115c01f808107da3514214848d085a35f404282491aaa2dec421819d000e285408a44298bee184c3028d551ac6099476f43ed8346039c1d58457007e020402383e3000e16742d18119091a008c21681f50492) (ReplayFast.packedGroup 6 0x195c1c58b5d02c600aa034c65717021a6c14d8a931271012e78d803d1e1a224a01ec5930b4a005c01e82e30095010e1a7804280971f541c78188807b16943ea83af000e005c09487511391005e00b8069007a1f54025800703b20e140f0403d813a0484038803d012a169c34d8df0812b1a1c2c7403d802e088432b84970cd606c404a809d002e01c4034803d0172070c0238ac0807b1a0c01e814080e3005c0f3801700e2081c07f407180e202547d140ff84420e32038c017044608840a04069813a025424b8993072211940348f7b07ba01c41578929096e3a642218fc480e3264c24b86570af22a6a034c39113261194080812b002e027404a81b10cd6125c32b8799024a0f4c03882af1252392474c401780d21f547b9801700d202743ae8f74802f01a409587990faa0ecc00b4069892e04b43ea81cb025a1f54335849700d20fcc2654069892e04b403480ff025e06c43cc87d50746042c07c80290cae19ac4bb82cf1a0103fe24b84b703aa07b2034c1b100d204b404a81c7013a2f1417c8c99070a07243ea8401052607aa034c1c705f204b43cc8095036219ac24b86570d1218ec34084b703aa0b1c0f0802b05320d1c1a280bf09620f5c45784c501fe0bac7e680691875071e2c9812d838e027409685d1092e0254344865718d23f120e3c09d025a04842e585a6825b071c00c801b0362027402089690b62152c12e812d0ada089c4fe41c7825a1f5400bc09d012a19ac24b84cb1dd20dec232891f077a005c340892904ee35ac0cf80b6802f125c32b8bc5121e39bc00b412d812a06c433584970cae04b43ea804901aa071c39681e883db001c0f041c78d02071c1be8a3e838f050478a802a813b16747358095092e076c04e8bc50a7a0b3448e4121812a06c424b86570faa071c1d883a9075e0484343863b0d0214342c282c7005603fc17386f68243071c3ea8095092e027409041c7812a19ac24b865703da04ac755830905e61a1c0e38f7483db125c0ea87d5012a06c400381e103da1a1c31d86810a1a07bc049835083df19ac24b86571d6a0b1c1f980fe83db025433586570faa1cb424b81d5000e078407c81e99a0200a20f0c0170221074e4b289d6812b1f540f08e6b05760af40e9802906f6264c1d282b1036219ac24b8095093211aa0f0ce6b05760af40e9802907460dec4c983a50c7e082c158866b092e195c26282d10a2e17b4043848a83a739ac15e82b9056206c424b81d31b1a185478c81111fe612bc036821c83a739ac15d82bd005207840e983a3090d078615d81b105720a3c15e81d30c7e19ac24b86571d420e8c26d889883a7125c02d41cb87e63b4a0d8c497000e06c415d82bd1cd6072c49980290706264c7a741cb800e06c432182bb057a39ac0dd82b90b8a19ac24b8657089208c401487d506f60e8c2f8838b1da6132c0888469025e074c2e28643039611220e9c51109e5072e303848683770dc40148f5b115a0e944f340d59e92035403a41b18cfe2f140758e6b036503ae24b80f9002e12da011c3f51549005e00b812d0cd606ea00bc1b1094604b415e8025002e008c3358007022a195c55280eb03da1194103841d05ee0c040cf8fbf1c0d06ee1f98aa483630c14096838d004a005c011866b154a03ac2328a66835f35cc6c2835b1a65068e119808883430b64197404587720efc0228e18832f127c6dc4191894616ba0c5c3a106bd06267c68b14826b346c66e81351a79060666182dd1a1105c6003831c82d7137c26c8abc81931a5406441638d021272039c3eb00e5058618283d882a70c0c43241278bce3722091c38308be2dbc37d407f8cce07e201ec03d00fd04861d7820c823f06e46c0411b805e1b0a089ca3103a5043e1f1885881cf1a1c24440e581ca29f202bc02f00ae14fa072c59b0ca22a242c487bf03c1038611b834e81bb19442b240d985260cfc180836881931a5c1024091901e018e6c38d8507d23332010c53d09dd002630780910b9200240318020813b19545f240638d0202740ae830f01b10086004809100420a84023852a80431a042e48091001238242cc8063004203246fd80d98d2218c437a40c98122166400486810b9238240318b5d0191008634085c91c1200846e784fe8193172423b8db31dd6111a02dc2b71f8d002634085c90012106c048805b0d22032431888d50472257c45540c98d0223e202dc68109f61a4432c80208013172434086910b9213a4216862f1fda13fc064844708de11fc455805b16f6002412f85f70b1a378406c8bf718aa312460b8c45037207bc41340d981b230b45b88c2917e63a3436f808481b3036406e8eb316fd03760dc80dd0dfe1c444138edf171d03765cc8ef31d1a02145c240d998263024602845308190326317850502c6180432b86591ae9024604880c8818b3d6c4564091852e031420b85c91d42024412e40c5818a105c2098023002e0b04665895f08fe3202062c0c5019102460488ffa8193058411788aa818b08dc003802081873d2426a40c18caa22c2052c1470f45025602080e102f60442041c2931b6902065da818a80c7009c00d81f480bf27c46694043901e34ba01fc32b1d7d00ee22c803b0e061db201dc4451c06300201ac6f904d21c3a007c58d1865000e00780350faa00ec686800f1ab2357c0018d41198e0fac0398d2a806b))))) (q (q (q (ReplayFast.packedGroup 6 0x2bac38e801712ad01de1f180751566195c0738eaa80e319b4003807080eb001c03885a500ea001c4dc407594e20e5c48840719372157c575401b8ae2169a005c181026e04ec65f40018002006c3d68e310cba21042c48071000220ec38e800a80e31f9c000801b0f5a01c4718865d108219d400b882909ae164c40b407180361eb400088230ffd00fe2e1841508ba112200dc6ab0003002c048880d003601e40008e7510690006162884f0002035405c401b80021f7a005c0070fed00064278091007e001c40680010b4201dc3f387f710921944127400180f6002c03b80950002006c5c181210f79002e03a801b0002002c05e80bb06a601c4071867f082a03fa005c66300360004329800b174601c463c8d0301c619fc57f40718036000404a807900f601dc6728071101a200c416882906662cb43ff87790db6338c6bf82ff0fed002e00d80010c361ae411a80a30ffa213400540a38002249c6f68f0500eb025403a819902f901d6000801b012a12fc331865300f601dc5c3893d18f203bc323851f00ee01ec05e846908ca15144208a2719de085c679406982aa237200dc01b11ba000400d868300d2194c7908439046e0cb47c086771e6501a60e689e7071e08dc4238c271075006e0868001812a2bd4000400b900601d43fb4001800207340058681173e050c13c8591098d002e03d883b0fb2211a000c09502fa01ec005809500ee055c5d18cf719d21a045cf812306b6056c03880950ca601ec03b800b19e633c412b8c190cf20002005c8f100d2042a000c49f0d0201ec03b84ff19e633c4680822504da32dc123807b00ee33a4118898b046a1714000800b0052213407e8295130d002e00d854711b610da000c00b0002028c03d8077009206cc01481a506f6158467e83cf0e9a1afc67f83e91b5901a60d38235052a01a204ac17b1032049434985cb1be2217c03c807b105a02544144125812604340bd82751c25048e03c880116c6001c3f54121905a3be43b8807900f613d45d68802821b01e403d8077103a01c4416882908662d64596410b9dca23c427e8f0481ff06546f686530cc60f1426784230176340a01fc10b15fa00fc07f40e38d7210ac0b6403f80f601dc3418681103200fc0718b86807f206449586810d06024c01f8247005602f4213410b81fe3cb440c40ff800e02e2071c42b02c503560b4881881731f844da409597de2cb2048c4ad109d01d603c8b6280d30c8c023836a80c71c74177838f0faa001c3368bbd1d6e197416d898c809b195c1d68c66807b195c01e80430faa39ac02685cf11ae0ea42cc80630cfe14ec1b1823701c625ac121821080c7018c00b804d11ae1f5401e861512f616641d48e6b00862c647b580751c9a1cf409f8069021625640488a8880d316246f04063809a005c46b87d50c2a0b1c03485cf0cae37aa026c04d08f601343ea8439002e01a402685d10cae37ac03140698d061492031cf6b0a5a037c343804d007a125c32b805b0b4e199c680404d8faa018c00b8171027e013401e849701063b642d385cb052e3d0a031c043007a005c32b80690faa2c2404189ef012a02e406a810b01fe018c7d240ff91d603fa085c23f11ce122a07fcb1902ce35b43d582a503a5018e1a7880f00c5035600b8657086205dc29240b992f60b8c720823714fa0d3c498806380ea018a04ac03d126a0e044f78043002e195c04a80b901aa25ec2e2838b0892180c34f40d5803a079404e40b98b1a121a04ec8f7148206a454b409594fa0b8c53b88f3035228ea041c37b126901a601e8069107e34ca034c03d00d22f6c01e8017086234d403a8cc107d23e9203acd47027a035c73d848a80d3121c32b8bdb0ecd01367248043808600f40388497021612dc04180f90366013411a81df0b4d013604a810d008603e400b8fab046a0b0a021c095007a0404034810b00ea01c400b804d02e225ec463834f101e361c666813b0085013604a8083092e12dc01e804d021a01c400b8657013a1b2c1d4880a813b125c02680f90216195c0148d01009a00f404e80c102923f1204ec083002e00f40808587092e12dc6f1808300d23c4401e8df2812b020c07c8071021600f400b8ffb092e12dc08080f907520dec40587e4810701343ee407580ea033c0be404d820200f400b84970d0218cc33f8ec71f7600ac72c8741138e1324157877f009901c6080803d002e125c32b8663095a3b1c03886830c7e0d3c091802a80e31f540808017092e198c763837b01f2042c32b81e880d3040400b84970cae24ec08580f902f601a433187d509960d441bd81e880d3043407c810b020200f400b84970cae020c0348667092201c46bd8141013901c600b8083021603e4034849100e236d44bd809501721a0c4078c5a8173042c07c84910cce043400b84970cae0276688809d1a020b0a04ec10b0cce04047f28912812b3c7c1a783291a2101a6034803d012a2b9c2d3409580d200f42d3808301f2042c0808017127600f42e783a90382035411d8b49118d020e080801702e205ec1498b2906de1a341ab407180d205ec32b85c50716020c34f807106ce3d0a041c0f9021606cc2e2867f00d2043408080171276195c3ea8e7b046e08d41618029037609f44528f3680e3195c1c580690d3e005c04140698b9603e40348017069a01c434387dc80e3) (ReplayFast.packedGroup 6 0x4ec06586550ca6195c32c818506b606ac47681b5148e05bc269801d03a22622009c6530caa169c23a842d07ee0f8c031804d169e2cdc5a58b5316760334131818500de01541ba8b2b08762d5c2258541000201ec76b873f17322c9c1cf8173081d0016031804d0caa194c2d383e307ee01cc04f8015000a2d3c59b8b4b16a62cec6cf805506ea2d1c10b8b3f037202043898f0f0026354463680db05aa2cbc09f87b88103098c0d5814104922e6c59540058ca619542d383f707c6192406580650d7a1c5c0028057980a2ffc5e781850df204ec0778e6c800b195432985a707c6032c03286b51d3e0054345836f000a2f745ec821717a2015c63682d501022e52002c6550ca6169c1f180cb00ca1af438b86bb0bb60fdc04d8c7318b2085c6108057000a098416a8c830e8604fc5d28077089617bc63b409b8276032c32a86530cae098c0c2835b11da06d4523814102de1484269809b003a0274255854f0425027e5ad8c7d193a2fac0658263030a02e4229844b196217bc653409b98de2df447681ab02de092404d4073802a1a2c1b7806318822d0c6268bd5187a2fdc03986b51d3e30e410b8c171aa231b416a8b9d010304fc3a1404d809a2d3c01b8b3a80df195c32986550b4e0f8c00a868f00fa092c042825d0d8a3c2c54f8b5b0ef6041c5a3830500dd01b632a865307fa169a031c22100c5019e32a86570e71018e0318c5d168e195c1fe8f6d01ca317c1f48c6680c7018c5a3820f0006019c1fb80e507d6319a033c0151872032c63586550c5a18ac3298b3d18be0f8c002406380362d1c62f83e701ca164c2f78b47002a30e4065886718c5006e32a865307ee006a030cc5d08862dda026c031005e300a00ac215002a0a44031804d017601b2026c015013e018c2c98613002a013418a87a511d1013603185930452005414f82910d160134290821f044e2fec5a3806706da2f640b787c700c1019e32b865902290056031858d002a0204031806701c2164c61f88e881c30a341aa4081844e018c0338c59049218c43298081101e0cbc129825516ee056c0b180e1045208545a38bfb0ac2000c13381b903f6164c37f84871de610b427540e1828603820b1c6550ca62c3a0adc6530cae2b5a0a1c59300c5038632a86570cb203941cb8c5d077213846a4828d02aa02da040c6550ca625ec11b814280cf020409780630c62019a040c62b0c620204138826f1e890206031820700db18b43158273066d019e11383ee809b194c113804c80c718c43298227042a08a403380630fc62d1c4638bd90276319a031c61300c609b40b1808100da038442183548103184c32986550b4e18ac3178def18a60f5c262406d8ca6019c031822700da203c62c406d82c61a3c31684490c26089c10a806304da056c036862b0c6218bc410832f046e258c0ac81550546132417a80b1064202020b1c0670ca6184c11385eb1a6e31aa0adc613044e018c033806d0502194c3248bd9180e245a036c6530caa184c55b85a680cf194c32a8613043e08a410a82270b4e09b455b86530caa169c31880670fc6044c63340678cae0f8c32a82e317f6000c5a3806d005e06e43d6871918ce28c447d80671d2a075a089c6570ca6040a031c6530caa184c11385a705220a4c089815b18ce2adc32a86571136018c284415b8ca61954309829104520854113821f02b6169a089c6550c26194c2d38281043e089c10a822905220a4c089815ba01218ac31781fd07ae0b7c26241138caa194c2d386570cb2231c5fd8ab702b6272456281130251056e32c86530d5a192460341578cae06320a4c0490e5d050e2ba8c5881cb055c5408007132e039400389970ca2052454281430ac616842938a868293052411b8007132e0aa450d4149829229f40ad82e11285056e003899682af16440a141498b36050e54489e902462a220a0c0c704960a1a096c21718cd048626b8120808b36cc022406d80da078a094c9650c4e37e2010c3a90041049611981748183076c06041239ba201b611d806d0faa0e3c71886210c3a001c4b28e691395048626e8abc80db38c4310806d12ca048a036c1210cea164c036885c8247001c1a041218aa619d4718865d0cda1dd42c989a882371954101410d81221fca01ac62d0caa32b2000c0010069042e000811a81ff00043ac40ef80023992071c0011d2d035600088868173000454140b580021d3a051c00105390256000819281230004287407b80023d9203cc0011db9004e000801280ef000437e407586ba252a038c1d11d3901662688eac809701c4575804b0b4a29c2025c05915d6012c2cd8ae0809701e4025800700ee26e2025c04b15d6016603d8eb68097001c4dc807b0b362b8402c86951b8e3bdc2c8822b13f62b8c16b82a700ea3bbc559804b12ad0166454859b15c2001c4dc807b15b601642568a490faa0e3c5ef8783172d01662cd8ae100f62acc1cb84b30b221d9402c8ae280f701ec57080910b362baa048c07b04762b8203dc3e30a9a01ec45480b509c6137c5598aeb15b61a542c886630faa224c77b8fe90a5a0e9448f407b80f601e44fd407b860a01ec575865313a6199456d840b09a21a1c20c8ab280f7135c55981611ee901e616a8079000e26e42c8807515c62acc03d82cb1ef101ee3c786d91d2901e61718aea80ef01d455989fb00ee)) (q (ReplayFast.packedGroup 6 0x195c006800508f60ee45d4800117c2060c0398605192e099409c80cb08ca18ac2888f6f1916113c051810b184a083c601400d8c56002432b86530c5e0004072800f07d200742658655012e19644c683ad07d600c4747814501a60034020887880630024072800f00020fa400e83eb000a181431586570ca618bc2658655012e19644c680e502d600540068879006232f40338ba9192e3174132804117c210ec04980451915007632b8653075a130409f8c5e801f00240078b2f00660132007c01516860014004811d0c0a2d8413280510002116c315800f0a4230fc288847b166e3dbc066813703062d5c22780b5106e03fc06d801d1665003e004801516860014072811d001e2d3c3028b6104ca2d1c32a86530cae19640b5898d012e04840bc8b3714ea21e401880410876024c5ab80458232113c06d80b4808300543478f4280630054347804111c5003e32a862b0cae18bc0a484ca80132d6c00a8c4d001200140078001001200143028cb1194e113c2608baf04ca319c1108c0d00ee2faa00ec16f02cd002607286550cae002400e402d81ca195432b801d87720072004c0e5003a327432a865709c210b40008005002a18ac3178c4d08f610e422180cb194e2e2401684cb15f613a40048b0d1d1a05bc2ad40018c5618bc00084c4803b305413540018d1614b400e800500a63184022860500ae0194647803100aa116403183830b020094315804f0bee18bc2648217186201b478a8c7d00022faa036c13301aa061c5f540658c56194c32b862f075a04fc26440638b1a0f82022cc610caa195c0a4401d98c203940298005002a195432b8c4d07d201cc62283b906f63db4651847b008a007202accaf002a314463080e500a6001432a865707d60fa46498ca10772110c7b6842d08f62e2c02a8c0e80af318407280530caa195c63383eb07d231740a48c5e80ab05ac19240538c5618bc264803316b6013600a8b43000a194c32b868f0cb2037c40d8c851656097459d824b0ef6043c24080e4806704fc5a3402f8b460392009c59301c90016315862f000a116402b400580aa0f8c0028063002630341fe83f7191e00bc019812d186100ce64e862b0c5e1c140328cb08027004c02a806300da01bc1fe804d00f60f8c03c86b51d223a7c03a83e3002a00cc6228c1718820dd4029403387c6325401986a1184901ee0318055002601b403783fd009a0f8c10b80790d6a3a4462f86a118b901e600a8dad143e2f5203ac3e3180a1a84601406f87ee0152036c05507ee01bc002806d0c5618bc2628fdf0996158403c80050ca601d469b840718d501d66b5868b0ca6195c31780750696123408185f11d4a0d5203cc00500c61a2c31781131ad617c403c88e712f601d42464079802a18ac345862f062a3a9416c814f045901be0028055090615245af406d8ac218ac31780658f0a1312009c05507ee004c315862f00af116c262401380aa0fdc1fe8063000a0f8c2c9875516c201940094055800a018c00a86550d16194c32480e50b4e158402a8b4316b62cec0368b4f07ca2d4c22c8577167e015c56f8b2b01a609dc2ab852c80db2cec5ad80151686195432b868f0772110c216825d16560074042846d08fa1b146178f0f017e325413d8b3e80ab195432980630b4e1584072805500da30341f5806f180501b632a865300c6169c2b0805500da01be024806680db039400286550ca6018c2d3856100aa15c42bb806d07d601cc6128c951d3e1ad4037406d88b2013c00a8649189a32c461880cb04ca047c56f8f0f1712034c64f8ca7089e01e40bf8c8080ab039400a86550cae1924036807b00a9019610b8b46806700546228c95185100160028593006500be1f18561002a2d6c6268c9d07fa00bc0658c8f00ca0dd435a8e911d3e0f242298cb10ae630c4029c1b9014d00ce02980050ac2018c00a86550cae1924072806d00662d6c02acc4d193a0f9c64783b908862e246338adf042e30c2019c0e500c6005432a865700f62d0c5a58b5304c601541f28b4f077210e4221842d16ae2cac2258033018e092c0508185166d01ee07280150caa194c32b868f07d60fa46438c450772110c216825d16fe092c0af8133021d01b659d8c0507d23032029c0630caa195c1fb80e500a62cec60683eb0292300a029c00507ee15dc2b8805300d901ce00a8b4307d63102029c0e5002a195432b805316860fac0a48c4080a7001407285610caa195c324805307ba3b0403983eb167e2b7c59540738c92309456f8b7c80a700540318de901ca327c5fa804d00a630941f58b3e80a71a3c31684490ac218c432b865900a606e464686ff1d3e1ad40378b4f16962d5c1bb809101b601cc4bd825b103501ce329865715ae136446381ff027e2cba037c6530cae054427182b480db005400283f70ae215dc2b0864916b6313463e8cb11862032c1318f5515be3c3c73b8b89193e329c227809501c632bc2608bae80af0054324848f090e022c069801d189a30c456f8b88803b039432b812118150016002862b0caa194c3178c430b4d004e5a78b5316761c1459f400580c601b402686550ca619242d383e307ee01cc04f800508ea004c06580650d6e1aec35e8ef30bb61c5c02b80cb085a0054345836f010a01bc00e8be117c62dac21d886717cd01be6378c7316f210ec4338c76803b) (ReplayFast.packedGroup 6 0x54200fc005003e190432186350089007e018801f026e016200fc031006a001400f804b107a05f4743870b1c46050c6408958803f00c401a80050c8a04cc37a88d5084a007c711802f02fa370c2774035828205b2018c683006a00140448a910062052402c815108d20172018c0050112004411e868302fa3a1c4bc8029010a04b406f80f10a92067c0a88107019e16ec02382e916910046099814502a1001601d8005007a08dc1178139005e00ec00881350306027c0aa81470c9a20ac05b80c2802304e40178043002235b41978237012a0a9404f853311ba01fc41c87968023237401d80691d0e00140cf80110c8a1eac119803080233a1c09c802f046e027c2998043002203dc04a86b300fd0046341803b00c604e40028069046e067c0088043005e3fec03e80770f560d5431c8643056609ec04a87cf0276027a03bc09f0a6601dc081807f0f2e03fc27c407d8076001401e40698076001401e88dd02fa01a403e8139008600bc11b809f0a6601fc3cb879b1c5e1b3c4c8843501c101fe73e80c280d300ec03f813901f601a41a4847080d300ec743807f00d200143d581650c72157203fc139005e066c46e8e87010e3fec07b80f900fe0252043c03b1d0e1a0c0318139004e009403981f70b4d01fe05a80ff122101a61198e87136101566d18da509da349a021c17d007602340438043028204fc04e4043810a012c0998ffa807700ec0618139005e193402a8069024a010c0a880ff0b2901a601d8237013e030c2048139005e030c3268721008603fa02ac237026a051c01d8139005e027c02180c3016a03fc0b5403b80aa01a411b869f000e237402180930ba201fc01d41398b1204e42cc8007012a08dc04f81cd0277040c077817f018504e62cc81390d0604d40bd8f0d0d3e04fc0a0817d010e027209cc181026a05ec1178f11027204ec05f4183892a02d20c0c10b046e16642b080ef013e14dc0e6870900fa16b43cd80c30d9e3d8a0bdc13500b202140258641071205ea0bfc6b31a3d05ee2e78ffb038201242774059826a0162034c22f00d222aa0bcc0bb0162119a0bbce95013505d615f87a50602026c00382bf12ea02520abc46102ad05ce473823f091d05c61d78ece80eb19ac03a416f824a00720b6c125009505ae24a852881cb0f9c072416987d203920b3c3eb01c9058e26c80e482bf0f94072415d89a203920adc4e90a3d055e274842682a713a40b6404b8a02012a0a8c5050095053e20d804a8293107c02541458842012a0a1c41700950506289804a827f1454025413b8a36012a09cc51d009504de288804a826b05740254133894a012a096c4a70095049624f804a82471a04025412180920782018c63d006101ee1bf807a823f199c714408f8b9a023a08ece130a3d046624d895280e7124403941158a8e062a052cdd3014a38e2089ca75005d043e0038094818b009c062410b8b12040a017c02f161d01fe017807e820f00bc4634103805e2c5207fc02f073103ee017827e81df00bc69b40ed805e212a073c02f142d038e0178a5c81c300bc54640db805e267a06ac02f1481034e0178aa8819b00bc4d640cb805e297a063c02f1639030e0178aac818300bc51b40b9805e2c0205ac02f15ad02ae017892e814f00bc51a40a3805e2462050c02f1245027e0178b1a813b08bc05f409b805e284a04bc02f12dd025601789d681230f6c208897281170cac4d14085890a012a03ac683057200ca017c123005d0166281804a807705640ae828a803b13fc025401580b20392005c39301c90016060804315723fcc1498fa7080e0c5c34e858f000e0014005801d0772030c13f828900ea0944043808d0916001c06183b9062e09fc14485170076117418585a680171a742c78ff300160b8c5048ac71176197c33989df0095002e55c8317161e3fcc46385a3052602147d38e57002a101c0b783591ffa004400383fd0b2634dc04581350302002c691839b036e337a045ca21055226b2042c22b1571004e1cb801281030ae4341812514f101fe03f81531b2101fe00389d680f712d476040018002064203cc00101cd00ee000803a80ef00041ea407580023bf2039c00100fd01be00080fa80db00047d74067800205da032c0010ec5018e00085ec80c300047384057800203b202ac0011e41014e000878880a300044e8404f80022242026c0011291011e00086a6808b000451240418002379201ac0010d2100ce0008646806300043208386805f08ec00e402d849a039200ec2e30155006e00080470559001600081f30d3a17440028dbd012623744958f1f043625a200ac00103e5003e26f80e4801b0e5c0174009872e0392002ceff0003000432b818d0002003400480e5001e001400080150caa195c6358c3904ca007462f83e518ba006c11183b90bee2fec2168eb300c1007600080d7003a11641118bfb0002086400181b9026618ac3178157174213240c7854918b100766a3800080370014000862b0ca6086401a400f800208ac633400d8c5618bc1fd84ca800b0014004c22b00010016000840308ba000406b8605002a30e432a86530c92122c111801b0b4e2fec62f82190ac2000c56f8c9516ee01843838c9f06ea1d346838c62800300042d180048003000400684c100110036006800f000a11ec01640098012039400783eb0caa))) (q (q (ReplayFast.packedGroup 6 0xce00b80030b362af45798009000616447c68af8802300440128ac68023001c0018011157a371c1838a1d135d00c61838002802300840018031148e06a43268007135e16942c88acd02960a144a880f315a208dc5118e3b029a141c00840318006168456a402f8ab2046a015c0091ccd00a60048618804b166c00140238b4a000a010c4ad0005007e4228486803b007400f8cd702ce367200fc15f01ca336200ecd9919aa05a46cb401b832e1eaa009c1af02be1d7a006c591000500162d08003802e043c15480c10ca216a436c8005000603640bb40058196003405a8005012e30ac3578db0800b0014060800705520252006c0c7016a001c04a8911016a1664006802e80230494025801d13ba3ea2005c15d096500160088067000e02e401080cb000a028c005802f0c9a0292008c237002e031c005809f005e193400881030a4e158a008c007001600bc32687c31c5e389c04a80b500263c0a005c10f002212a42cc800a8023166411b809f003e02d43288e350f7a1a8c06387c31c4e1e7c3c882d512ca32cc48882c90556189431081cf006e0e3c7b880cb01da040c0778ed10ad20a0c1bb810c801702d40038095046e031c04f82c5078200843548081133a040a001c01b001602240018029004a171c2e680170046001c06d801113a900a60928137026a012a011c01b00160224328809f004a000c2e6868d002e02d4061852d0f7a141c09b877109e1006e04b801b021e031c2cc81128037006c08787ef012e008c335810f058a1a0c00b81d1005e170429d811a8037025c2fb810f0ca2027c3e18e2717f200cc01740178036005c011c0070043025400fc9750135006e2cd8663002e169400d8fe90faa020c24b84b7002e198c00d8fe90b4a007c264873d017616443a3401f856e005c331801b1fd216940f8401b9eae16842c880f5020a125c08085a5000e198c05980c5136e1eec02d8da71821005e00d859b00361f5400b8175005205c200bce6b01d6006c46b801f0036001c0888497002e2b2403a4017802e006c00f80070222166401087d505da0ea448e86890d0e30040264021802e007c0838007012a194415485a9015628ac07380a70dba0d8200fc4970036264c1c8846511ae007c33f812302ae12dc015837b033e3efa00fc4930b3a006e003801f00361a1c77b401b803e1f540118121092e005c02480f9004200c4256866b003600d42d28307090e0e9402d88750aaa080409782f511920d4c13883de806b167c3498811112500c647a81b30111008e755899307e601e2010c7af003f005c010801f004500a61808baa8047028415480aa8043009401087d5092e01d4090812b01523dea010c0250faa3dcc090401f82260252008c09f0812033424a87d70f7a1f0c3518e2f1da2040c2c482fb005d002e01285c10007007c3418023008200940058011004202d43278003028e2fa42028bb90baa39b40634023803e008405a864f0046032c40980c68017007c0058011004202d424a864f004a027c04d8007012a0a9c764810a803f1664012400b804202d432782b900160cbc1988023157e032c64880c68017007c15c8683009e002a00fc159028e008405a80050022009429785390a762e4404f8051021203bc00f85ab080a023a005c15902aa051c01080b50c9e00440128683001606f42cc85510d3e2fa4202808f005208e405b400b82b2051c0088021016a193c01280230062166418f85510212158c5f486af080a2ee404585d5006a1b8c00589d4806b00942028bb90baa008405a864f0b3215442b186af0bf2038a018c147000e007e00280510d060224020809f0022008405a84950c9e008c41580d501b6007c0694021804a2b242d880250062073c0108005159213bc1db891313ca1a0c01a832f01f20c7c0448041048a059201ac007012a009401881cf00422b2427783b702b20c7c04f8599006719442c4810301de1282018c007004a001434180310082166400186830082022429d81591e4e0cac18f8a0d004100c601285990046025406580c70ca22fb2012c007012a00bc53a8023800a025a005c1130022007c2cc82b9065e051c008864f0f7a1dc4596840502b21a0c2ce8911071e002c0ee80d3011e150a00fc2b90c9e03741428c910da60cc41978147165a0bf4202802f0b12040c079809f1b562ee2008c1350021000e55f800501122a4411e8683003e02c4018817d1d0e3b6c0938209006a0cbc03289b1000603c44cc81b3022a02441d385a68007049c3a080030c6a05e40d284cc8007041c3a089b1024e040c01c8033004a16dc01d80030626008c7a4403b87ae1fe201cc1b3007d00d609386450c72190c0bc81a5098900c605880050112105476d401f82fa09d400f40039a2e000c02f85671ec2344a00fc00501123a1c0be8011003e056c0568343033a0264188830d023e3b2a00fc00501123a1c11e801f1362001404483271d0e08f401880df00da3b2c31a84c8806301bc0d98ecb0ade112200fc005011205f4743801f01a202b411e8683065e0da432182c105ca01cc765401f800a022454880bf0132068416c83190c860b044898ecb0232201c08b40118d0600c4020801f047a004401a812d1d0e00a201ac035002208f4002868302a2053c0be8e87007202644bc802911ce037c07880571692041a01ac6410b76) (ReplayFast.packedGroup 4 0x11c00a804080030014000803500c50006012800d000a001c00b8049006a013c474868d0d0e00042c58de11a4200e400184c51be6116c682815b023a02bc06b8209045a00bc029813501d1000e012807a8003013c343868d000a00d424388e90092005c012800d003e004c058845708b601ac0b78e05098a00044b9801902a6000c00e822900c9000e001802100a90066322801b0032372a009c0051f0a004c01b401f88b230cc00f4039809214d46f984cc806f360c6b8835b1a61009e0048f8c8033009c00c80368007000c0ae805880170124012800b00720064003803f0076045a01cc04d037e071402d400b88b6002c02884868017348422d845708b202ec05e8027003211b44f380390112010c005804b006208047e1400b9a42006401c89e70112001c21f85650da202ec05e8043099a04c409e801d00b20174010800a80cb004c6c1405b891e3e14120402f8f0200bc760402180b2002402d401b8042006a031c02102e5000e064800280bf11cc001405d8042081202dc021126101660108d2880af3bdc001405193c2000a027cc110005013633d80028097199400140498cc6000a023c021149501160108a46808700841a940418042293a01fc40b000500f60108a5280770c6c0014037861a068a01acdc70005003e0b1800f1579)) (q (ReplayFast.packedGroup 3 0x2007c2210001002e01d8000800b00c40004003802223fa000c0230002017c012800d002e002c002800300890016005800100be005c0128007001a00144e18abd15da002448840058016005c0068acd0016000402f8005004a00340ae8d35035206b400a88b7120e2b640b080188017003c000805f0066004c00682cd002e00140128ac702ba34d40d481ad121a22ec0058ad9003304ac07e850b00c1003e0098025000e005c21f80050002017c00680570d1a3a240198017071e002400f80390256228c00787d08027005c022800100be00940094001804a00340008017006a01140018013806600f40ae802a8007) (q (ReplayFast.packedGroup 2 0x401180090006005c004802502522b1a001c005004e005c29880130005004601180090022058c0138025001622ea008c017004a001456385310022004e03889f88023005c0128ac7001e00040118003802e000c4a887d3005a3e32004c0170046002c012886f139626bc0b18009002e1a944d74001844e) (ReplayFast.packedGroup 1 0x23000e009400680030002003a001c005001600240008b051416000c45e400f802e2b32001c163054e00a2000c011001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31037 : (runProg 6 (evenMask 217) (s31037,get4 s31037 0) p31037).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h63 h64 h69 h74 h80 h84 h85 h94 h104 h107 h108 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u21 := (R u85 Z1023 85)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s31037 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4371,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z945 84),Z5492,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u116 Z1860 116),Z6368,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u104 Z2907 104)⟩,⟨⟨Z268,Z4828,Z268,Z268⟩,⟨Z1182,(R (R Z5701 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u104 Z2073 104),Z6592,(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u74 Z479 74),(R (R Z5035 u63 63) u127 127),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R u84 Z1425 84),(R (R Z5852 u63 63) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2344 u110 110),Z7026,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3501⟩,⟨⟨(R u7 Z707 7),Z5334,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),Z6076,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,(R Z7729 u108 108),Z2665,Z2665⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4566,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5549,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1914,Z6414,Z1914,Z1914⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z309 7),Z4866,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1226 84),Z5745,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6642,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3318⟩,⟨⟨(R Z515 u43 43),Z5204,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),Z5902,(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨Z2454,(R Z7287 u108 108),Z2454,Z2454⟩,Z3575⟩,⟨⟨(R Z754 u80 80),(R (R Z5372 u63 63) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1739,(R Z6194 u28 28),Z1739,Z1739⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7799 u108 108),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3829⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4707 u63 63) u127 127),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 (R Z1072 u69 69) 85),Z5606,(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R u104 Z1962 104),Z6502,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u121 Z2961 121)⟩,⟨⟨Z334,(R (R Z4900 u63 63) u127 127),Z334,Z334⟩,⟨(R u121 Z1280 121),Z5775,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2233 107),(R (R Z6783 u28 28) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3372⟩,⟨⟨Z580,Z5256,Z580,Z580⟩,⟨Z1581,Z5980,Z1581,Z1581⟩,⟨(R u121 Z2544 121),(R (R Z7483 u80 80) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3641⟩,⟨⟨(R u65 Z845 65),Z5401,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1764,Z6260,Z1764,Z1764⟩,(R u126 Z2803 126),Z3875⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4782,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1135 7),Z5659,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R Z6544 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4965 u63 63) u127 127),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1360,(R (R Z5827 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2261,(R Z6913 u108 108),Z2261,Z2261⟩,Z3443⟩,⟨⟨Z641,Z5301,Z641,Z641⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6026,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z7594 u28 28),Z2613,Z2613⟩,Z3708⟩,⟨⟨Z897,Z5446,Z897,Z897⟩,⟨Z1814,(R Z6318 u80 80),Z1814,Z1814⟩,Z2837,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4465 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z969,(R (R Z5498 u63 63) u127 127),Z969,Z969⟩,⟨Z1879,Z6378,Z1879,Z1879⟩,(R u104 Z2914 104)⟩,⟨⟨Z288,Z4842,Z288,Z288⟩,⟨(R Z1205 u20 20),(R (R Z5707 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u104 Z2078 104),Z6604,(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u74 Z483 74),Z5043,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1430,(R (R Z5859 u63 63) u127 127),Z1430,Z1430⟩,⟨(R Z2423 u43 43),(R Z7201 u80 80),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3527⟩,⟨⟨(R u7 Z716 7),Z5350,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R Z6086 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7740 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3778⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4587 u63 63) u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5568,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1922 u69 69),Z6422,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u7 Z317 7),(R (R Z4882 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),Z5750,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,(R Z6660 u108 108),Z2136,Z2136⟩,Z3326⟩,⟨⟨(R u107 Z526 107),Z5214,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1485,Z5942,Z1485,Z1485⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R Z7407 u80 80) u108 108),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3594⟩,⟨⟨Z774,Z5377,Z774,Z774⟩,⟨Z1746,Z6202,Z1746,Z1746⟩,⟨Z2731,(R Z7839 u108 108),Z2731,Z2731⟩,Z3854⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4727 u63 63) u127 127),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1076,(R (R Z5631 u63 63) u127 127),Z1076,Z1076⟩,⟨Z1977,Z6510,Z1977,Z1977⟩,Z2965⟩,⟨⟨(R u7 Z339 7),Z4933,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),Z5779,(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z1311 u10 10) u28 28) u30 30)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6814 u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3378⟩,⟨⟨Z603,(R (R Z5267 u63 63) u127 127),Z603,Z603⟩,⟨Z1590,(R Z5992 u28 28),Z1590,Z1590⟩,⟨(R u121 Z2551 121),(R (R Z7527 u28 28) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3647⟩,⟨⟨(R u65 Z853 65),Z5406,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,(R Z6280 u108 108),Z1788,Z1788⟩,(R u126 Z2812 126),Z3879⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4791,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1148 7),Z5666,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R Z6560 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z4978 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1374,(R (R Z5836 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2295,(R Z6940 u80 80),Z2295,Z2295⟩,Z3456⟩,⟨⟨(R Z649 u69 69),(R (R Z5309 u63 63) u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z6041 u80 80),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2635 u52 52),Z7604,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3715⟩,⟨⟨(R u84 Z903 84),(R (R Z5453 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1827,(R Z6328 u80 80),Z1827,Z1827⟩,Z2864,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4490,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1001 84),(R (R Z5507 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1898,Z6392,Z1898,Z1898⟩,(R u116 Z2922 116)⟩,⟨⟨Z292,Z4847,Z292,Z292⟩,⟨(R u84 Z1213 84),Z5730,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u104 Z2082 104),(R Z6616 u108 108),(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R u74 Z487 74),(R (R Z5050 u63 63) u127 127),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u84 Z1434 84),Z5864,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u107 Z2428 107),(R Z7248 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3546⟩,⟨⟨(R u7 Z723 7),Z5356,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1718,Z6100,Z1718,Z1718⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z7755 u28 28) u108 108),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4658,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1053 85),(R (R Z5580 u63 63) u127 127),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6434 u108 108),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z322 71),Z4886,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1265 121),Z5766,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2161 u10 10) u46 46),(R Z6698 u108 108),(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,Z3337⟩,⟨⟨Z540,(R (R Z5234 u63 63) u127 127),Z540,Z540⟩,⟨Z1553,Z5964,Z1553,Z1553⟩,⟨(R u57 Z2509 57),(R (R Z7445 u28 28) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3613⟩,⟨⟨Z780,Z5391,Z780,Z780⟩,⟨Z1755,(R Z6220 u108 108),Z1755,Z1755⟩,(R (R (R Z2744 u21 21) u54 54) u61 61),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4739,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1101 u21 21) u30 30) u54 54),Z5641,(R (R (R Z1101 u21 21) u30 30) u54 54),(R (R (R Z1101 u21 21) u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z6522,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z363 71),Z4946,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u74 Z1328 74),(R (R Z5785 u63 63) u127 127),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2253,(R (R Z6844 u28 28) u108 108),Z2253,Z2253⟩,Z3385⟩,⟨⟨Z620,(R (R Z5276 u63 63) u127 127),Z620,Z620⟩,⟨(R Z1602 u127 127),Z6000,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z7548 u108 108),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3654⟩,⟨⟨Z882,(R (R Z5414 u63 63) u127 127),Z882,Z882⟩,⟨Z1792,(R Z6298 u80 80),Z1792,Z1792⟩,(R u126 Z2818 126),Z4042⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4800,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u71 Z1163 71),(R (R Z5686 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z2061 104),Z6572,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u74 Z467 74),Z4994,(R u74 Z467 74),(R u74 Z467 74)⟩,⟨Z1390,Z5841,Z1390,Z1390⟩,⟨(R (R Z2316 u46 46) u61 61),Z6986,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3471⟩,⟨⟨Z654,Z5315,Z654,Z654⟩,⟨(R (R Z1658 u80 80) u94 94),Z6050,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u116 Z2645 116),(R Z7689 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3733⟩,⟨⟨Z909,Z5466,Z909,Z909⟩,⟨(R u104 Z1845 104),(R Z6348 u80 80),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R Z2875 u127 127),Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4539,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5520 u63 63) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1903,Z6408,Z1903,Z1903⟩,(R u57 Z2935 57)⟩,⟨⟨(R Z296 u69 69),Z4861,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1222,(R (R Z5737 u63 63) u127 127),Z1222,Z1222⟩,⟨(R u121 Z2115 121),Z6628,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u74 Z491 74),(R (R Z5056 u63 63) u127 127),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1439,(R (R Z5870 u63 63) u127 127),Z1439,Z1439⟩,⟨(R u107 Z2434 107),(R Z7261 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3564⟩,⟨⟨(R u71 Z746 71),Z5365,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,Z6180,Z1729,Z1729⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7772 u108 108),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4690 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1060 85),Z5588,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u104 Z1951 104),(R Z6494 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z330 71),Z4892,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1274 121),Z5771,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2226 107),(R Z6727 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3353⟩,⟨⟨Z555,Z5248,Z555,Z555⟩,⟨Z1564,(R Z5972 u80 80),Z1564,Z1564⟩,⟨(R u121 Z2535 121),(R (R Z7457 u80 80) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3619⟩,⟨⟨(R u1 Z814 1),(R (R Z5396 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1759,Z6240,Z1759,Z1759⟩,(R u85 Z2761 85),Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4772,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u85 Z1108 85),Z5648,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6534 u28 28),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4958,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1353,Z5821,Z1353,Z1353⟩,⟨Z2257,(R Z6852 u108 108),Z2257,Z2257⟩,Z3425⟩,⟨⟨Z631,Z5294,Z631,Z631⟩,⟨Z1606,Z6008,Z1606,Z1606⟩,⟨(R u116 Z2589 116),(R Z7589 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3668⟩,⟨⟨(R u84 Z891 84),Z5427,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u107 Z1799 107),(R (R Z6310 u28 28) u80 80),(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2828,Z4098⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4812 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R (R Z5692 u63 63) u127 127),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u104 Z2069 104),Z6580,(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z3104⟩,⟨⟨(R u74 Z473 74),Z5015,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1421,(R (R Z5846 u63 63) u127 127),Z1421,Z1421⟩,⟨Z2334,(R Z7005 u108 108),Z2334,Z2334⟩,Z3491⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),Z5323,(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z6066,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2655,(R Z7701 u108 108),Z2655,Z2655⟩,Z3741⟩,⟨⟨(R Z938 u20 20),(R (R Z5472 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z1851 104),Z6360,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z4319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4419 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z948 84),(R (R Z5493 u63 63) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u116 (R u104 Z1863 104) 116),Z6370,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,(R u116 Z2909 116)⟩,⟨⟨Z269,Z4836,Z269,Z269⟩,⟨Z1191,Z5703,Z1191,Z1191⟩,⟨(R u104 Z2074 104),Z6598,(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u74 Z480 74),Z5038,(R u74 Z480 74),(R u74 Z480 74)⟩,⟨Z1426,Z5855,Z1426,Z1426⟩,⟨(R Z2345 u110 110),(R Z7031 u108 108),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3503⟩,⟨⟨(R u7 Z710 7),Z5336,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),Z6077,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2693 116),(R Z7733 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4574,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5550 u63 63) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1919 u69 69),Z6416,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z310 7),(R (R Z4867 u63 63) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1232,(R (R Z5746 u63 63) u127 127),Z1232,Z1232⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6644,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3319⟩,⟨⟨(R Z518 u43 43),Z5206,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5910,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2461,(R Z7289 u108 108),Z2461,Z2461⟩,Z3589⟩,⟨⟨Z761,Z5374,Z761,Z761⟩,⟨Z1740,(R Z6196 u28 28),Z1740,Z1740⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7804 u108 108),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4714,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R (R Z5607 u63 63) u127 127),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R u104 Z1963 104),Z6504,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z335 7),Z4901,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1282,Z5776,Z1282,Z1282⟩,⟨(R u107 Z2234 107),(R Z6792 u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3373⟩,⟨⟨(R u74 Z586 74),(R (R Z5257 u63 63) u127 127),(R u74 Z586 74),(R u74 Z586 74)⟩,⟨Z1582,Z5986,Z1582,Z1582⟩,⟨(R u121 Z2547 121),(R (R Z7485 u80 80) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3642⟩,⟨⟨(R u65 Z847 65),(R (R Z5402 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,Z6264,Z1765,Z1765⟩,(R u126 Z2806 126),Z3876⟩⟩,⟨⟨⟨Z163,(R (R Z4783 u63 63) u127 127),Z163,Z163⟩,⟨(R u7 Z1137 7),Z5661,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R Z6546 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4972,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R Z1364 u28 28),(R (R Z5831 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2262,(R Z6922 u28 28),Z2262,Z2262⟩,Z3445⟩,⟨⟨Z644,(R (R Z5302 u63 63) u127 127),Z644,Z644⟩,⟨Z1637,Z6028,Z1637,Z1637⟩,⟨Z2626,(R Z7596 u28 28),Z2626,Z2626⟩,Z3710⟩,⟨⟨Z899,Z5447,Z899,Z899⟩,⟨Z1818,(R Z6322 u80 80),Z1818,Z1818⟩,Z2852,Z4239⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4466 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z997 84),(R (R Z5502 u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1885,Z6380,Z1885,Z1885⟩,(R u116 (R u104 Z2916 104) 116)⟩,⟨⟨Z289,Z4843,Z289,Z289⟩,⟨(R Z1207 u20 20),Z5713,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u104 Z2079 104),Z6606,(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u74 Z484 74),Z5045,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u84 Z1431 84),Z5860,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2425 u63 63),(R Z7211 u108 108),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3531⟩,⟨⟨(R u7 Z719 7),(R (R Z5351 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),Z6090,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2698 116),(R Z7747 u28 28),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3780⟩⟩,⟨⟨⟨Z35,(R (R Z4646 u63 63) u127 127),Z35,Z35⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5571 u63 63) u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1923 u69 69),Z6424,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z319 71),Z4883,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1244 57),(R (R Z5751 u63 63) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2138,Z6664,Z2138,Z2138⟩,Z3331⟩,⟨⟨(R u107 Z529 107),Z5218,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u85 Z1487 85),Z5954,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u104 Z2488 104),(R (R Z7413 u28 28) u80 80),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3595⟩,⟨⟨Z775,Z5378,Z775,Z775⟩,⟨Z1749,Z6208,Z1749,Z1749⟩,(R (R Z2740 u54 54) u61 61),Z3858⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4729 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,Z5633,Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z6512,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z340 7),Z4935,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),Z5781,(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z1314 u10 10) u28 28) u30 30)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6835 u108 108),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3380⟩,⟨⟨Z606,Z5270,Z606,Z606⟩,⟨Z1591,Z5994,Z1591,Z1591⟩,⟨Z2556,Z7531,Z2556,Z2556⟩,Z3649⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R (R Z5407 u63 63) u127 127),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R Z1789 u43 43),Z6284,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u126 Z2813 126),Z3881⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4793,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1149 7),Z5668,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2057 104),(R Z6566 u28 28),(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u65 Z428 65),Z4983,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R (R Z5837 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2308,(R (R Z6942 u80 80) u108 108),Z2308,Z2308⟩,Z3458⟩,⟨⟨(R Z650 u69 69),Z5310,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1654 u94 94),(R Z6042 u80 80),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 Z2642 116),(R Z7614 u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3725⟩,⟨⟨(R u84 Z904 84),Z5459,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1833,(R (R Z6334 u80 80) u108 108),Z1833,Z1833⟩,(R Z2872 u127 127),Z4263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4506,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1002 84),(R (R Z5508 u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1899,Z6398,Z1899,Z1899⟩,(R u116 (R u104 Z2923 104) 116)⟩,⟨⟨Z293,(R (R Z4848 u63 63) u127 127),Z293,Z293⟩,⟨(R u84 Z1219 84),(R (R Z5731 u63 63) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2083,Z6618,Z2083,Z2083⟩,(R u126 Z3301 126)⟩,⟨⟨(R u74 Z488 74),Z5052,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u84 Z1435 84),(R (R Z5865 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2429,(R Z7250 u28 28),Z2429,Z2429⟩,Z3547⟩,⟨⟨(R u7 Z725 7),Z5359,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,Z6172,Z1723,Z1723⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z7763 u28 28) u108 108),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4670 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1054 85),(R (R Z5583 u63 63) u127 127),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z6436 u108 108),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u71 Z327 71),Z4887,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1268 121),(R (R Z5767 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2162 u10 10) u46 46),(R Z6700 u108 108),(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,Z3341⟩,⟨⟨Z546,Z5243,Z546,Z546⟩,⟨Z1554,Z5966,Z1554,Z1554⟩,⟨(R u57 Z2512 57),(R (R Z7446 u28 28) u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3614⟩,⟨⟨Z782,Z5392,Z782,Z782⟩,⟨Z1756,Z6224,Z1756,Z1756⟩,Z2748,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4741,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u85 Z1103 85),(R (R Z5642 u63 63) u127 127),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u7 Z1996 7),Z6524,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4948,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1336 u94 94),Z5786,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2254,(R Z6847 u28 28),Z2254,Z2254⟩,Z3386⟩,⟨⟨Z621,Z5286,Z621,Z621⟩,⟨(R Z1603 u127 127),Z6002,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7561 u108 108),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3658⟩,⟨⟨(R Z885 u20 20),Z5415,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u107 Z1793 107),(R Z6300 u80 80),(R u107 Z1793 107),(R u107 Z1793 107)⟩,Z2821,(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4801,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u71 Z1165 71),Z5687,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2064 104),Z6574,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u74 Z469 74),Z5000,(R u74 Z469 74),(R u74 Z469 74)⟩,⟨Z1391,(R (R Z5842 u63 63) u127 127),Z1391,Z1391⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6995 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3472⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),Z5316,(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1659,Z6052,Z1659,Z1659⟩,⟨(R u116 Z2646 116),(R Z7690 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3737⟩,⟨⟨Z910,Z5467,Z910,Z910⟩,⟨(R u116 Z1847 116),Z6350,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R Z2876 u127 127),Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4550 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1007 84),(R (R Z5531 u63 63) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1905,(R Z6409 u28 28),Z1905,Z1905⟩,(R u57 Z2936 57)⟩,⟨⟨(R Z297 u69 69),Z4862,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1223,Z5739,Z1223,Z1223⟩,⟨(R u121 Z2117 121),Z6632,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u74 Z492 74),Z5198,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u84 Z1440 84),(R (R Z5871 u63 63) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u107 Z2438 107),Z7271,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3566⟩,⟨⟨(R u71 Z748 71),Z5367,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1732,Z6184,Z1732,Z1732⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7775,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3808⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4691 u63 63) u127 127),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u85 Z1064 85),Z5596,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u104 Z1954 104),(R Z6496 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u71 Z331 71),(R (R Z4893 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),Z5772,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2228 107),Z6753,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3355⟩,⟨⟨Z564,Z5250,Z564,Z564⟩,⟨(R Z1577 u63 63),Z5974,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2538 121),(R (R Z7464 u80 80) u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3620⟩,⟨⟨(R u1 Z825 1),Z5397,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1760,Z6244,Z1760,Z1760⟩,(R u85 Z2764 85),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4774,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R (R Z5649 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6536 u28 28),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3018⟩,⟨⟨Z387,Z4960,Z387,Z387⟩,⟨Z1355,(R (R Z5822 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2258,Z6855,Z2258,Z2258⟩,Z3427⟩,⟨⟨Z632,Z5296,Z632,Z632⟩,⟨Z1614,(R Z6014 u108 108),Z1614,Z1614⟩,⟨(R u116 Z2598 116),(R Z7590 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3675⟩,⟨⟨(R u84 Z892 84),(R (R Z5430 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u107 Z1802 107),(R (R Z6312 u28 28) u80 80),(R u107 Z1802 107),(R u107 Z1802 107)⟩,Z2829,Z4106⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4824,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),Z5696,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2070 104),(R Z6585 u108 108),(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u116 Z3115 116)⟩,⟨⟨(R u74 Z476 74),Z5017,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u84 Z1422 84),Z5848,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2336,(R Z7012 u108 108),Z2336,Z2336⟩,Z3495⟩,⟨⟨(R u74 Z683 74),(R (R Z5326 u63 63) u127 127),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u65 Z1689 65),Z6068,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2656,(R Z7714 u108 108),Z2656,Z2656⟩,Z3752⟩,⟨⟨(R Z940 u20 20),(R (R Z5487 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u116 Z1854 116),(R Z6362 u28 28),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4437,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z950 84),Z5494,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1871,Z6374,Z1871,Z1871⟩,(R u116 (R u104 Z2910 104) 116)⟩,⟨⟨Z270,(R (R Z4837 u63 63) u127 127),Z270,Z270⟩,⟨Z1197,(R (R Z5704 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u104 Z2076 104),Z6600,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u74 Z481 74),(R (R Z5041 u63 63) u127 127),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R u84 Z1428 84),(R (R Z5856 u63 63) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2346 u110 110),(R (R Z7192 u28 28) u80 80),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3505⟩,⟨⟨(R u7 Z713 7),(R (R Z5339 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),Z6078,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2694 116),(R Z7734 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4578,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1013 84),Z5562,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1920 u69 69),Z6418,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z315 7),Z4877,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,Z5748,Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z6652,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3321⟩,⟨⟨(R Z519 u43 43),(R (R Z5207 u63 63) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),Z5926,(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z7322 u28 28),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3591⟩,⟨⟨Z770,Z5375,Z770,Z770⟩,⟨Z1743,Z6198,Z1743,Z1743⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z7812 u108 108),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4718 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R Z1074 u69 69) 85),Z5615,(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R u104 Z1966 104),Z6506,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z336 7),(R (R Z4902 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1288,Z5777,Z1288,Z1288⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6802 u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3375⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z5264,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1584,Z5988,Z1584,Z1584⟩,⟨(R u121 Z2548 121),(R Z7491 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3644⟩,⟨⟨(R u85 (R u65 Z849 65) 85),Z5403,(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1771,Z6268,Z1771,Z1771⟩,(R u126 Z2807 126),Z3877⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4787,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1139 7),(R (R Z5662 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),(R Z6548 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4973,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1370,Z5833,Z1370,Z1370⟩,⟨(R Z2264 u43 43),Z6923,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3451⟩,⟨⟨(R Z646 u69 69),(R (R Z5306 u63 63) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1639,Z6036,Z1639,Z1639⟩,⟨Z2631,Z7597,Z2631,Z2631⟩,Z3712⟩,⟨⟨(R u84 Z901 84),Z5450,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1820,(R Z6324 u80 80),Z1820,Z1820⟩,Z2855,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4467 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z999 84),Z5504,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1893,(R Z6386 u108 108),Z1893,Z1893⟩,(R u104 Z2920 104)⟩,⟨⟨Z290,Z4845,Z290,Z290⟩,⟨(R u84 Z1209 84),Z5715,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u104 Z2080 104),Z6608,(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u74 Z485 74),(R (R Z5046 u63 63) u127 127),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1432,(R (R Z5861 u63 63) u127 127),Z1432,Z1432⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z7217 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3534⟩,⟨⟨(R u7 Z720 7),Z5353,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,Z6092,Z1706,Z1706⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z7750 u28 28) u108 108),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4647 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1017 84),Z5575,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1924,Z6426,Z1924,Z1924⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z320 71),Z4884,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1245 57),(R (R Z5752 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2157 u46 46),Z6672,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3333⟩,⟨⟨(R u107 Z535 107),(R (R Z5221 u63 63) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u85 Z1490 85),Z5956,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R Z7440 u80 80) u108 108),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,Z3596⟩,⟨⟨Z777,Z5380,Z777,Z777⟩,⟨Z1750,Z6212,Z1750,Z1750⟩,(R (R (R Z2741 u21 21) u54 54) u61 61),Z3859⟩⟩,⟨⟨⟨Z88,(R (R Z4730 u63 63) u127 127),Z88,Z88⟩,⟨(R (R (R Z1098 u21 21) u30 30) u54 54),(R (R Z5637 u63 63) u127 127),(R (R (R Z1098 u21 21) u30 30) u54 54),(R (R (R Z1098 u21 21) u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z6518 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z342 7),(R (R Z4936 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u74 Z1317 74),(R (R Z5782 u63 63) u127 127),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6839 u28 28),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3382⟩,⟨⟨Z609,Z5273,Z609,Z609⟩,⟨Z1600,Z5996,Z1600,Z1600⟩,⟨Z2560,(R Z7535 u108 108),Z2560,Z2560⟩,Z3651⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R (R Z5411 u63 63) u127 127),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R Z1790 u43 43),Z6292,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u126 Z2815 126),(R (R Z3971 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4797,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u85 (R u71 Z1158 71) 85),Z5670,(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u104 Z2058 104),(R Z6568 u28 28),(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3071⟩,⟨⟨(R u65 Z430 65),Z4987,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,Z5838,Z1388,Z1388⟩,⟨Z2310,(R Z6961 u28 28),Z2310,Z2310⟩,Z3469⟩,⟨⟨(R Z651 u69 69),(R (R Z5311 u63 63) u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z6044 u80 80),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u116 Z2643 116),Z7615,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3729⟩,⟨⟨(R u84 Z905 84),Z5462,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z6336 u80 80) u108 108),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,(R Z2873 u127 127),Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4510 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5517,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1900,Z6400,Z1900,Z1900⟩,(R u104 Z2924 104)⟩,⟨⟨(R Z294 u69 69),Z4857,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1220 84),Z5734,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2089 57),Z6620,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u74 Z489 74),(R (R Z5053 u63 63) u127 127),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u84 Z1437 84),(R (R Z5868 u63 63) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2431,(R (R Z7253 u28 28) u108 108),Z2431,Z2431⟩,Z3548⟩,⟨⟨(R u71 Z742 71),Z5361,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,(R Z6174 u80 80),Z1724,Z1724⟩,⟨(R u116 Z2703 116),(R (R Z7765 u28 28) u108 108),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4671 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1056 85),Z5584,(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6440,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z328 71),(R (R Z4888 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1270 121),Z5768,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u74 Z2171 74),Z6708,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3351⟩,⟨⟨Z551,Z5245,Z551,Z551⟩,⟨Z1555,Z5968,Z1555,Z1555⟩,⟨(R u57 Z2515 57),(R (R (R Z7449 u28 28) u80 80) u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3615⟩,⟨⟨Z783,Z5393,Z783,Z783⟩,⟨Z1757,Z6232,Z1757,Z1757⟩,(R u85 Z2749 85),Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4749,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u85 Z1105 85),Z5645,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u7 Z1997 7),Z6530,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z366 71),Z4950,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1341,(R (R Z5787 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2255,Z6848,Z2255,Z2255⟩,Z3388⟩,⟨⟨Z628,Z5290,Z628,Z628⟩,⟨(R Z1604 u127 127),Z6004,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2585 u54 54),(R Z7578 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3661⟩,⟨⟨(R Z887 u20 20),(R (R Z5416 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1794,(R Z6306 u80 80),Z1794,Z1794⟩,Z2825,Z4069⟩⟩,⟨⟨⟨Z189,Z4807,Z189,Z189⟩,⟨(R u85 (R u71 Z1167 71) 85),Z5689,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u104 Z2067 104),Z6576,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u74 Z470 74),Z5008,(R u74 Z470 74),(R u74 Z470 74)⟩,⟨Z1392,Z5843,Z1392,Z1392⟩,⟨(R (R Z2320 u46 46) u61 61),Z7001,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3488⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5317,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z6060,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2647 116),(R (R Z7693 u28 28) u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3738⟩,⟨⟨Z915,Z5468,Z915,Z915⟩,⟨Z1848,Z6352,Z1848,Z1848⟩,(R Z2877 u127 127),(R (R Z4310 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4551 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1008 84),Z5544,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1909,(R Z6410 u28 28),Z1909,Z1909⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z298 u69 69),Z4863,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1224,Z5741,Z1224,Z1224⟩,⟨(R u121 Z2119 121),(R Z6638 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3306 126)⟩,⟨⟨Z493,Z5200,Z493,Z493⟩,⟨Z1443,(R (R Z5872 u63 63) u127 127),Z1443,Z1443⟩,⟨(R u107 Z2440 107),(R Z7274 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3568⟩,⟨⟨(R u71 Z749 71),Z5369,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1734,Z6190,Z1734,Z1734⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z7778 u108 108),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4702,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1067 85),(R (R Z5597 u63 63) u127 127),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨Z1957,Z6498,Z1957,Z1957⟩,(R u121 Z2959 121)⟩,⟨⟨(R u71 Z332 71),(R (R Z4897 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R (R Z5773 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2230 107),(R Z6754 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3357⟩,⟨⟨(R u74 Z574 74),Z5251,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R Z1579 u63 63),Z5976,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2541 121),(R Z7467 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3633⟩,⟨⟨(R u1 Z827 1),Z5398,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1761,Z6252,Z1761,Z1761⟩,Z2766,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4776,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1128 u94 94),Z5650,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6538 u28 28),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u1 Z398 1),Z4961,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z5825,Z1358,Z1358⟩,⟨Z2259,Z6862,Z2259,Z2259⟩,Z3428⟩,⟨⟨Z635,(R (R Z5297 u63 63) u127 127),Z635,Z635⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6016 u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2602 116),(R Z7591 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3677⟩,⟨⟨(R u84 Z894 84),(R (R Z5442 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u107 Z1805 107),(R Z6314 u80 80),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2831,Z4114⟩⟩,⟨⟨⟨Z247,(R (R Z4825 u63 63) u127 127),Z247,Z247⟩,⟨(R u71 Z1174 71),(R (R Z5697 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 Z2071 104),(R Z6586 u108 108),(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u74 Z477 74),Z5019,(R u74 Z477 74),(R u74 Z477 74)⟩,⟨Z1423,(R (R Z5849 u63 63) u127 127),Z1423,Z1423⟩,⟨Z2339,Z7016,Z2339,Z2339⟩,Z3498⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5330,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1692 65),Z6070,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z7715,Z2658,Z2658⟩,Z3754⟩,⟨⟨(R Z941 u20 20),Z5488,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z6364 u28 28),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,(R (R (R Z2902 u40 40) u54 54) u64 64),Z4362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4462,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z952 84),Z5497,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1876,Z6376,Z1876,Z1876⟩,(R u104 Z2912 104)⟩,⟨⟨Z287,Z4839,Z287,Z287⟩,⟨(R Z1203 u20 20),(R (R Z5706 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u104 Z2077 104),Z6602,(R u104 Z2077 104),(R u104 Z2077 104)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u74 Z482 74),Z5042,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R u84 Z1429 84),Z5858,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2401,(R Z7195 u80 80),Z2401,Z2401⟩,Z3506⟩,⟨⟨(R u7 Z714 7),Z5348,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),Z6080,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2695 116),(R (R Z7737 u28 28) u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4582,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5565 u63 63) u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1921 u69 69),Z6420,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z316 7),Z4879,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),(R (R Z5749 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),(R Z6658 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3322⟩,⟨⟨Z525,Z5212,Z525,Z525⟩,⟨(R u85 Z1484 85),Z5930,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z7373 u108 108),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3593⟩,⟨⟨Z771,Z5376,Z771,Z771⟩,⟨Z1744,Z6200,Z1744,Z1744⟩,⟨(R u116 Z2713 116),(R Z7837 u108 108),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4719 u63 63) u127 127),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z5616 u63 63) u127 127),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R Z1975 u110 110),Z6508,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u7 Z337 7),(R (R Z4903 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5778 u63 63) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6808 u28 28),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3376⟩,⟨⟨Z599,Z5266,Z599,Z599⟩,⟨Z1585,(R Z5990 u28 28),Z1585,Z1585⟩,⟨(R u121 Z2550 121),(R Z7518 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3645⟩,⟨⟨(R u65 Z851 65),Z5404,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u43 43),Z6272,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u126 Z2809 126),Z3878⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4788,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1146 7),Z5665,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),(R (R Z6554 u28 28) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u65 Z424 65),Z4975,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,(R (R Z5834 u63 63) u127 127),Z1373,Z1373⟩,⟨(R Z2267 u43 43),Z6926,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3452⟩,⟨⟨(R Z647 u69 69),Z5308,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1650,Z6040,Z1650,Z1650⟩,⟨Z2632,(R Z7601 u108 108),Z2632,Z2632⟩,Z3713⟩,⟨⟨(R u84 Z902 84),Z5452,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1822,(R Z6326 u80 80),Z1822,Z1822⟩,Z2863,(R (R Z4251 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4474,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5505 u63 63) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1894,Z6390,Z1894,Z1894⟩,(R u116 (R u104 Z2921 104) 116)⟩,⟨⟨Z291,Z4846,Z291,Z291⟩,⟨Z1212,(R (R Z5716 u63 63) u127 127),Z1212,Z1212⟩,⟨(R u104 Z2081 104),(R Z6614 u108 108),(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u74 Z486 74),Z5047,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1433,(R (R Z5862 u63 63) u127 127),Z1433,Z1433⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z7244 u108 108),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3545⟩,⟨⟨(R u7 Z722 7),Z5355,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z6098,Z1712,Z1712⟩,⟨(R u116 Z2700 116),(R Z7751 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4650,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1051 85),(R (R Z5576 u63 63) u127 127),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1931,Z6428,Z1931,Z1931⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z321 71),Z4885,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),Z5762,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2159 u10 10) u46 46),(R Z6690 u108 108),(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,Z3335⟩,⟨⟨(R u107 Z538 107),Z5233,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1496 u94 94),Z5962,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2507,(R (R Z7444 u28 28) u80 80),Z2507,Z2507⟩,Z3610⟩,⟨⟨Z779,(R (R Z5381 u63 63) u127 127),Z779,Z779⟩,⟨Z1752,(R Z6218 u108 108),Z1752,Z1752⟩,(R (R (R Z2743 u21 21) u54 54) u61 61),Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4731 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1100 u21 21) u30 30) u54 54),Z5638,(R (R (R Z1100 u21 21) u30 30) u54 54),(R (R (R Z1100 u21 21) u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z6520 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z361 71),Z4942,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u74 Z1322 74),Z5784,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u107 Z2241 107),(R Z6841 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3384⟩,⟨⟨Z615,Z5275,Z615,Z615⟩,⟨(R Z1601 u127 127),Z5998,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2570,Z7538,Z2570,Z2570⟩,Z3653⟩,⟨⟨Z864,Z5413,Z864,Z864⟩,⟨(R Z1791 u43 43),(R Z6294 u80 80),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u126 Z2816 126),Z4034⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4798 u63 63) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1161 71),(R (R Z5671 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2059 104),Z6570,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R Z4990 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,Z5839,Z1389,Z1389⟩,⟨Z2313,Z6965,Z2313,Z2313⟩,Z3470⟩,⟨⟨Z652,(R (R Z5312 u63 63) u127 127),Z652,Z652⟩,⟨(R (R Z1656 u80 80) u94 94),Z6048,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u116 Z2644 116),(R Z7627 u108 108),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3732⟩,⟨⟨Z908,(R (R Z5463 u63 63) u127 127),Z908,Z908⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z6340 u80 80),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,Z2874,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4511 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5519,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1902,Z6406,Z1902,Z1902⟩,(R u57 Z2933 57)⟩,⟨⟨(R Z295 u69 69),(R (R Z4858 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1221 84),Z5736,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6626,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u74 Z490 74),Z5054,(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R u84 Z1438 84),Z5869,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2432 107),(R Z7256 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3550⟩,⟨⟨(R u71 Z745 71),(R (R Z5362 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,(R Z6176 u80 80),Z1726,Z1726⟩,⟨(R u116 Z2704 116),Z7769,(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4686,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1058 85),(R (R Z5586 u63 63) u127 127),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6448,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z329 71),Z4889,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1271 121),Z5769,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6725,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3352⟩,⟨⟨Z553,(R (R Z5246 u63 63) u127 127),Z553,Z553⟩,⟨Z1558,(R Z5970 u80 80),Z1558,Z1558⟩,⟨(R u57 Z2518 57),(R (R Z7452 u28 28) u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3617⟩,⟨⟨Z811,Z5395,Z811,Z811⟩,⟨Z1758,(R Z6236 u80 80),Z1758,Z1758⟩,(R u85 Z2758 85),Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4750 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 Z1106 85),(R (R Z5646 u63 63) u127 127),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6532,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4951 u63 63) u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1352,(R (R Z5788 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2256,Z6849,Z2256,Z2256⟩,Z3422⟩,⟨⟨Z629,(R (R Z5291 u63 63) u127 127),Z629,Z629⟩,⟨(R Z1605 u127 127),Z6006,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z7588 u28 28),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3663⟩,⟨⟨(R Z888 u20 20),(R (R Z5417 u63 63) u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u107 Z1796 107),(R Z6308 u80 80),(R u107 Z1796 107),(R u107 Z1796 107)⟩,Z2826,Z4094⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4811,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u85 (R u71 Z1169 71) 85),Z5691,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u104 Z2068 104),Z6578,(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R u116 Z3102 116)⟩,⟨⟨(R u74 Z472 74),Z5010,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1393,Z5845,Z1393,Z1393⟩,⟨Z2332,Z7003,Z2332,Z2332⟩,Z3489⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z5319,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R Z6062 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2649 116),Z7697,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3739⟩,⟨⟨Z917,Z5471,Z917,Z917⟩,⟨(R u116 (R u104 Z1850 104) 116),Z6358,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,Z2878,(R (R Z4311 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4562,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5547,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1911,(R Z6412 u28 28),Z1911,Z1911⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z304 7),Z4865,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1225 84),(R (R Z5742 u63 63) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6640 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R Z3315 u127 127)⟩,⟨⟨Z514,Z5202,Z514,Z514⟩,⟨Z1459,Z5886,Z1459,Z1459⟩,⟨(R Z2451 u127 127),Z7275,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3570⟩,⟨⟨(R u71 Z751 71),Z5371,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1735,Z6192,Z1735,Z1735⟩,⟨(R u116 Z2709 116),Z7779,(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4706 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R Z1070 u69 69) 85),Z5604,(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z1960,Z6500,Z1960,Z1960⟩,(R u121 Z2960 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4899,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u121 Z1279 121),Z5774,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2232 107),Z6763,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3359⟩,⟨⟨(R u74 Z575 74),Z5254,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1580,Z5978,Z1580,Z1580⟩,⟨(R u121 Z2542 121),(R (R Z7470 u80 80) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3635⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z5399,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1762,(R Z6256 u28 28),Z1762,Z1762⟩,(R u126 Z2800 126),Z3874⟩⟩,⟨⟨⟨Z141,Z4777,Z141,Z141⟩,⟨Z1129,(R (R Z5652 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u71 Z2016 71),(R Z6542 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4962,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1359,Z5826,Z1359,Z1359⟩,⟨Z2260,(R Z6880 u108 108),Z2260,Z2260⟩,Z3441⟩,⟨⟨Z638,Z5299,Z638,Z638⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6020,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2611,(R (R Z7593 u28 28) u108 108),Z2611,Z2611⟩,Z3707⟩,⟨⟨Z895,Z5444,Z895,Z895⟩,⟨(R u107 Z1808 107),(R Z6316 u80 80),(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2832,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,Z4826,Z267,Z267⟩,⟨(R u71 Z1175 71),Z5700,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 Z2072 104),(R Z6588 u108 108),(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u74 Z478 74),(R (R Z5020 u63 63) u127 127),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨Z1424,Z5850,Z1424,Z1424⟩,⟨(R Z2342 u110 110),(R Z7023 u108 108),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3500⟩,⟨⟨Z705,Z5333,Z705,Z705⟩,⟨(R u65 Z1694 65),Z6074,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,(R Z7727 u108 108),Z2659,Z2659⟩,Z3756⟩,⟨⟨(R Z942 u20 20),Z5489,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 Z1857 104),Z6366,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R Z4367 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31037 ok31037)
