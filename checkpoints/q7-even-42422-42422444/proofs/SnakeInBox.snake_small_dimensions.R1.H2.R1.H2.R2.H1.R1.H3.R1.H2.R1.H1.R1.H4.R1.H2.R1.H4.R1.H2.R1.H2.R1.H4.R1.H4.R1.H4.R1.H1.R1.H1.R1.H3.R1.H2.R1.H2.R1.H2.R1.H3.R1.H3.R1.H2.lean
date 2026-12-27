import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s24572 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125356406571060) (lf 90117) (lf 90117)) (node (lf 1387137825643986964) (lf 1144039663905783892) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 990912328639266970) (lf 3506491)) (node (node (lf 1204243) (lf 8486322028001467220020) (lf 1204243) (lf 1204243)) (node (lf 35738356244535) (lf 134703329247300) (lf 35738356244535) (lf 35738356244535)) (lf 1892455) (lf 3416479)) (node (node (lf 1826967) (lf 1026926280371077174) (lf 1826967) (lf 1826967)) (node (lf 13758931077) (lf 6125039685380314759180) (lf 13758931077) (lf 13758931077)) (lf 1859795) (lf 1035930175722176523)) (node (node (lf 12416589989) (lf 9372062984415078187066) (lf 12416589989) (lf 12416589989)) (node (lf 15034097868) (lf 7674638256163890004000) (lf 15034097868) (lf 15034097868)) (lf 17248821441) (lf 1116991671687872540))) (node (node (node (lf 1089541) (lf 981886984891613242) (lf 1089541) (lf 1089541)) (node (lf 65425170161687) (lf 1026943874973302874) (lf 65425170161687) (lf 65425170161687)) (lf 69825364451415) (lf 3162439)) (node (node (lf 46731190509573) (lf 8486367063997741006900) (lf 46731190509573) (lf 46731190509573)) (node (lf 140200551866551) (lf 6493920521460625080328) (lf 140200551866551) (lf 140200551866551)) (lf 9076870068535266394278) (lf 119852807454731)) (node (node (lf 3422871587) (lf 9371900852629469298742) (lf 3422871587) (lf 3422871587)) (node (lf 15503777987) (lf 6272613642368306118676) (lf 15503777987) (lf 15503777987)) (lf 7986798679) (lf 15302492171)) (node (node (lf 10994520702000933650442) (lf 9150548936441364922432) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1744981) (lf 8191291205416773091360) (lf 1744981) (lf 1744981)) (lf 3178765) (lf 125356808290332))) (node (node (node (lf 13221798021) (lf 963886880033259604) (lf 13221798021) (lf 13221798021)) (node (lf 9076626847213796245654) (lf 1144040764491153510) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 193520556818464) (lf 3408215)) (node (node (lf 1543675913) (lf 9371900851529957670964) (lf 1543675913) (lf 1543675913)) (node (lf 141300197695665) (lf 8560009900915381501960) (lf 141300197695665) (lf 141300197695665)) (lf 16040878251) (lf 15302230027)) (node (node (lf 125905692565667) (lf 1144039661892517942) (lf 125905692565667) (lf 125905692565667)) (node (lf 1908945) (lf 1044936278552674324) (lf 1908945) (lf 1908945)) (lf 206716307161192) (lf 1008926169741606923)) (node (node (lf 846773498580074636) (lf 963886882180743252) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14430134423) (lf 1044936280029069354) (lf 14430134423) (lf 14430134423)) (lf 3522841) (lf 981901273039798300))) (node (node (node (lf 112711552835717) (lf 1144034163663290458) (lf 112711552835717) (lf 112711552835717)) (node (lf 1414164371814563866) (lf 1103486372243030036) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 6913024035) (lf 3457383)) (node (node (lf 18143888236565) (lf 1144039661758300212) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 6493920523659648335884) (lf 14161600707) (lf 14161600707)) (lf 860241) (lf 864791188308672523)) (node (node (lf 88859811120685952352403462) (lf 1026937275755954234) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990906280989769924) (lf 8191246163922941165590) (lf 990906280989769924) (lf 990906280989769924)) (lf 141304358953199) (lf 13691617308)) (node (node (lf 3959857203) (lf 126459139686502) (lf 3959857203) (lf 3959857203)) (node (lf 2040033) (lf 1071984267011932264) (lf 2040033) (lf 2040033)) (lf 3309867) (lf 1035951066443415580)))) (node (node (node (node (lf 286731) (lf 864791195556511798) (lf 286731) (lf 286731)) (node (lf 103915996995733) (lf 1026940576169934934) (lf 103915996995733) (lf 103915996995733)) (lf 14832853197) (lf 3277119)) (node (node (lf 10403094675) (lf 918836590645035060) (lf 10403094675) (lf 10403094675)) (node (lf 34638576148527) (lf 134706147819630) (lf 34638576148527) (lf 34638576148527)) (lf 56631493189671) (lf 3441023)) (node (node (lf 4362346525) (lf 954875283403079734) (lf 4362346525) (lf 4362346525)) (node (lf 125908377247941) (lf 6272631652368769122316) (lf 125908377247941) (lf 125908377247941)) (lf 2040053) (lf 954868679756480523)) (node (node (lf 15637880997) (lf 1035940077366984768) (lf 15637880997) (lf 15637880997)) (node (lf 5704933443) (lf 936849888300892192) (lf 5704933443) (lf 5704933443)) (lf 3195139) (lf 954863182198259740))) (node (node (node (lf 2483134469) (lf 963875884916981824) (lf 2483134469) (lf 2483134469)) (node (lf 11437512780695877238806) (lf 1035953273251348570) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 140202833862875) (lf 3293511)) (node (node (lf 98966046916740) (lf 963882482523619380) (lf 98966046916740) (lf 98966046916740)) (node (lf 35738356162593) (lf 6493929528659879837704) (lf 35738356162593) (lf 35738356162593)) (lf 9076870067985174806694) (lf 126450682527755)) (node (node (lf 12013838499) (lf 8486466144289054965814) (lf 12013838499) (lf 12013838499)) (node (lf 14027382981) (lf 7231844334202947633172) (lf 14027382981) (lf 14027382981)) (lf 16712130791) (lf 963886874261880843)) (node (node (lf 12550758563) (lf 8486484164185122619456) (lf 12550758563) (lf 12550758563)) (node (lf 186922681532436) (lf 7453250307880231714852) (lf 186922681532436) (lf 186922681532436)) (lf 3326221) (lf 963875879145439260))) (node (node (node (lf 319495) (lf 1117009267364134996) (lf 319495) (lf 319495)) (node (lf 12416639157) (lf 1103472077786349576) (lf 12416639157) (lf 12416639157)) (lf 15101321425) (lf 3391835)) (node (node (lf 153933104447496) (lf 9150548929844295155764) (lf 153933104447496) (lf 153933104447496)) (node (lf 9445602264933595545760) (lf 936849886690279432) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 15973761194) (lf 819754091852234763)) (node (node (lf 12148056197) (lf 7822284280641524072506) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 7010483406417541988374) (lf 1663051) (lf 1663051)) (lf 2105589) (lf 1144034160575987723)) (node (node (lf 7449485359) (lf 1035944476218802260) (lf 7449485359) (lf 7449485359)) (node (lf 14430036119) (lf 7674737344151785357360) (lf 14430036119) (lf 14430036119)) (lf 3391773) (lf 1144030862041055260))) (node (node (node (lf 647185) (lf 136354744074360) (lf 647185) (lf 647185)) (node (lf 855787295844221098) (lf 1103509461987557396) (lf 855787295844221098) (lf 855787295844221098)) (lf 15369789603) (lf 3391859)) (node (node (lf 1279039888305635348) (lf 7822257256844736544822) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8338874188302428700867) (lf 7305577262904345001996) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 974931) (lf 981884780365135883)) (node (node (lf 127005875298467) (lf 1026938375267598394) (lf 127005875298467) (lf 127005875298467)) (node (lf 990906280989720716) (lf 1044936278955327514) (lf 990906280989720716) (lf 990906280989720716)) (lf 140204310388959) (lf 15302230044)) (node (node (lf 12148170915) (lf 8043744303011894837332) (lf 12148170915) (lf 12148170915)) (lf 52232909840411) (lf 3375413) (lf 136354743648284)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981884785868357686) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915996881045) (lf 1026943874704867414) (lf 103915996881045) (lf 103915996881045)) (lf 1008927827197329612) (lf 3440961)) (node (node (lf 14161207443) (lf 1026922981701926964) (lf 14161207443) (lf 14161207443)) (node (lf 11732696719070832541742) (lf 1103509465343000646) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 131407143526599) (lf 98959536390155)) (node (node (lf 6510092321) (lf 1035940076695896118) (lf 6510092321) (lf 6510092321)) (node (lf 8412670172895966150788) (lf 5903633724897170210836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2023543) (lf 1008911876090232843)) (node (node (lf 15637880969) (lf 8043735284817523802176) (lf 15637880969) (lf 15637880969)) (node (lf 14295916739) (lf 7305766425083811184672) (lf 14295916739) (lf 14295916739)) (lf 3514795) (lf 125356539822108))) (node (node (node (lf 9463472261) (lf 1116998272247857216) (lf 9463472261) (lf 9463472261)) (node (lf 105015777091751) (lf 9371981937213971415130) (lf 105015777091751) (lf 105015777091751)) (lf 140202699612375) (lf 3178833)) (node (node (lf 116560313360516) (lf 1117004869854494772) (lf 116560313360516) (lf 116560313360516)) (node (lf 1441187619047604256) (lf 8559964864919107715080) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 15638257893) (lf 100067101294603)) (node (node (lf 15235113123) (lf 1026940574022451254) (lf 15235113123) (lf 15235113123)) (node (lf 1712327) (lf 8191075026037589147668) (lf 1712327) (lf 1712327)) (lf 17114783959) (lf 1117009263874179083)) (node (node (lf 103915460059301) (lf 9150593972437638709312) (lf 103915460059301) (lf 103915460059301)) (node (lf 9003002017000365523092) (lf 855785095410728998) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260687) (lf 1035933474257109020))) (node (node (node (lf 1122437) (lf 125358688272470) (lf 1122437) (lf 1122437)) (node (lf 12953526453) (lf 1103509461182251016) (lf 12953526453) (lf 12953526453)) (lf 15101304993) (lf 3318163)) (node (node (lf 50031738724379) (lf 8486484157588052852788) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 8560145008904202862600) (lf 1597507) (lf 1597507)) (lf 8523735143) (lf 954862082686615563)) (node (node (lf 125906229502117) (lf 8486367067296275890234) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758980291) (lf 8560009908611962896406) (lf 13758980291) (lf 13758980291)) (lf 2007229) (lf 1144037459110920203)) (node (node (lf 7449468967) (lf 125358688534614) (lf 7449468967) (lf 7449468967)) (node (lf 1761493) (lf 1044942878038360132) (lf 1761493) (lf 1761493)) (lf 3227941) (lf 1117010363385823260))) (node (node (node (lf 3288473613) (lf 6863008549512073887796) (lf 3288473613) (lf 3288473613)) (node (lf 12953559227) (lf 134702523777060) (lf 12953559227) (lf 12953559227)) (lf 1859779) (lf 3408249)) (node (node (lf 1319067) (lf 8486340043499488362550) (lf 1319067) (lf 1319067)) (node (lf 13758931139) (lf 8559955859918876213260) (lf 13758931139) (lf 13758931139)) (lf 1666396739890462770) (lf 1116992771199516683)) (node (node (lf 11208532105) (lf 9150566947541339553850) (lf 11208532105) (lf 11208532105)) (node (lf 5302214727) (lf 828753601639006240) (lf 5302214727) (lf 5302214727)) (lf 1153061708850118846) (lf 864790088797028380)) (node (node (lf 12282388627) (lf 1026940576035717204) (lf 12282388627) (lf 12282388627)) (lf 1558295504352788506) (lf 3522869) (lf 1144050653250650140)))) (node (node (node (node (lf 1335443) (lf 1144014372453990454) (lf 1335443) (lf 1335443)) (node (lf 9002857884217955877012) (lf 1117018066275729494) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 69825498701915) (lf 3178821)) (node (node (lf 46731190509587) (lf 7822284277342989189172) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953575607) (lf 1103509466953613406) (lf 12953575607) (lf 12953575607)) (lf 135805726941351) (lf 13690437643)) (node (node (lf 2617548835) (lf 8043735279319965663286) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106338197510) (lf 8559964871516177481748) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8121147447) (lf 116561923440651)) (node (node (lf 1044936279761125512) (lf 9150539929242110165056) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14430134419) (lf 8191237162221244547104) (lf 14430134419) (lf 14430134419)) (lf 3211529) (lf 954865381221548060))) (node (node (node (lf 11074117765) (lf 123158993928288) (lf 11074117765) (lf 11074117765)) (node (lf 105015642841239) (lf 1144039664711090272) (lf 105015642841239) (lf 105015642841239)) (lf 1144037465621479638) (lf 3424597)) (node (node (lf 12282159251) (lf 8265096207105371308084) (lf 12282159251) (lf 12282159251)) (node (lf 141300197744817) (lf 7010483398720960593928) (lf 141300197744817) (lf 141300197744817)) (lf 1908967) (lf 116559775957003)) (node (node (lf 11611185315) (lf 9150593966940080570422) (lf 11611185315) (lf 11611185315)) (node (lf 15638077637) (lf 7453250299084138692628) (lf 15638077637) (lf 15638077637)) (lf 16577650871) (lf 125358687567883)) (node (node (lf 846773498580123812) (lf 1144039662563606592) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12618104422856248672278) (lf 936849888703545382) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3227927) (lf 123158993305628))) (node (node (node (lf 614411) (lf 1008926174841929818) (lf 614411) (lf 614411)) (node (lf 1531963) (lf 1103472078591655956) (lf 1531963) (lf 1531963)) (lf 17248821409) (lf 3490145)) (node (node (lf 14698111123) (lf 9150593965840568942644) (lf 14698111123) (lf 14698111123)) (node (lf 5033746499) (lf 5903624713299868942348) (lf 5033746499) (lf 5033746499)) (lf 909393) (lf 1035926877187244043)) (node (node (lf 10846928735012479320070) (lf 125358017298490) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724082829) (lf 855785094336987158) (lf 114912724082829) (lf 114912724082829)) (lf 69826438225983) (lf 1117019159478976523)) (node (node (lf 12953460909) (lf 1035947774753685594) (lf 12953460909) (lf 12953460909)) (node (lf 2040023) (lf 1071965575314260038) (lf 2040023) (lf 2040023)) (lf 3260711) (lf 1035947767908483100))) (node (node (node (lf 5435957257) (lf 7896026217641687826484) (lf 5435957257) (lf 5435957257)) (node (lf 12953559213) (lf 1103509463195516966) (lf 12953559213) (lf 12953559213)) (lf 1099005867797004452) (lf 3506553)) (node (node (lf 1269911) (lf 7822284278442500816950) (lf 1269911) (lf 1269911)) (node (lf 125907840311491) (lf 828747003226963980) (lf 125907840311491) (lf 125907840311491)) (lf 2007219) (lf 954865381221548043)) (node (node (lf 15637815463) (lf 1117018064396681274) (lf 15637815463) (lf 15637815463)) (node (lf 7449862223) (lf 8560036935707285307424) (lf 7449862223) (lf 7449862223)) (lf 17249067233) (lf 981883680853491740)) (node (node (lf 1482805) (lf 1026943874570649684) (lf 1482805) (lf 1482805)) (lf 122610245066955) (lf 3522871) (lf 954862088592457780))))) (node (node (node (node (node (lf 286725) (lf 1116991675178090548) (lf 286725) (lf 286725)) (node (lf 169328347742228) (lf 9150621005030519259220) (lf 169328347742228) (lf 169328347742228)) (lf 999919527894007962) (lf 3522875)) (node (node (lf 1812111379) (lf 9150404814656219037748) (lf 1812111379) (lf 1812111379)) (node (lf 35738356244527) (lf 134703463465030) (lf 35738356244527) (lf 35738356244527)) (lf 61029942616135) (lf 3359103)) (node (node (lf 1827007) (lf 8486367065097252634678) (lf 1827007) (lf 1827007)) (node (lf 15369674949) (lf 828750301761896460) (lf 15369674949) (lf 15369674949)) (lf 1859763) (lf 1116994970222805003)) (node (node (lf 11879620745) (lf 954875284074168384) (lf 11879620745) (lf 11879620745)) (node (lf 1728595) (lf 855785095008075808) (lf 1728595) (lf 1728595)) (lf 1157564758855778496) (lf 1144013269854748700))) (node (node (node (lf 872488965) (lf 125356809224250) (lf 872488965) (lf 872488965)) (node (lf 11437260579116744491030) (lf 8486511200076538052698) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 69825364451407) (lf 3211591)) (node (node (lf 46732801187861) (lf 9150449850652492824628) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325175) (lf 828743704423596040) (lf 17114325175) (lf 17114325175)) (lf 8781695141208057757862) (lf 123151744991239)) (node (node (lf 6644097059) (lf 8043744286519220420662) (lf 6644097059) (lf 6644097059)) (node (lf 15503909063) (lf 6493974571253223391252) (lf 15503909063) (lf 15503909063)) (lf 7986798647) (lf 126457528238091)) (node (node (lf 1342097980609806346) (lf 9371909865326282195008) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 186922681647172) (lf 8560289137286418513952) (lf 186922681647172) (lf 186922681647172)) (lf 3195149) (lf 1116994970222805020))) (node (node (node (lf 7231862348606289805445) (lf 981901278542774356) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 9076653869361651826838) (lf 1144050660095803512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1585320401457250336) (lf 3424599)) (node (node (lf 2214780937) (lf 8043744285419708792884) (lf 2214780937) (lf 2214780937)) (node (lf 141300197630113) (lf 828753600028393480) (lf 141300197630113) (lf 141300197630113)) (lf 16040681643) (lf 126455380754443)) (node (node (lf 12148121765) (lf 9150620988537844842550) (lf 12148121765) (lf 12148121765)) (node (lf 1712265) (lf 1071957876316946452) (lf 1712265) (lf 1712265)) (lf 25233924214) (lf 125358956036107)) (node (node (lf 3288719403) (lf 981901280690258004) (lf 3288719403) (lf 3288719403)) (node (lf 14967038151) (lf 999900284157935664) (lf 14967038151) (lf 14967038151)) (lf 3195163) (lf 1008922871206674460))) (node (node (node (lf 11543879812) (lf 125359359361120) (lf 11543879812) (lf 11543879812)) (node (lf 1414162721943142426) (lf 1103490770289606676) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 15504023779) (lf 3285391)) (node (node (lf 18143888236557) (lf 9150620987438333214772) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 828743704692031500) (lf 15235342531) (lf 15235342531)) (lf 860209) (lf 112162400288779)) (node (node (lf 12282290339) (lf 9150539925943575281722) (lf 12282290339) (lf 12282290339)) (node (lf 936861435992506508) (lf 828750302701420570) (lf 936861435992506508) (lf 936861435992506508)) (lf 141304358953183) (lf 116559775957020)) (node (node (lf 3959873587) (lf 136354744336504) (lf 3959873587) (lf 3959873587)) (lf 136354475983060) (lf 3178801) (lf 1117015860944044060)))) (node (node (node (node (lf 548875) (lf 112162401255478) (lf 548875) (lf 548875)) (node (lf 99517816152213) (lf 8486484176279750525014) (lf 99517816152213) (lf 99517816152213)) (lf 15101305045) (lf 3350935)) (node (node (lf 12013707411) (lf 7822257255745224917044) (lf 12013707411) (lf 12013707411)) (node (lf 69823216705591) (lf 1103509464806129726) (lf 69823216705591) (lf 69823216705591)) (lf 61029808136231) (lf 3506559)) (node (node (lf 6509830173) (lf 963882482657837110) (lf 6509830173) (lf 6509830173)) (node (lf 117111747289221) (lf 828753600296828940) (lf 117111747289221) (lf 117111747289221)) (lf 2007269) (lf 963875879145439243)) (node (node (lf 12416589961) (lf 1117004870659801152) (lf 12416589961) (lf 12416589961)) (node (lf 6107619411) (lf 999900283084193824) (lf 6107619411) (lf 6107619411)) (lf 3318163) (lf 963870381587218460))) (node (node (node (lf 4630618117) (lf 981890283426496576) (lf 4630618117) (lf 4630618117)) (node (lf 11437512784544503480342) (lf 1117018066544164954) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 15101321435) (lf 3342663)) (node (node (lf 116558232961156) (lf 981896881033134132) (lf 116558232961156) (lf 116558232961156)) (node (lf 175926223028272) (lf 828744803935240200) (lf 175926223028272) (lf 175926223028272)) (lf 1908841) (lf 136347495137291)) (node (node (lf 15235063971) (lf 9150548930943806783542) (lf 15235063971) (lf 15235063971)) (node (lf 1630405) (lf 7305631310497920057364) (lf 1630405) (lf 1630405)) (lf 16712130775) (lf 981901273039798283)) (node (node (lf 102266125508770) (lf 9150566950839874437184) (lf 102266125508770) (lf 102266125508770)) (node (lf 14295916693) (lf 1044936279626416164) (lf 14295916693) (lf 14295916693)) (lf 3162383) (lf 981890277923356700))) (node (node (node (lf 581639) (lf 1144030865128407124) (lf 581639) (lf 581639)) (node (lf 12953526455) (lf 134702523547656) (lf 12953526455) (lf 12953526455)) (lf 17248821471) (lf 3440987)) (node (node (lf 153933775552520) (lf 9371909858729212428340) (lf 153933775552520) (lf 153933775552520)) (node (lf 9445602264933595480224) (lf 999900281473581064) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 15973564586) (lf 837768490630152203)) (node (node (lf 15369412773) (lf 7896071256936496496698) (lf 15369412773) (lf 15369412773)) (node (lf 1486230763019452426) (lf 7305631311597431685142) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 2105565) (lf 125359358738443)) (node (node (lf 3154468903) (lf 1117009269511618644) (lf 3154468903) (lf 3154468903)) (node (lf 16577650839) (lf 8191291214212866113584) (lf 16577650839) (lf 16577650839)) (lf 3440925) (lf 981902372551442460))) (node (node (node (lf 9961593105863934033926) (lf 139653278957694) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 855787295844221082) (lf 1103512760522489876) (lf 855787295844221082) (lf 855787295844221082)) (lf 1892579) (lf 3424627)) (node (node (lf 1279039888305635340) (lf 7896044233139708969014) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1613893) (lf 7453151215494289850380) (lf 1613893) (lf 1613893)) (lf 974899) (lf 1008906378532012043)) (node (node (lf 126456052375714) (lf 9150548933142830039098) (lf 126456052375714) (lf 126456052375714)) (node (lf 5436465227) (lf 7305649331493499338784) (lf 5436465227) (lf 5436465227)) (lf 140204310388927) (lf 136350985551900)) (node (node (lf 12148170899) (lf 1026938377012428884) (lf 12148170899) (lf 12148170899)) (lf 1558297154224275530) (lf 3391797) (lf 139653278580764)))) (node (node (node (node (lf 1204357) (lf 1008906383632629814) (lf 1204357) (lf 1204357)) (node (lf 9002857885867424759972) (lf 9150593984532266614870) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1826911) (lf 3506497)) (node (node (lf 12013756563) (lf 9150422829054728552500) (lf 12013756563) (lf 12013756563)) (node (lf 106115691405495) (lf 1103503968053215306) (lf 106115691405495) (lf 106115691405495)) (lf 131407143526567) (lf 100059182235659)) (node (node (lf 53330676293649) (lf 1117004869988712502) (lf 53330676293649) (lf 53330676293649)) (node (lf 1630279) (lf 6493929535256949604372) (lf 1630279) (lf 1630279)) (lf 8523817079) (lf 125357210992651)) (node (node (lf 828759099600830600) (lf 8265096213702441074752) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14295916691) (lf 7674701306558673305632) (lf 14295916691) (lf 14295916691)) (lf 3547567) (lf 1116992771199516700))) (node (node (node (lf 10000343173) (lf 1144019870012129344) (lf 10000343173) (lf 10000343173)) (node (lf 105015777091735) (lf 9372063002007264231514) (lf 105015777091735) (lf 105015777091735)) (lf 14967070935) (lf 3211601)) (node (node (lf 1237015) (lf 1144026467618766900) (lf 1237015) (lf 1237015)) (node (lf 175926222913568) (lf 6125039683181291503624) (lf 175926222913568) (lf 175926222913568)) (lf 15638257893) (lf 102266124582923)) (node (node (lf 8338730055520019054755) (lf 9150566945342316298294) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1908935) (lf 8560009907512451268628) (lf 1908935) (lf 1908935)) (lf 17114783927) (lf 1144030862041055243)) (node (node (lf 95119232770189) (lf 9371954901322555981888) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 882806693175001126) (lf 1761367) (lf 1761367)) (lf 3293455) (lf 1116998268757737500))) (node (node (node (lf 106507) (lf 1035945573582946390) (lf 106507) (lf 106507)) (node (lf 16711622837) (lf 1103509461450686476) (lf 16711622837) (lf 16711622837)) (lf 123709890896033) (lf 3375457)) (node (node (lf 10404368996933625331722) (lf 9150566944242804670516) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 4765294659) (lf 8191246156226359771144) (lf 4765294659) (lf 4765294659)) (lf 17114718439) (lf 963869282075574283)) (node (node (lf 125905692565637) (lf 9150449853951027707962) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698520779) (lf 828753600967917590) (lf 14698520779) (lf 14698520779)) (lf 1810621) (lf 126459138850827)) (node (node (lf 7449600047) (lf 1144031966787518550) (lf 7449600047) (lf 7449600047)) (node (lf 16711868629) (lf 936857586492899398) (lf 16711868629) (lf 16711868629)) (lf 3162407) (lf 1144031961552699420))) (node (node (node (lf 5435957261) (lf 7084369478396991160372) (lf 5435957261) (lf 5435957261)) (node (lf 12685107381) (lf 1103489671851704356) (lf 12685107381) (lf 12685107381)) (lf 1859747) (lf 3424633)) (node (node (lf 1319063) (lf 9150422830154240180278) (lf 1319063) (lf 1319063)) (node (lf 14295802051) (lf 8781316788803793485836) (lf 14295802051) (lf 14295802051)) (lf 2023669) (lf 1144014369366392843)) (node (node (lf 15637733541) (lf 1026943872825819194) (lf 15637733541) (lf 15637733541)) (node (lf 6375989323) (lf 7231871362397781671968) (lf 6375989323) (lf 6375989323)) (lf 1153061708849987774) (lf 112162266054684)) (node (node (lf 12550824099) (lf 8486484175180238897236) (lf 12550824099) (lf 12550824099)) (lf 12765570287405265141786) (lf 3359031) (lf 819754099771097140)))) (node (node (node (node (lf 1597587) (lf 864793394579767354) (lf 1597587) (lf 1597587)) (node (lf 9002857885867424645268) (lf 1144039664040001622) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 69825498701911) (lf 3195205)) (node (node (lf 3557007381) (lf 8043645206227906461748) (lf 3557007381) (lf 3557007381)) (node (lf 140200686117047) (lf 1103512766159634536) (lf 140200686117047) (lf 140200686117047)) (lf 131407143297191) (lf 116553869918219)) (node (node (lf 2885984291) (lf 8265096208204882935862) (lf 2885984291) (lf 2885984291)) (node (lf 12027736550504384708614) (lf 5903651739295679725588) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8523800679) (lf 117661435084811)) (node (node (lf 1044936280432230536) (lf 9371900858127027437632) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14698569923) (lf 8191246169420499304480) (lf 14698569923) (lf 14698569923)) (lf 3227913) (lf 963872580610506780))) (node (node (node (lf 13221601413) (lf 15302492332) (lf 13221601413) (lf 13221601413)) (node (lf 7010591510958326464662) (lf 9150621011627589025888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1843297) (lf 3490133)) (node (node (lf 14429905047) (lf 1026937275353301044) (lf 14429905047) (lf 14429905047)) (node (lf 106115557171377) (lf 7305631303900850290696) (lf 106115557171377) (lf 106115557171377)) (lf 16712016101) (lf 117659287601163)) (node (node (lf 12148056227) (lf 9371954895824997842998) (lf 12148056227) (lf 12148056227)) (node (lf 1908933) (lf 855785094202769428) (lf 1908933) (lf 1908933)) (lf 9372063017957162926262) (lf 1035945568885194763)) (node (node (lf 792728653582860428) (lf 9150620994035402981440) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12618104419007622332438) (lf 999900283486847014) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3277079) (lf 15302492188))) (node (node (node (lf 1155085) (lf 125358956707930) (lf 1155085) (lf 1155085)) (node (lf 34638576050203) (lf 1103473178103300116) (lf 34638576050203) (lf 34638576050203)) (lf 141302345375905) (lf 3514795)) (node (node (lf 14698373275) (lf 9371954894725486215220) (lf 14698373275) (lf 14698373275)) (node (lf 13356277955) (lf 6051198665889813790732) (lf 13356277955) (lf 13356277955)) (lf 909361) (lf 1116991671687872523)) (node (node (lf 10847144907794593103878) (lf 1117004870257147962) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 936849887629803542) (lf 112713566560397) (lf 112713566560397)) (lf 1720444884563640414) (lf 1144040757645852683)) (node (node (lf 12886352044) (lf 1117012568046501978) (lf 12886352044) (lf 12886352044)) (node (lf 1843413) (lf 1044949475108126800) (lf 1843413) (lf 1843413)) (lf 3309863) (lf 1117012562409111580))) (node (node (node (lf 3288604689) (lf 8043600170231632674868) (lf 3288604689) (lf 3288604689)) (node (lf 12685058221) (lf 134702523875376) (lf 12685058221) (lf 12685058221)) (lf 9003056068993060733092) (lf 3539321)) (node (node (lf 1564827) (lf 7896071254737473241142) (lf 1564827) (lf 1564827)) (node (lf 125908377182403) (lf 7305604284502109274124) (lf 125908377182403) (lf 125908377182403)) (lf 2023651) (lf 963872580610506763)) (node (node (lf 12416508041) (lf 1144039662160953402) (lf 12416508041) (lf 12416508041)) (node (lf 1712209) (lf 8560054950105794822176) (lf 1712209) (lf 1712209)) (lf 17249067201) (lf 1008905279020367900)) (node (node (lf 29140480991253) (lf 9371954912317672259668) (lf 29140480991253) (lf 29140480991253)) (lf 999920078253867210) (lf 3359035) (lf 963869287847215156))))) (node (node (node (node (node (lf 548869) (lf 1144013272942362676) (lf 548869) (lf 548869)) (node (lf 101716973740181) (lf 9372062998708729348180) (lf 101716973740181) (lf 101716973740181)) (lf 15101305051) (lf 3211583)) (node (node (lf 1812127763) (lf 9371765743541136310324) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956091) (lf 134704134553680) (lf 69823350956091) (lf 69823350956091)) (lf 61029942616103) (lf 3383707)) (node (node (lf 999903581619568790) (lf 9150449851752004452406) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 14295801989) (lf 7305631306099873546252) (lf 14295801989) (lf 14295801989)) (lf 1728691) (lf 1144016568389681163)) (node (node (lf 15637815461) (lf 1008918479602712640) (lf 15637815461) (lf 15637815461)) (node (lf 5839167571) (lf 882806692772347936) (lf 5839167571) (lf 5839167571)) (lf 3162371) (lf 837769590141796380))) (node (node (node (lf 2483101701) (lf 1116994973712973882) (lf 2483101701) (lf 2483101701)) (node (lf 11437512784544503578662) (lf 9150593986731289870426) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 69825364418639) (lf 3227975)) (node (node (lf 117110136283283) (lf 9371810779537410097204) (lf 117110136283283) (lf 117110136283283)) (node (lf 1144019871287689398) (lf 7674512142180183867400) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 9076843046387410583718) (lf 123151744991243)) (node (node (lf 11208532131) (lf 8265105215404137693238) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 828750302298767380) (lf 127008023044291) (lf 127008023044291)) (lf 7986667575) (lf 136353133035531)) (node (node (lf 11611234467) (lf 8265123235300205346880) (lf 11611234467) (lf 11611234467)) (node (lf 186922681647124) (lf 8781695102167609573408) (lf 186922681647124) (lf 186922681647124)) (lf 3244301) (lf 1144016568389681180))) (node (node (node (lf 73735) (lf 1008922876307046484) (lf 73735) (lf 73735)) (node (lf 9076653868811560468630) (lf 9372063008604333998182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 193520556703776) (lf 3490135)) (node (node (lf 2214764553) (lf 8265105214304626065460) (lf 2214764553) (lf 2214764553)) (node (lf 7121298999747529801888) (lf 8560054936911655288840) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 15235375275) (lf 136350985551883)) (node (node (lf 11611185285) (lf 9371981917422762115126) (lf 11611185285) (lf 11611185285)) (node (lf 1908873) (lf 6493974572352735019030) (lf 1908873) (lf 1908873)) (lf 25233924200) (lf 1035947767908483083)) (node (node (lf 3288719399) (lf 1008922878454530132) (lf 3288719399) (lf 3288719399)) (node (lf 14967038103) (lf 1044936280431722544) (lf 14967038103) (lf 14967038103)) (lf 3277083) (lf 125358553333788))) (node (node (node (lf 13691363460) (lf 1117015864433901664) (lf 13691363460) (lf 13691363460)) (node (lf 11584834533905444192282) (lf 1103496267847827476) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1876195) (lf 3482023)) (node (node (lf 10477894764999764770828) (lf 9372062981116543303732) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14161633475) (lf 7010429357724455305228) (lf 14161633475) (lf 14161633475)) (lf 663601) (lf 954863182198259723)) (node (node (lf 15503515811) (lf 9371900854828492554298) (lf 15503515811) (lf 15503515811)) (node (lf 990906280989769868) (lf 8191075029336124031002) (lf 990906280989769868) (lf 990906280989769868)) (lf 141304358953151) (lf 119858310889500)) (node (node (lf 12282405043) (lf 139653279219838) (lf 12282405043) (lf 12282405043)) (lf 1794139) (lf 3244337) (lf 1144037459110920220)))) (node (node (node (node (lf 286739) (lf 954863188104085558) (lf 286739) (lf 286739)) (node (lf 103916265447573) (lf 9150566962934502342742) (lf 103916265447573) (lf 103916265447573)) (lf 15101305037) (lf 3375425)) (node (node (lf 14161191059) (lf 8043618184630142189620) (lf 14161191059) (lf 14161191059)) (node (lf 69823216672815) (lf 1103509465208782916) (lf 69823216672815) (lf 69823216672815)) (lf 108203214782563847118798886) (lf 3539327)) (node (node (lf 53330676293661) (lf 1008918478931623990) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311429) (lf 909828289194442764) (lf 125907840311429) (lf 125907840311429)) (lf 2007253) (lf 981890277923356683)) (node (node (lf 15637881009) (lf 1144026468424073280) (lf 15637881009) (lf 15637881009)) (node (lf 14430150867) (lf 1044936279357980704) (lf 14430150867) (lf 14430150867)) (lf 3350935) (lf 981884780365135900))) (node (node (node (lf 4630683653) (lf 1008911881190768704) (lf 4630683653) (lf 4630683653)) (node (lf 101717107957927) (lf 1144039664308437082) (lf 101717107957927) (lf 101717107957927)) (lf 140202833862871) (lf 3162443)) (node (node (lf 116560313360530) (lf 1008918478797406260) (lf 116560313360530) (lf 116560313360530)) (node (lf 175926223028256) (lf 7305586267904576503816) (lf 175926223028256) (lf 175926223028256)) (lf 8121032807) (lf 139646432673803)) (node (node (lf 11476983971) (lf 9371909859828724056118) (lf 11476983971) (lf 11476983971)) (node (lf 15637995717) (lf 7453205263087864905748) (lf 15637995717) (lf 15637995717)) (lf 16712130743) (lf 125358553333771)) (node (node (lf 97318390292645) (lf 1026943873228472384) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832803989) (lf 828755801064947750) (lf 14832803989) (lf 14832803989)) (lf 3211535) (lf 1008911876090232860))) (node (node (node (lf 1122313) (lf 981902378054402134) (lf 1122313) (lf 1122313)) (node (lf 136902151184567) (lf 1103489669972656136) (lf 136902151184567) (lf 136902151184567)) (lf 123710025113761) (lf 3490139)) (node (node (lf 153933775536136) (lf 8265123228703135580212) (lf 153933775536136) (lf 153933775536136)) (node (lf 9445602264933327044768) (lf 1044936277747367944) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 15168258218) (lf 864790088797028363)) (node (node (lf 15369281669) (lf 8043645209526441345082) (lf 15369281669) (lf 15369281669)) (node (lf 12175256455500754599946) (lf 7674566193072293806102) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2105533) (lf 1035951066443415563)) (node (node (lf 4228243499) (lf 1144030867275890772) (lf 4228243499) (lf 4228243499)) (node (lf 9076798001593970114710) (lf 1044939579503476798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490077) (lf 1008923970718318620))) (node (node (node (lf 1140957193) (lf 1117019162968784998) (lf 1140957193) (lf 1140957193)) (node (lf 855787295844155546) (lf 1103509462121775126) (lf 855787295844155546) (lf 855787295844155546)) (lf 15504007363) (lf 3252619)) (node (node (lf 1279038238836817932) (lf 8264979114614571089974) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1459212463387459588) (lf 7674512144379207122956) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 811059) (lf 125356539822091)) (node (node (lf 11879637157) (lf 9371909862027747311674) (lf 11879637157) (lf 11879637157)) (node (lf 5436465223) (lf 8191093047033168429088) (lf 5436465223) (lf 5436465223)) (lf 140203773386943) (lf 819754091852234780)) (node (node (lf 12550856883) (lf 9150548947436481200212) (lf 12550856883) (lf 12550856883)) (lf 1558297154224275482) (lf 3424565) (lf 1117019159478976540)))) (node (node (node (node (lf 1335429) (lf 125356540788790) (lf 1335429) (lf 1335429)) (node (lf 9002857885867424759956) (lf 9371954913417183887446) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 53332690034775) (lf 3522881)) (node (node (lf 7748434236364146507923) (lf 9371783757939645825076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575611) (lf 1103509465611436106) (lf 12953575611) (lf 12953575611)) (lf 127008828350631) (lf 102258473926667)) (node (node (lf 15101075617) (lf 1144026467752984630) (lf 15101075617) (lf 15101075617)) (node (lf 56630687948871) (lf 828744804740546580) (lf 56630687948871) (lf 56630687948871)) (lf 8121147495) (lf 1035933474257109003)) (node (node (lf 1044936280432230564) (lf 1026937276158607424) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14698602707) (lf 8191210140623480274976) (lf 14698602707) (lf 14698602707)) (lf 3383707) (lf 1144014369366392860))) (node (node (node (lf 13221568645) (lf 116561924161620) (lf 13221568645) (lf 13221568645)) (node (lf 101717107859607) (lf 1035953273654001760) (lf 101717107859607) (lf 101717107859607)) (lf 17114587355) (lf 3375445)) (node (node (lf 5838921751) (lf 7896161325630509187124) (lf 5838921751) (lf 5838921751)) (node (lf 106115691421873) (lf 6493974564656153624584) (lf 106115691421873) (lf 106115691421873)) (lf 16712016103) (lf 105564659515403)) (node (node (lf 1351717) (lf 9371927874227233570870) (lf 1351717) (lf 1351717)) (node (lf 1630345) (lf 828753600833699860) (lf 1630345) (lf 1630345)) (lf 16577781975) (lf 981902372551442443)) (node (node (lf 97318390243469) (lf 1035953271506518080) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 891813892429758502) (lf 52232641372183) (lf 52232641372183)) (lf 3326223) (lf 1144019866924613660))) (node (node (node (lf 221195) (lf 1117010366875762774) (lf 221195) (lf 221195)) (node (lf 16711688377) (lf 1103464382010146836) (lf 16711688377) (lf 16711688377)) (lf 17248821457) (lf 3408225)) (node (node (lf 10404369013426366930954) (lf 9371927873127721943092) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 5033730115) (lf 5534689831825006821388) (lf 5033730115) (lf 5033730115)) (lf 17047609574) (lf 981883680853491723)) (node (node (lf 8412526040113556504708) (lf 9371810782835944980538) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698504387) (lf 8560054944608236683286) (lf 14698504387) (lf 14698504387)) (lf 140753864720572) (lf 136354743648267)) (node (node (lf 1450033) (lf 1008926176989413466) (lf 1450033) (lf 1450033)) (node (lf 1843415) (lf 999907981276201030) (lf 1843415) (lf 1843415)) (lf 3211559) (lf 1008926169741606940))) (node (node (node (lf 2214731785) (lf 918834391621746740) (lf 2214731785) (lf 2214731785)) (node (lf 12685107373) (lf 1103509463061299236) (lf 12685107373) (lf 12685107373)) (lf 128108474425509) (lf 3449251)) (node (node (lf 1564833) (lf 9371783759039157452854) (lf 1564833) (lf 1564833)) (node (lf 15369543875) (lf 6125012663782550487052) (lf 15369543875) (lf 15369543875)) (lf 2007267) (lf 864793387331960843)) (node (node (lf 12416589991) (lf 9150593969139103825978) (lf 12416589991) (lf 12416589991)) (node (lf 6375989319) (lf 7305658338692754096160) (lf 6375989319) (lf 6375989319)) (lf 1148553160883421374) (lf 954862082686615580)) (node (node (lf 12550824083) (lf 9150566961834990714964) (lf 12550824083) (lf 12550824083)) (lf 122610379350219) (lf 3408183) (lf 864790096044884020)))) (node (node (node (node (lf 1597603) (lf 112162669690938) (lf 1597603) (lf 1597603)) (node (lf 1499191) (lf 9150621006130030886998) (lf 1499191) (lf 1499191)) (lf 69825498701903) (lf 3227973)) (node (node (lf 5704491029) (lf 8265006135112823734324) (lf 5704491029) (lf 5704491029)) (node (lf 17114341567) (lf 5460866824533992112136) (lf 17114341567) (lf 17114341567)) (lf 135805189808295) (lf 117653515763723)) (node (node (lf 6644080675) (lf 1026937275487518774) (lf 6644080675) (lf 6644080675)) (node (lf 12027736550504854511622) (lf 828747003763834900) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 8523800663) (lf 119860458373131)) (node (node (lf 1044936280432214152) (lf 8043744292016778559552) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14698569875) (lf 8560181050895361425440) (lf 14698569875) (lf 14698569875)) (lf 3293449) (lf 981886979388424220))) (node (node (node (lf 11074183301) (lf 126457528811622) (lf 11074183301) (lf 11074183301)) (node (lf 9076653869361651925158) (lf 9372063005305799114848) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 53332689952801) (lf 3539285)) (node (node (lf 117659959222418) (lf 8486457135990288580660) (lf 117659959222418) (lf 117659959222418)) (node (lf 106115557105825) (lf 7674566185375712411656) (lf 106115557105825) (lf 106115557105825)) (lf 1908965) (lf 119858310889483)) (node (node (lf 15369281699) (lf 1035953270835429430) (lf 15369281699) (lf 15369281699)) (node (lf 1613961) (lf 936849887495585812) (lf 1613961) (lf 1613961)) (lf 2039929) (lf 1117010363385823243)) (node (node (lf 846773498580123788) (lf 9371981922920320254016) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14967038163) (lf 1044936279760633894) (lf 14967038163) (lf 14967038163)) (lf 3408153) (lf 136353133035548))) (node (node (node (lf 9887580933094851559428) (lf 1035947772606201946) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1414164371814629418) (lf 1103478675661520916) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 9445746397716005126304) (lf 3539297)) (node (node (lf 120409073868947) (lf 1035953270701211700) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624713411) (lf 6124985642184786214924) (lf 13624713411) (lf 13624713411)) (lf 7449944113) (lf 1144013269854748683)) (node (node (lf 10847144912192639614982) (lf 8043735281518988918842) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912724033677) (lf 999900282413105174) (lf 114912724033677) (lf 114912724033677)) (lf 1720444884563640382) (lf 1144050653250650123)) (node (node (lf 1466419) (lf 125359359623264) (lf 1466419) (lf 1466419)) (node (lf 16711950549) (lf 1044957171689521246) (lf 16711950549) (lf 16711950549)) (lf 3195179) (lf 1144034160575987740))) (node (node (node (lf 5436088337) (lf 8264961099116549947444) (lf 5436088337) (lf 5436088337)) (node (lf 864795044787683500) (lf 1103503966308384816) (lf 864795044787683500) (lf 864795044787683500)) (lf 1099004218327990436) (lf 3187075)) (node (node (lf 1826971) (lf 8043645207327418089526) (lf 1826971) (lf 1826971)) (node (lf 14295867589) (lf 7453178237092054122508) (lf 14295867589) (lf 14295867589)) (lf 2023635) (lf 981886979388424203)) (node (node (lf 15637880999) (lf 9150620990736868098106) (lf 15637880999) (lf 15637880999)) (node (lf 1513262256791076880) (lf 828759099197227040) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 17249018081) (lf 125356405587996)) (node (node (lf 169328347856932) (lf 1035953272848695380) (lf 169328347856932) (lf 169328347856932)) (lf 999920078253867162) (lf 3391803) (lf 981883686356729908))))) (node (node (node (node (node (lf 155659) (lf 837769597792239670) (lf 155659) (lf 155659)) (node (lf 103915996995749) (lf 8265123247394833252438) (lf 103915996995749) (lf 103915996995749)) (lf 14832853205) (lf 3244351)) (node (node (lf 10134659219) (lf 7084387492795500675124) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956087) (lf 134705745166440) (lf 69823350956087) (lf 69823350956087)) (lf 57731273252903) (lf 3408255)) (node (node (lf 1318945) (lf 9371810780636921724982) (lf 1318945) (lf 1318945)) (node (lf 15369543813) (lf 8191075021639542636556) (lf 15369543813) (lf 15369543813)) (lf 1108019663920054450) (lf 112163071459339)) (node (node (lf 12416491657) (lf 125358017347648) (lf 12416491657) (lf 12416491657)) (node (lf 6107603027) (lf 891813892027105312) (lf 6107603027) (lf 6107603027)) (lf 3187075) (lf 864791188308672540))) (node (node (node (lf 4630585349) (lf 1144016571477246010) (lf 4630585349) (lf 4630585349)) (node (lf 11437512784544503578646) (lf 9371954915616207143002) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 123710025195735) (lf 3260743)) (node (node (lf 117110136283269) (lf 954875283268862004) (lf 117110136283269) (lf 117110136283269)) (node (lf 1581121) (lf 8559955857719852957704) (lf 1581121) (lf 1581121)) (lf 9076870068535266164902) (lf 15301050379)) (node (node (lf 11476967587) (lf 1026938374999162934) (lf 11476967587) (lf 11476967587)) (node (lf 126458200121538) (lf 7010483405318030360596) (lf 126458200121538) (lf 126458200121538)) (lf 17114800375) (lf 139651667968011)) (node (node (lf 12550774955) (lf 1026940574693539904) (lf 12550774955) (lf 12550774955)) (node (lf 1531270608053633044) (lf 828753601907441700) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293453) (lf 954868679756480540))) (node (node (node (lf 188423) (lf 125358554054740) (lf 188423) (lf 188423)) (node (lf 106115288719541) (lf 1103463281693196296) (lf 106115288719541) (lf 106115288719541)) (lf 123710025212065) (lf 3359067)) (node (node (lf 153933775552532) (lf 1026938374864945204) (lf 153933775552532) (lf 153933775552532)) (node (lf 9445602264933595545776) (lf 855785093397463048) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15973761226) (lf 139649520484363)) (node (node (lf 15369347237) (lf 9372062982216054931510) (lf 15369347237) (lf 15369347237)) (node (lf 1044949476048404616) (lf 828750302432985110) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 9445854497302812360888) (lf 1117012562409111563)) (node (node (lf 4228259887) (lf 125358554316884) (lf 4228259887) (lf 4228259887)) (node (lf 16577650887) (lf 1071957878195994672) (lf 16577650887) (lf 16577650887)) (lf 3375389) (lf 1117009263874179100))) (node (node (node (lf 112161729912964) (lf 126459139424358) (lf 112161729912964) (lf 112161729912964)) (node (lf 105015911211163) (lf 1103503964429336596) (lf 105015911211163) (lf 105015911211163)) (lf 15369789635) (lf 3359091)) (node (node (lf 10477894764999764770828) (lf 7084387493895012302902) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15235375299) (lf 7231790286609372577804) (lf 15235375299) (lf 15235375299)) (lf 7047094321) (lf 963870381587218443)) (node (node (lf 15503646887) (lf 8043744288718243676218) (lf 15503646887) (lf 15503646887)) (node (lf 990904631520952460) (lf 828753601236353050) (lf 990904631520952460) (lf 990904631520952460)) (lf 141304358887647) (lf 123156845821980)) (node (node (lf 12550840499) (lf 1117019165116268646) (lf 12550840499) (lf 12550840499)) (lf 52232909905947) (lf 3309873) (lf 126459138850844)))) (node (node (node (node (lf 548899) (lf 963870387358842934) (lf 548899) (lf 548899)) (node (lf 101716973625493) (lf 9371927891819419615318) (lf 101716973625493) (lf 101716973625493)) (lf 14832804045) (lf 3408193)) (node (node (lf 12013723795) (lf 8264979113515059462196) (lf 12013723795) (lf 12013723795)) (node (lf 11732417495893935570990) (lf 1103503967784779846) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 108203214755541699262988326) (lf 11542953995)) (node (node (lf 6509830161) (lf 125358017265718) (lf 6509830161) (lf 6509830161)) (node (lf 125908377182341) (lf 1044936278015803404) (lf 125908377182341) (lf 125908377182341)) (lf 2007221) (lf 1008911876090232839)) (node (node (lf 15637815433) (lf 7896161332227578953792) (lf 15637815433) (lf 15637815433)) (node (lf 14698586323) (lf 1071957877122252832) (lf 14698586323) (lf 14698586323)) (lf 3449251) (lf 1008906378532012060))) (node (node (node (lf 4630814725) (lf 125357211877440) (lf 4630814725) (lf 4630814725)) (node (lf 101717107957911) (lf 9150621008329054142554) (lf 101717107957911) (lf 101717107957911)) (lf 17114603743) (lf 3195211)) (node (node (lf 954862087049461892) (lf 125358017249332) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1441187619047604256) (lf 7674521149379438624776) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 136904835916005) (lf 98967589650443)) (node (node (lf 12013887651) (lf 8265123229802647207990) (lf 12013887651) (lf 12013887651)) (node (lf 13356277897) (lf 7674566191972782178324) (lf 13356277897) (lf 13356277897)) (lf 17114783975) (lf 1035944469373550603)) (node (node (lf 97318390292621) (lf 8486511185782886891584) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295802005) (lf 828759099599880230) (lf 14295802005) (lf 14295802005)) (lf 3244303) (lf 125357210992668))) (node (node (node (lf 1188959098322862084) (lf 1008923975818674262) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16711622839) (lf 1103503963624030216) (lf 16711622839) (lf 16711622839)) (lf 15101305041) (lf 3539291)) (node (node (lf 1269787) (lf 1026940573888233524) (lf 1269787) (lf 1269787)) (node (lf 9445602263833815416992) (lf 7674701293364533772296) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1957999) (lf 112162266054667)) (node (node (lf 99517413499013) (lf 1026926280639512634) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410282221763) (lf 8191075027137100775446) (lf 120410282221763) (lf 120410282221763)) (lf 2007261) (lf 1117015860944044043)) (node (node (lf 4228243495) (lf 1008923977966157910) (lf 4228243495) (lf 4228243495)) (node (lf 15101255893) (lf 936856486981271620) (lf 15101255893) (lf 15101255893)) (lf 3522845) (lf 125358687567900))) (node (node (node (lf 2214731789) (lf 1144050656337707128) (lf 2214731789) (lf 2214731789)) (node (lf 846779546229620890) (lf 1103509462792863776) (lf 846779546229620890) (lf 846779546229620890)) (lf 15504007331) (lf 3375481)) (node (node (lf 1279039888305586188) (lf 1026922981836144694) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 178125514752004) (lf 8191020978444014092300) (lf 178125514752004) (lf 178125514752004)) (lf 679987) (lf 1035927976698888203)) (node (node (lf 12416508069) (lf 1026940574290886714) (lf 12416508069) (lf 12416508069)) (node (lf 6376005711) (lf 8560027928508030550048) (lf 6376005711) (lf 6376005711)) (lf 1153061708850118878) (lf 837768490630152220)) (node (node (lf 12282388643) (lf 9371909876321398472788) (lf 12282388643) (lf 12282388643)) (lf 1558297154224209946) (lf 3506485) (lf 1144040757645852700)))) (node (node (node (node (lf 1597573) (lf 1116992774689718326) (lf 1597573) (lf 1597573)) (node (lf 9002839869819446395028) (lf 1035953272982913110) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 53332690034767) (lf 3547567)) (node (node (lf 1220629) (lf 918839889179967540) (lf 1220629) (lf 1220629)) (node (lf 140200686117051) (lf 1103509466014089296) (lf 140200686117051) (lf 140200686117051)) (lf 135805726941383) (lf 105557411463179)) (node (node (lf 15033958561) (lf 7896161326730020814902) (lf 15033958561) (lf 15033958561)) (node (lf 12027664488512300269574) (lf 7674521155976508391444) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 8121147479) (lf 1144019866924613643)) (node (node (lf 1044931881714614408) (lf 8486457142587358347328) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14430134467) (lf 8560145022098342395936) (lf 14430134467) (lf 14430134467)) (lf 3178761) (lf 864793387331960860))) (node (node (node (lf 10000375941) (lf 117661435789398) (lf 10000375941) (lf 10000375941)) (node (lf 135802102669479) (lf 1117018066946818144) (lf 135802102669479) (lf 135802102669479)) (lf 17114587351) (lf 3391829)) (node (node (lf 10256777044238822162438) (lf 8043735278220454035508) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106115691323553) (lf 828750301493461000) (lf 106115691323553) (lf 106115691323553)) (lf 16712016103) (lf 13691617291)) (node (node (lf 1315079680977813508) (lf 1026943872557383734) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1712325) (lf 828755799856988180) (lf 1712325) (lf 1712325)) (lf 16577781943) (lf 1008923970718318603)) (node (node (lf 103915728511117) (lf 1117018064799334464) (lf 103915728511117) (lf 103915728511117)) (node (lf 12618104422856248672326) (lf 909828290939273254) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3162391) (lf 116561923440668))) (node (node (node (lf 352267) (lf 1144031964640034902) (lf 352267) (lf 352267)) (node (lf 1116998273120780468) (lf 1103469879568367636) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 15101206689) (lf 3440993)) (node (node (lf 12550627475) (lf 1026943872423166004) (lf 12550627475) (lf 12550627475)) (node (lf 6644342851) (lf 5682263784414951669772) (lf 6644342851) (lf 6644342851)) (lf 909417) (lf 125356405587979)) (node (node (lf 1368103) (lf 1008918479200059450) (lf 1368103) (lf 1368103)) (node (lf 119860459299010) (lf 7674638250666331865110) (lf 119860459299010) (lf 119860459299010)) (lf 2089087) (lf 139653278580747)) (node (node (lf 1369129474381430800) (lf 125358956970074) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16711950551) (lf 1044943977549987910) (lf 16711950551) (lf 16711950551)) (lf 3227943) (lf 125358956036124))) (node (node (node (lf 3288473609) (lf 7822239241346715402292) (lf 3288473609) (lf 3288473609)) (node (lf 12953559221) (lf 134702523793446) (lf 12953559221) (lf 12953559221)) (lf 1099005867797004484) (lf 3473785)) (node (node (lf 1826977) (lf 918839889314185270) (lf 1826977) (lf 1826977)) (node (lf 117111747289283) (lf 6272586616372495335436) (lf 117111747289283) (lf 117111747289283)) (lf 2007251) (lf 112162668757003)) (node (node (lf 11879637129) (lf 1035953271103864890) (lf 11879637129) (lf 11879637129)) (node (lf 7449731143) (lf 8191102054232423186464) (lf 7449731143) (lf 7449731143)) (lf 17249067257) (lf 963869282075574300)) (node (node (lf 6863008549520194945170) (lf 9371927890719907987540) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 122610379350171) (lf 3424567) (lf 112162267037748)))) (node (node (node (node (lf 106663500726404) (lf 954865387127341114) (lf 106663500726404) (lf 106663500726404)) (node (lf 34638307581975) (lf 9372062999808240975958) (lf 34638307581975) (lf 34638307581975)) (lf 52232909938767) (lf 3342661)) (node (node (lf 5704687637) (lf 1026926280236859444) (lf 5704687637) (lf 5704687637)) (node (lf 12819325111) (lf 5903624711100845686792) (lf 12819325111) (lf 12819325111)) (lf 9076870068535266394310) (lf 119852807454727)) (node (node (lf 2886000675) (lf 9150539923744552026166) (lf 2886000675) (lf 2886000675)) (node (lf 14430036163) (lf 6125039689778361270292) (lf 14430036163) (lf 14430036163)) (lf 8523800631) (lf 123158993305611)) (node (node (lf 1400875) (lf 1026938375670251584) (lf 1400875) (lf 1400875)) (node (lf 8043744303020015894674) (lf 8191264183819008819232) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3326217) (lf 1008908577555300380))) (node (node (node (lf 13221666949) (lf 136353133461624) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651925142) (lf 1117019166726881382) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 193520556818512) (lf 3359063)) (node (node (lf 2214780949) (lf 9150539922645040398388) (lf 2214780949) (lf 2214780949)) (node (lf 106115288670369) (lf 8191075019440519381000) (lf 106115288670369) (lf 106115288670369)) (lf 2040041) (lf 123156845821963)) (node (node (lf 99517413499043) (lf 1117018064128245814) (lf 99517413499043) (lf 99517413499043)) (node (lf 15637979273) (lf 999900282278887444) (lf 15637979273) (lf 15637979273)) (lf 206716307161192) (lf 1144031961552699403)) (node (node (lf 846771849111306380) (lf 9372062987713613070400) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430134471) (lf 1071957877524906022) (lf 14430134471) (lf 14430134471)) (lf 3490073) (lf 139651667968028))) (node (node (node (lf 1206973497100812292) (lf 1117012565899018330) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1414164371814629402) (lf 134702523645972) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1859683) (lf 3359079)) (node (node (lf 119859250946194) (lf 1117018063994028084) (lf 119859250946194) (lf 119859250946194)) (node (lf 13624729795) (lf 6272559594774731063308) (lf 13624729795) (lf 13624729795)) (lf 7449747505) (lf 837769590141796363)) (node (node (lf 10847144912193109417990) (lf 8265096210403906191418) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 121510062301325) (lf 1044936278686892054) (lf 121510062301325) (lf 121510062301325)) (lf 1720444884563509310) (lf 98967589650460)) (node (node (lf 3691421747) (lf 1144037464345657440) (lf 3691421747) (lf 3691421747)) (node (lf 2040021) (lf 1071978769453793374) (lf 2040021) (lf 2040021)) (lf 3244331) (lf 125359358738460))) (node (node (node (lf 5436219409) (lf 1026920782678638644) (lf 5436219409) (lf 5436219409)) (node (lf 1564735) (lf 1103509463866605616) (lf 1564735) (lf 1564735)) (lf 1099005867796758692) (lf 3219847)) (node (node (lf 1564823) (lf 8265006136212335362102) (lf 1564823) (lf 1564823)) (node (lf 15369609413) (lf 8781343810401557757964) (lf 15369609413) (lf 15369609413)) (lf 2023603) (lf 125356808290315)) (node (node (lf 15637733513) (lf 9371981919621785370682) (lf 15637733513) (lf 15637733513)) (node (lf 15101206733) (lf 7010555469509138186272) (lf 15101206733) (lf 15101206733)) (lf 17249018049) (lf 1035926877187244060)) (node (node (lf 169328347856916) (lf 1117018066141511764) (lf 169328347856916) (lf 169328347856916)) (lf 999920078253801626) (lf 3440955) (lf 1008905284121002036))))))
set_option maxRecDepth 524288 in
private def p24572 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf2405e4cdb991a056266cc4fb0a8d324e649815c99af079410942bb8576155266ac5310af210b42b94cd388ca11da668c1d90b15333e2bd8570999b103c2aa4ccb815602c404582129993135423584cc998f0b4c18b4cc588ca1332649cc930639330e23584a48adb15b426a4cbf8a12155265cc3b5016d32de1ec82568d0b0b6c19346818a1e142412b467f890e0b4c18c467d8a6215ba33ac019011e08540aa466d8c2a0ab2335c5790a6210b42b746698cb210fa2f2c6690bc9090e645859d009d08ee11d84ff0485057e0af8c93063119a62cd804e8ccf014c65f45b3809216ca002c04b0009175e02485d68343015c0d0466580f20df2330c1cf1971197e0298cb68ba7072c2e9404f808a013a0acc04902b1017e029805e8347015c0d140d380aa034a18dc04b06350c660258318869701641a5431780960c5a18ec04b0639035602a80d482bb01240ae4161809205820afc04902bd02de02380b680bb014c02e434d80b20d3232dc6750cd5190e33a86428bef19d42fb45c98d0217222e8c66d0ba118b633e86688b0b19f42c246178cfa18b230ac6170c29180e30b86028be3185c2f845cf8c2e173a2e0c6170b81196632d86588c9b196c326463b8cb618ea2e6c65b0b99187e332866089e31a14278461b8d0a197a305c60b0c3d004633f80108b1319fc30d44f18cce13c2008c589002116162c280109977012465d4c1f8a12307a23cc50b08f1085e28782168433143c10c447f8a1611fa23dc50b08f511f6285847c876314341d842158a1e085210dc50f0435084e28782128a8f14242a34c038a1e300a660c5790aa91826238801e883f160c2aa41d7838e01ec0eb42a98842107c304829083af0aa40eb4c898ae613ec2664137823204da166c39508010a3e0e78049051e0b3464446078a96154c16345d7839e096c6448291059b175c3368606858b0b342a682c48b63106c426415b8092056a035c5b100d532fe2c6805e997b18842cb45ad80d618bc2d64cbb83963222317c67f0c5d16ae022806b0b5619f42cb804f000616ca65cc055010a087c2dc4cb78046017a65ac06b0b5619f42cb804e8cd316ac03545b38b66056a304c60900d5198e340866909e10a3e12d828e8c1316c43318608996703fc11e461d8cda18722c6c58d00d532c665482b2995f166c2d241a184b60682656c38b082a0fb2328c285055517f634385e18d0217f22d3c5e10ca2169a655c1b50bb532a63398610994f0c8c1e64ca5870e32022c8c5910c75328e61084409943144c2a04c4f8d0e192634086488bf7313c2fd46738cea19ca322c6450cb61a2a31bc6810c6d327e0f081fe98bb0aac62e85fa993b31c40fe4c9b8a3a106c2af4c9983c207f264bc5f10c2e19ec5f74c758be2185c33d85428d07078c145825e8bbb1a143418c748bb3068c03585d90bb9325633685d68b3719b42cd45b9808e01ac2dc80b699231a142fd4c7398e21502315cc730a81168e33f85a28bb700e403145d380ae012408f8c91034616d62ea867f0bb916362d5867d0b41162e01880628b0f18ac035858d0b6900162e985db0b0e162c2cb8629000916be2d7806a800b001402746258cda1892649c5db0ca218a2648c11f02b516e62dc866d0b5d179e2c585e6800b001418c45b78cfa16da2e2c6630b89323664685d2991f19f42e945c38cfe170a310c67d0c41176633f85ac8b7716ec33185d8991b19f42cb4c8b8b16176a2d9c5db00d6162c2d94c89823e05622f1c1d700d6178c33e85aa990f00dc0314c8597ea14fa5fcc14b182117e62898bf88b27164c2fc4c8383fe311662285fa99030e9431d85430b23164433c4c7f8a2631d42cac5950d0531f6085844098f7097c27783ec98f303440744c778c7607842c885ef03fd31d6289855e986b30d42fd4c7383fe31c633885eb8d0217aa635c50f18d5163e339858f0c220aaa2cac5950cde150a637c1d5055531b61c283a498d7079410a4c69812e07fa633c4ef03fd31962898542825704ac00f4c6381d21da2630c10d0881317e088844098bb16543064c5b88820e1432b8c598c720e9262bc6590b22184c1564c55870e0fb2629c51f0abd314608882ac989f165430682ac989b18342f9c6850be5312e31b86810ca9312608682ac988f0e2c1f645ed8bda0ab42c78610988b1a142f44c4383be07fa620c4090aa930fe05a82268cd719ac2784c3d8b9618e633a86388c8f191c34285c68b7f16442df4c3b8c9a196c3004c398d0a191a61bc647186b1a143374c3381a21da2618c58f0bee089a617c6350c7f1a1431f4c2d8b9630ae33a85ec9853149405a83b8984f10241a98360984b14fc611c43f184319cc33a865688ef142c23b4c1f8aee151a60ec385074506c609381b10355306e14b826a982f152c2a9840b182d30662a58553081a305e08b8c1581ea0b1a609c2df06ad3046287825104ee084a607c087015130364f184ad13c1302e13a826e981315ec603c2790aa9301633185ba980709cc0f38212825704a40958506873f02341cf4c01810e02aa418c40d06d1116e418827512a5114e22d84530aa92ffe287814b08fd2ff609681aa97f710342aa4bf98a822fde2ae8bf58cde2fce342868297e3145c2a14bef8a32150a5f6c3910726007a5f5c4eb03f92fa60f1828104b92f9e096816a97cb10545f1c38b07d5) (q (ReplayFast.packedGroup 6 0x33e41094dcf88c612926e6c63f0ca530be1c28dcb185e30a26e5c09f18d9372626184c5093d0016002815a989b31341564dc784ea09aa6e2c35b1b870b741ab4dc18a6615c2042c085016d0b9e17385069b7f0c3c01e847c9b7b04446ddcd230a89355e1388d569b7336e404d809f0f8936e63be809d117536de1f686478c8e03aa6dac2710aa936ce297856e9b63145429f4daf871a14e42834dad8b02301a6bec4e909d635f26bbc533053635da6d5c2551b3906c60d88cc49b530d4c1b34d9788c6365a6d3c1eb014a08626d2c41907d5368e17a8307003d368614382ac9b3f14a46cec57f0a8d366e0a1821a991b32340274d99813a31b26cbc4b108ed365613b8212997f15fc65f4d938afe12fc2a34d9197e615726c7c6710bd6327a6c6cc7503fd362e0ef809b03fd325e64b81fe9b1319c42f58c989b0f14646524d85870e0e9261fc525187d360e2f7863b18d9360629280b5013a0ee461783a49aff0e1c04f8d7d874a35ee0ff8d798be218f26bbc57b0ae50b661b882d88b2714642c94c3198621a222c9c2270a86164c33d4d418a1e350239dc2790e7535d62a982ce826314c42b9412f825e04c42834d73882a35c63248655088135be20480b09adb146c2ae4d6b835a35a609381aa8bbb17743374d6797ce065a6b2cd2317dd08ae62783ec8447088c275822a9ac70fa41a64d61893605aa6afc57d0aa9357630782ac9ab70ddc24183189ab330ac3084d57852607b41344d4b8c6a34665f9855a9a2b106c688cc9b0eb311043a6c6590d151cee0ec82ce8e5f050c109472388161552058c39507f902b6058801301591aa668a86a90e5d1b0e17f84768d531aa4391875900aa014c361874d07ae1cec04e875b870a03b461e83a48d871aa402a80530d86027407646c38d52042c2e7865d0e461d64361875b0882106c6884d158d521c8c3ac86c30eb6015402983dd07a61d3439d841b021631f407585c90ca934461ec873a99f3140c23e4753883211020dbc353036d1c8e39187528e8b10841f947239a321b0c68886710c9234543a68cf90e46352c3a284651aab0d4c6a9c4d5098d352e02a805919e60fc439783831a9535461c783b09a9f0a141304d159a2219c42e48d150d513536267855a9a970c241d84d498a720f326a3c539047d351613b814b0435350e0ef8287044d350613b85549a7f079410b4d3d84ee085269dc30908f934e62ff8c2b193d34de0d38c0a9a6b104c1fe4d3388ca131a698c40906a60fea697c655087d34b62228c210a8534ae20c83ee9a53015402c8cf31a4f0e1c62ccc590c95346e27782629a33025c02a80531a2219c42e480ed0d5134463618c650eb5340e17f83688e2b195432b86370ce60e9427485428db3044422246c38db215ec38a85790e9a1b0c30085cd1a05342669381fe8d871b0c3a946ef88d2119c00f46c38db215e43a68d090cf2196437786c30e8a104c21f837b0e460bfc6134d098db215dc3ac86ef0d861d142188bf10e751b0e36c86ef0ac6159c2a4805500ae3464361875308ca141c26481dd034e3442377cd090ce21bba684c6d90af21d342bd87150b92340a380c351003d1bbe68487451a321b642bb87590a9a15245f786ef0a66346c2838d290e020a842ba84c104d134a602a805704c6349e27585429a37015402b81dd03da344268cc6d90af21d342bd871500aa01641c183f10c9e173c6814d098db215dc3ac85790e9a15ec38a8d09072a1cec28b8d190b96340a68cc6d90aee33dc3ac4d098db2152c68d83fa8db31c8c68c864f0c061b643a6840d0d861d4c684850b0aa9342602a805704ea09ec6844d2584ea1552691cca90559347e3398bee9a331b643a68cf91a321d1468f87229a43028c0764d1f8db21d34214835307fe0fec27e8d1d81f615ca68dc3530e45346636c874d00aa016467983f10e5e0e2c1e7873a99f3015402c84050816346236cc05500b21b6467c86010c9a346a67cc6a90db2015402c8cf90e2a34042e38c391a371c8c204840f1a331d14679872e9a1b09fc1564cf98db233e402a80591a1a15cc2098d150b8e30e41f7874508121c8a68ac05500a6042c07546d98ea6345438086a900aa015c28585550d8609ec60486d90e2a078468082631a2f32442e34d158ea6142c2aa82750d85344e0d384c89a23098c3804d0f88ca11e2686c05500ae09fc13082970e01342e0d382689a131c0436c8d0783c2098a682c1d9058d340602a805319fd33e629387590a661bbc02a805319f21c545f786710b923402681c05500a634063548cff821a03aa67cc5310e76149c3ac85330a2213cc02a8cf90e8a33f66568cf70c9533e6377873b19f21c041388555080e1aa439783850a8619c431b8cfb813a0e9267cc05500ae078c13185ff19ef19cc2a14cf583c60a2c1324cf3870e0fc2678c5310ae933be02486290c4a322c2d7800902b533b6204840099d700ec032429184b60a4216cc2d919d30c6465e804e99cf16dc2d04ce580ee013a671c46b098d114e0158666806300c403241b7872a101421383fa836b0b0c6438037036e06d408b8ccb0a1a114a304c4730c11125e012804e8923124424b850699c3143c2aa42c3857a0afc6438037036a0194665840f0a1a0b0a170c2e305c2141a646cc8d02b50b0e16182bd0aa9196e32d864b07d5337e1c383ea99bb) (ReplayFast.packedGroup 6 0xdec209843e9e8b027c6c24f398a6a3ce22c2c5850c320bba7a1c3231d5d3d061f68f3f882615ca79ec5371e713cee2098de69e730c8c2524f3782220aca79ac5311e35308e61185429e67053423f4f3185fe3c62797c1df0a320892796cf2104d13cae20d8c2e9e53144c28c8515128934be65684151a5d232e79488d5082a232a794c41b0832230a793c2c903020b2a792c381068d3c8e1358f2183e607d400f4eb39d663c6a78fc29705913c760a6847a9e3715ec14b85729e3312f423b4f178a26363278ac50b03e611a42834f1389d20fc2633cc6707d93c460c2847c9e1f106c3348de69e1b041c1624f0b8a6e059c23184b3094131a61c184ef18d13c260ee81fc9bb7376c2ae4f078842379a782ce79050e376a781c41b19093c061818d9698d331a41d84eff896e151a6cfc4b71b3d3bf60f682a104d53bee0f682a104d13be62c583469def106c63e46418bd6190277ac64b0c8630a2779c6430c953bc608580e89d2310647484eef850e326a67fc09b021233fa776c53708de141a775cbe50fa13ba62108419142538a62f58e289b5f07b46d74e55821a3952773c42114213b9628182689c5b077c04d8e2d01d93b8e234813d08f1129e2a18135094d3b8629a85069dbf04346d04edd880e0e3c0208edb807a0ec276ccc2319413a86750853e9daf027c1d24e2782ce389a76ac09f1cc53b4e40c80b510ad3b466bd83a89d9f106c2ad4ecd8a5a093411e461b8c3619ba765c1df0a4613c2764c515110131be13f8c6e9cd30e147348c429cdb14dc7364c9d993a2fba763cd7b1b953b1612785469d87077c0fe4cbf84e232fa760c27103da0a4c1354e278a6e389a75fc38307493af60518e629d7700e40324eb783be3ada75cc1d5037139b60b384a49cc735f47364cff850e398a157c5cf0c2a043413a8c0b04d2033c13f8cff055e016c0ea81bc9d6f04d40fe4eb5873a03741fe4eb389fe306a758c2a10a6615ca62dc41b18b53abe29a849e8cdb19b43464ead828e06e2715ce2b0ae53aae60580fb04d132760ef8c9c9d533484753cd171c5d3a960518d288eb7028c3ad4ea38a62141a750c6710c922f9274fcc9f03fe077c4774e4b84f2392a74ec4a70a853a6e26d82aa9d3317240774e978ab63a5626c843e9c67007c0548e329d27042c3d74c218882308429f4e9188362822747c1091d013a362ff8e8b8a2633da744c24b04753a1e13c8cbe9d0b02240544e838502359271dc5771c753a061438d649cff103c17e80a9076134be3248d2e9abf14246af4e7d872e007a658ccb10a8539ee04f8ca49cf3147c143855c9cef15ec2b74c71993e31c46504e758a5e12a26d8c4ad1b6139ce17f8d969ccb118c7324e7189a212b42fc4e6f81f208fa736c5431cd719c471bc5eb0c6e38da734cd790749399e09a82eb08f93996259849e9cc717b46214e5f86fe1172693cd271cbd0b0625782c09c8307647204e618a3613442ad44a7894e19c272fc3871b49397600f81f51cb70e642834e598832177272bcd59056539561598ca90a8139261c28e488ca730e43294e539856192a728c09d194932061c28c80988b341c6228c989c9f111427282b29c9b0a144bc4d1188360a140868d109c9707640e045d5814604342ea8c6c9c93028c6404deb896611e2640c51719012d0e6f58bee967f0c34535c15308f9156659d8b430ab22cfa533ca6714c215645354d6d89a235b2723cc2b188539160a3847e9c87051c23c4e41828e070271fcdf3075138f625c84a29c77149c2b945fd8bfa157271cc10704fe0b2a71bcc67074919d60438674852307341484e118052017a6d4c4091b5136be2868dae826f009409b4d81870a36023a2c38b0e8906860e681a086d70dac7084e35850e314a6a2c2511a89197e036865e983709c460d4dc18af63702719c2dd076138c671786fe8007122c0014e2f80aa015c6834e2d985a07fa715c4ff04d116462c88bf09c53025c1014dab897e36aa713c1ed0479389625b8c1e9c470a5c2b84dc185363702667c531199d388628184a48637079c139826a800b0b4c18d40038006001270fc281021a2c9a70ec4310161386e2bc85729c3312b44bb4e178066300270ac38f07f9384e237801e990b144c642855a9c230b541a64e0f805e0bba67cc27b19f138362388351098d0496092816a9c17069c0dc4e098076018a703c40f0761381627b84f30799380e1c383a28bab18dc32a84448b2b16542ad41598baa05622c7c58f0a8911560c684549c03142c6d64dff8566111432c86129bfb13f4282824488ab060423c444f889e11526fdc4771bf314041d8445588aa1552160c46308ed0aee16082ba9bef04640ac4df589a20a1c6b64df38c7a17c410145dd8bba32826f8c51918e6310a6f7cc75193d37b6232847c9bd719c42f58c428247048c09084f09bd3118c23c44a78bd6080a251c4a709f6128a6f3c5130ab537961a984c69bc7328c2a24d8f9b1e1512674c5ed193d000e007800319d1307e2938c1e9bc3165c3108316955f14b41268d9c955702fc55545bb8b76030c0628b148b772c940608b46816f05842dd80b6954b2abc05f8aa49bbf0eb42aa4ddd81862e2a68ccd190ca519a6334868a9bb70aac6ecc6150d19375e2f581fe9bab37346144b178186031458b4dd383fe30ac32b4dd18a4e12fc60f4cf982a2))) (q (ReplayFast.packedGroup 6 0x3c4759503b88d6134c2644eb985022fa4155819f1d7140e6045801ea06f15ec13c829b1a0940d6676903381fa0fea818c46b0646134c25c8eaea05f134c24f502d89a63702762c52d1d8940ae29884370ae540a612b81949f5703f47d550278a5e134c2504aad808a011c0258aac9fa301e403a8b8080d7070c0354de78a1a3f42612c4191bcd191628b84151849157e28e86450abd40961c2851d1936106c322426d834e03f41365023811202341fe4f978492335a4dec4fd1f2d057e24381cf02bd240e4de89510516240a001c37700054086036804e98bb2fa41408c5ca03f092c0b38194a03b15ec6ecc29d0ae536866ec8da09987330c26a4b13803202a2097c12f03552aa60f1825e95432c4c5548aa0a037015c02a8af68b53182c2d447e18fc204443d850198066303a677c2df064d002e67783190016003c2d947a98222042c3d449b3a03226cc08587b4a033044408487e4a02f011c0248228a02b101421483fca027021c05e5011813e375a807cc2d18f116462c88c1c844f149c2bb85f30c7e089c7fb83b8a01b334c41d4cd984a6052c80682130a9a336423c500d8a0611e2804c27304310c9623683250949401e07c83cca00b103c1b44bf9884a01aa3dcc2990589178e13b85e28ecf1eb480286710bd61d9c3ef825509762abc6ce878f09fe13ec5fc84791d6e1dea3b3c7df0f721eb43cf90070ece07647055007828e1d9a3dcc7df0f5a40243f190050ce217ac3dc85f9201e04d40a590068f731f7c3d690050ce217ac145878f201a1dec64c8135201e1ee413c8766a01f13443f08deb88ca37aa3dcc7ad0fbe401433885eb05161e3c806877b193204d40f087e3049609fc3378bf30c6e17846f384130ece076472086070372067c13180cf0f72119423e8d3b05d60d6c3e183ff1c061f52806c2770296178a805c35507f540263ef87e3095a1f8473987b8a00b40143b3500799321dea802c7df03b209e40a381b91ece1f8c65084ab08f2118c25687e09ecf3d9c12a84bb155e2f9c0ca5003848e31aa2f1c24719ad01fe03f836f0bc540061ac83809e9b104c7a682ac9fff122c2428bd69863147c6188c52996b011465a4b13818a030c5894ffd897a343a7fdc4bd08ca390a7fcc46509913f9e7f3860e9c2b101c70a4f3f9e7e11026c1cd83193d3fde13f8f3e9947328c5f84ff58a2e37ba177c61d05dd3fce2358d129fe314746188c9a9fdf37647d04fed85023f727f5c6790cb213942224fe98692131a7f3c5e11fb93f9629e83e29fc70d4c6764fe185fa0ec27efc0d119593f760f0825e9fb7077c7df4fd9819e1a0a7ebc0c1017e2b027eac33b07613f4e25c84a49fa3101c2aa4fcf83c60a041124f6f8a1a141c1d582189a1709d46854e4184f2390278fc57b1e3d384625c8f6e9c1709d4705407180e23842551c40515453e9e1398fa69caf395c64f4fbd8af210147de4d7b9b9607846bd4fcd821230f2397c27b0e5d3f2e23b8ee31b453f260518c9e9f8f09ec2aa4fc598f23f0e6168c9e9a47348c2a04fc183c23efe04d8d8c8e4715e43914c3d870e02741d28c3d18f13ef6214845c9e3f09c478f4d599ab23e8278ec1f103de118c7b78da31e3a37727ddc41918a512a62648bfd09513ee618484769f6f119c17d84769553031405f8aa89f6b08ec0b684791f67140c27d823e9f63058c09944998932141a7d7c53709493eb6234814108f13e8e01f80ae941b3ba45068a2495573e8c4df4aa3884e02c22ddc5bb156e2aac5514e5b8a6a396a7d5c10304d5201e1438285100d3ea614088848083010423b4fa783ce08527d2c2dd003d0b961728356996732cc12045ed8bda07f21f3c5e10cc60f9c12f4d438a3e350a7d1c9810502251a7d0c28505593e3e29b8ddd0a0d254e7c789529f3f090404885069f3b14e472d4f9b83d207ac00f4ddd83de37721e5c3cb0782141a6eec1f1003d2fde2898bf68b2b144c2ca4b5d959637745ae495392a60a2c4824a0d883628327cccda3073314e41cc81f10a0d3e5e282823c8bfb0a142fe82609f2b0a1414388ea9f272b1c59d80c517053e4629d85069293252414588f89f1f0a1c14288f29f1b02ec6a4408b811602342834c5b813e316a7c5c1f104793e260f081df11d93e1e6c48ca09f0b0a146b64f8390e60a2c4434f819e5214fa7bfc5811a813df67b882129ef70a1c1554f79870e0e144ce4ef39bb21572319c62f0c65156e1c58ef284571474210838b0456156a4f6c387071627b27bbc5350a0e384e2368e129eeb0bdc1d84f738a3a02d471a86458c8a0ee2745cc9b1d161a227b8c13b0292007a7b7c53702ce11b419084a48b43185c2d04ef38a4a3bca7a7cf4f0bd13bce05a8ef29edb0e2c779cef307d919060ff864107713dae28e838b084208ac2af4f6983be027c0ff47598eb2157a7b3c2551b3d3d966b88be49a33346422045b1883216c27b1cc511ab335640ff4f618bd616f26e8c2531ba13bce77983b89ebf04446864f5d923a02d44f54f5b882a110277ac38b082a3bd46564d7b813e35ea6bfc1df1afd3d660ef809f1da12fde5fb854299fb145c67e4f57812202f27aac3971d453d4e25e847a9ea33bcc5f2431f872e0c7c174447b829611ea7a7cc3907d9398620d8e609e9b09fc71d4c29871610546144f4b9b4611da7a4c16f09493b1e04f8ec69e8f) (q (ReplayFast.packedGroup 6 0x254c4a34a2788323462329c4410ca60faa511c4191ae20fb2507c4cd1b8a06fa505ca0d147927ce25c819c8b0f356c1bb858693b3069c13a81be8ddf3f2c77186ef1b463cca4bfc27b1f36086249ac30b1c0d1f6613b85e3007a400a2f2c62f0a2a288c2f28519125e3c2c510466b821236ea317c5190a2e18bc2f2866b124614545058f0b141118be2f2862e8cff0c8c0b38e3c8c5f144c3178a2c8cc3151406385bf0cf118be2898519126a14547858a308bcb144c2f28a270a2618bc46a85151462146449a8517141e13ac0b386610a8a19c42f581ff013e0f3c4fb46618a2614545188517141e14442558a2d0646373a317c5190a2624d40f2851514621444317863182ce32ca317c5190a26092449a462d84f6050c7cb45e58a2e14542698a23141615e41e789f310ba276420687d909263af446845b98036005c05445ab813a027c3bd456989321f0404d88b68933027404f877886fb10547b2416186fe20c2096c12d02c2022424c8aaf019e3ecc11d80fd01be03c46bb81ed04e20b145ae8d47047e0b2429b858102da33bc1f181d91f6a0ebc1a3837b0ad228b4748837c8ad315a451c8d2f143515a62108419109d058611d80f102c104b62b48499155e08ec24e8fb301e216e480182c90a92152c2d580df03da355c6a3812d07c638cc18283b08b7315442a9827101be16ae00d81f11f3a0d5c7f083e28ad3160407e80f10592154c138845d01be006c1bf8356893303c424c449d89fa141411f4499847605e416244958afe2abc7668179058d124e2878fc686fb275469d8a2086df069c266434d86a6133218ec14f014e0862121c54b043f018c1b341c58a0613ec11e4191828e37aa0afc36f0c59057605685ba816f09dc801407d83ce4022024d04b004a090a007c5690a0d003624a849d0a0d002e317834c8013124c24c40078ade13ec263400180162bb4000836f15de001c4bf8a9c800f001c006400180162bb4000807900fa3012000c00715d2000419a8a9c8003000405b819115b900060038ae9016e2b74199832b15e22b9c000802715e632d402b805902ba2b7a003c00b15da001c56a80f315b201f41b680f915ae015405b8add009203fc57281cf0c5a18c40808aef087a0df2003c00b15da0db405b8add0092002456c807d000e0ed4577810301fa2b9456b81cf00aa16bc31280c3153a0d1419e8af10cfe2b9a003c00b15da002456c807d06da02dc56e8049000e2b9407d8ad700aa057c00785af0c4a0c72007c0b715ba0714570800915b2030c007415f80122b640618a9d016e057c56e400780162bb40048ad906da01f40618a9d016e2b740e7800702bf121c726400980162bb41b680b715ba002407880f701ea2a7456b8aef15ca01e41da8660801f16ac54e400b80160d0c54e400b80160d04578400b816e2b742f2800b00ea2b640798ad501ee2bbc07a8ae50b72087c24383b502be003c649400b8bca02dc56e833115d2121c0058191839e0644572400183a20002313c46b098612822f2c97f0bca2bba0aec4c315d502de05b8ad902ba03c407b80f5153a2b5c5778ae500aa2b8c0ba816f15c22b6c03b81c7004a189c64545e586ea16e205bc5e5016d322e576833115d20dd465a45e581862b54571816f15b600940ba8ae101fe2b9403a85e503ad301656c815d153918a603c862786de32d22dcc33115d102de05b8a9c832303d407f8ad901862b520b0c1770589057600480b782f62b8a004c009001b0cd45744009801203cc56a400995ba06445788487067a2b9c16980f715de0dd418c86291916189c6028009043e03d4572400982ba003465c4007808e087c00385af0b7232540068160800f001c00480b6a103120418e4e4d83222bc2646c079009d16ae0c58ae282b7121c0ad400383a2000a000c485000216aa4bfc0f715b2030c0808ad4800300040048c8c8323064457149459a723f72481c21318d600f405548f18f76275c4e389871f9a2562419ce4d136d209e481897f0502251240dc94113720a044bd480990122404145894e90130a1c14288ee878f240c143828511e10efe1e383bf0a0d201e403880910360a2c4194807900e20641408826a0ff04940ce4aab92a62aaa83ecbef128141ee13a8eaaa0f326643d980a311451d7e83c8763013e1d7a83cc09b013a1fe26adc2d31ab516ae0e885aaa0ef027c04e878298b30e1c62c83ea91db0a1414388ec92cb24844b28281133525b64b6892d0502268a83acd41015941ce0868c78a0e3059c0cd4cfb829637aa61ac38719f52fa65f78c3517d136866d08e34997b008c65e9020a0df13fc281849ea0db2e0c0618b58a0d7030459d4d5983c23562605c1ed1815388627f8e209a0b09e4682502f8a5e11ac817506988d6141a201c3950805419e25f8ec4803b007400d81f69bf3103c1848df91a7541961cd9034a0c709d40d7906181f609ba82fc01f01ba3c8a82ec01b034e07d46628c0b01ba0d5a535c30f14d5416e0d3827520b301940df505788d2050469d5055828e34ea829c27b028606e2779c2851de63e82828c2851fce3e82827c09d0eed413625688dca09704640ae4c738a3231cc7615049834e355a3b3c7670fc90d761ae8ceaa08f05ac0c950458a32348a821c50b0a1214344ff47c78f8e027c3c050418a16143425689fca07f11ac264503d81ee) (ReplayFast.packedGroup 6 0x3a42e585c7185630e46334b51993e04248074b49855a183c30885eb0ce63422599cc771b091f1e3e3809d013622fa58ac287050a21c255ccfa9112928c604d87be93f7339c02f495385022aa248dc10d1f4124165998fd716a11efe0848d58844310cc11047b586820d8222dc7bf1d7a2732110c45b072a154c11080b101f2352419983950aa602c407c8d490656391222dc3950aa6088405880f91a9214e41e8827b0a9a1ed419985471a62116a476ce8d210d1ed6110855307a209ec3da481b8efa043444f47b5872a0fec127835308b736e44f189c71cc622ba110c5530a9a206c1e8827b04ea09e4110845b0f6a23b414082850f2a25940518e6307b228c2476c27904ea09ec1e882a50aa60f144768107120a0f5c12b80ad211524164768279136623b43da845b04f209d413d83d10442154c08881e1120a301420980b1019e3fb42ff8c2b0bee07fc05f8d42920b04243c748ed84f209d413d83d104421ed40f0845b072a154c156860f0c2617ac2f0865903fe3f740678aa307fa104c22088ed01461f94602878e91db27ec602891a8f6b116c13c827504f60f4411082a511da22143b682850f6a21f4086876d162a21da3dac76d10ee0f5c05687b491db116c13c827504f60f441108281120a359447681090f05241622d827904ea09ec1e88221054a2414460878311ca0f5c0569077022e387c46d490588b609e413a827b07a2088414082a5015a24141eb87810f6a22fa482c27b07a202b422d827904ea088414082a5022e241445c877b021216ac593490584f60f44056845b04f209d411082a50aa60f14482851f050204447d08ef316922ae43098b7f0cb2137c222490585020444593445b84f209d413d83d104420a9422d88a510e61dc444c828b120a228c1eb80ad022e227404e810b164d241613d827908b621cc452827507a20884476c51f0516154c63f8543082619c405885e11fb11ed612b809d1675116e13c827504f60f4411083950aa6116c13c827504f60f4411081e10f6a24143c388f907ae028c47f810b11da104c6e9844091db09e464588f68f6b09e413a827b07a2088464188ed07ae26fc4a987b491db154c13d83d1015a09e413a83c5022e0f644764d359f8638f2641c27b07a202b413c82750442154c1e28427022e23b42098279190626e465bc4650976390a641c1e10516314c34385eb15de07fa476c2a504ae26fc4a9908a8f6b09e41e8827b20f224140f085530162033c6418aa888b7116c3c38ebd11f1116e28c85431bde19c433787b50bc22fcc14586831a6a314a110c553078a08844aa88e70a3e221c3cb81df1f7e0f6422d4221854a088447688950ede223c4458871050e043458ac0ad022e027459348ed815a38d465b88ec93030444084879e91db045c1528b25167626cc08888ec84430a941eb8257044221c447488f31c6a398a110c221112a1dbc7478892844302b40ef8e35162a2cec11082872106260271ac09b013e1e62602c28103c6301471a432d88fa0cb423c4e479c8e172a845cb3b170602fc5ac41cd839e07345d6508981c23e8268ec28518fd206e2188e1d0a6234721e2c3c501f202c2404c809103534d60678d34a10f0a147ee5085912225843d08ebd12f1420e6c6889495c72b8c200507f8126037a1dbc38b08420eda832c28b18a5410e28c8513125928ce5068a32a083044481a4ecf8a3a3b3a1a7c34f20c909b613a826c8c5f10ec317431d84f60c727bac40f1ee9409e1259036a04311ac813501b88ca3c627e8d04120853e7e03b8fd09ddb008c81043258a6a0c92678c0532035336625d8cd88ceb07c47cf42d980ee0b62332c0130ce918ce0f78eec887b41fc0cd412b807a04aa1b5c10119e202f215cc373087a0dac3198664856b0ad415c8554a0db10341bf904b85fe0d8255cc0c11706062c55c50359f4232a46325033821a37fa804c2811fc13bbe2fb82249db3106c777874d18c1136626c8ed88b0b09fc61f446188c21612801c40918112b9e2bd8ae69b4304346d0416982d204ca7f0c1e3187d1bbe25e86ee9f9710346604fc78a663bf40f682a11cdd3ed617f8f9d897a39127b2c4bd15d13d860848fa09e97059c7444f3385d6365a785c50b17f53b362068d249d5b0a0455480e11ac93aae04e8c809cfb04245f88ca91f41393613c81d91d5938f605180e89c6741b456347b59336028c3da4007886a001c1ff83fb01f613f42ba40078a96001a0fbc4d319c5023e04781f69bc30d4c81a839d015600fc01b8da88bb3015c2ec4dc5816a08a26b8c10b016a2a726b1c1a9026508060f082009ab712ec5574d2f96e22d4c0618ac29a2f0344084828118f2345c5544d19822e16ea573cae70ae5325614b8ae71e35198e0f18662992710c4645c3951a6116a601582ed0b52017263dc34d0a023f8a023c047008a032a602cc310d0e1a342f58615193e02fc7d04bff9b1231922c3c04b0b0d2bce1428c9a95e3140c0f881ef1e952bbe04d809f0f4d2bb61c78353206900e6232834d1bda36a401c81b300c52bae25e8bfe95d30bfc23f4ae78af603dc1644ae58d0e17843248c7a95c740cc06f4ae1802a00640554adf8b0236d256ec3731ac52b6e646836d1bc12b660468e7c95af09d456ac1a71d55019601b8064953b026c0638f61188528f62878f9b0a0d23ee7ca88fa9463)))) (q (q (ReplayFast.packedGroup 6 0xe1c6db805b1a06237a0e5c8930f02234c068864918aa0f4445f41c384f609e41ea84130a9a01ac11088d311b2106447285310ae609fc3c088a3021a357413d827511261e0406885e10c92097c13084ef033e0fc41a48cc511bd04c62ff86391b09044e7e1907281a70a042fd895280df027c599406b87a204c403581cb01a6327c2f785cd00de088408990730385044e03581311cc61f140a38112838715347318c9f0bd6183c2f786590f820434624891b1cae09fc4fb85310ae6104c272844281a704c4035827901a6398c1e8899481a7088413c806f0262072c035854d07a2398c64f85e9192230e40f089910f4e034c06885390385034e64f85ef0c7607846c28c9711f101be09881cb03c201ac1ea822104f20e8c22d89a50f5a1c3c1e880d113260e1c06988ff193e34242f485ef187232442e6863b19e60fb412f80ed074e0dcc144806f08a5034e13c83d5039604c403580d3135e14540f084ad0c55116e09881cb03c201ac110845b0b26034423e4593826201ac0e58c9f0bde18ec1d183d504421f541e887c3070e0e9c1758f9c88b704c403581cb193e17a46488c3903c20f542a6825f12a6421c13f859308b61e3c3f283d10a7215cc3e1841318a9164e098806b03960784110847d8bca363222dc13100d6072c64f85ef0b9a0e8c076805b08b511861a48cc488b704c403581cb193e17a464881e104be09fc8438c3907aa15341e88461138a116c1c385311e8111862a982ff19a60d9c25583491e2618aa1d1c1310396078403583d5044209e42a689ad0fbe28840688c9f0bd230e4648825f12a6421c13f8937147214e42b9841307da0e1c1e889f883970e8c13a83d5039625cc232905512ad0e8e098827507aa072c0358e6312bd072e13a813100d609e40e583a31686239a1d1c27500d604c413c81cb0f2e0ecc10e83a312a2145474e85430ce219e42e485bf0cb2110608580cd018e03a4077844500f200944fd8084874709e413a81cb0322253a0e5c22104ea0f54098806b0a9a0e8c3ce8981169209fc2208d8d03fe144428985ef03961e92220c4eb03be150c3c286790a7219642208753082615cc3d243a3826201ac08683a305670acc658860f09d6375a1d1c4e3021a3fac2a241a388263182098c1a304f609e41ea822104ea15341d1888f110e22344c084610c22195c1568c7d0ea609fc20981311129118613a827b07460884446806b0c7236141e8888a8747068c1ea822104f609e4035854d0746227446681091a2e034463c887d0b96171c2e685390ce630e430982ad05663e8413f88db0ae6104c1f684e909c615021d1c1a3044209ec13c806b02160f9c44d904111aa088413d8279113614c41d181a308471384271903287cf042c63c85cb0b9e19cc32e83e70a89068e13d83d50ef609d43b782790ee2068c3b6841d850204446b241a3834614e413d82750ede0f543bd82790ee201ac81a8783074610741e88774883b1c541f3c4e10889068e13d83d50ef609e4088877081330b4c56d406b87a2088413d806b083a15a2035c27b07aa01ac1e883e7013214e40d182791132044482088c1074612b445e819111751076035827b07aa0f441f380990a72068c13c809d0ee20444230878307461074256877e883b09ec0c88db887cf16ac45c409984f601ac04c887f00d6026413d876d07a221dc110887b04f20f54439887d021a068c06883871446221429883a3032212b4440406b87a201aa0e1cfdd04c609fc1f381c307dd0f9e1a482d7833e33120e1c413083215cc4cd406b84f201ac577411d9b121512035c09b00d5044e7b287b681a712c4089406b80d614c41ea83d10346027c2a687c3022201ec1d185eb0956326409a8d0f0f8901ee32a860f02220b5c628406b834607841ea822100d6034c35187e5050a144c81a8d1d18ca108c5ff86710cf617841f3861504ba047432881c300f61762069c22107aa068c035809908c21e5406985450a8612ac28a87ef0fd6044e2a88fad1b2e118c7cc40d3834608841ea806b08c219e433d86590c2a393c1ea8279136501ae0f0869f0d421f543ee8285206a3474632841d11da044c338867b0106034c2f086150b8a0974035865088c3106468e43a38a8a19e432c854d1b760b5e7fb84408397196479f41b19fce0ab20d1c3d104f209d413d80a104420f5404c854d10e214e40d1888f0ede2234445810d070e06c417583a30c7a18dc30a865518c21d4c20988951a1a15ca0d8c27b04ea068c448827b04ea068c04c887104f609d42a8888908ca0e6423e8b3f02821c040d841a384ea38d204cc27904ea09ec04c80a107aa15340d1879f02223594740827f20561e920d1c27904ea09ec04c80a1043a0f542a6809b111e04346b28e8104fe40ac55c40a18f2e026c44340998a32088413d827903c6164c0d185430ce219bc31b85f30396405c04c80a30142226c366889f112e0e1c7018e730cc60b5c23088a0839709ec13c87ab0ee21ebc7018c9d08ca399a0d1c2790b2609ec1e885190a8619c40f188990bd607f409a89831eca265208fc1cb023e068a2c9c28103c6359405f85929c3f03448284dd38692132a6a4c109055932a61568ca9194134d683b87c901362302684c0d119cf028c69a4c8381a23d3c64f487190e21e1405188e898ef04e40a2801e98cf026c04e888a980b) (q (ReplayFast.packedGroup 6 0x145c73d8c5387b627f2624c533189131364668e7b12dd312621482a31c3530f62108c7e97ff0a141704bf581f209122eac46b1f1d108e0b38537047a3e2c2558e111bba0144838819918ee076a170cc650cf618545fb84dd05550ace2ea8423095a28d433f82e1056519fe149824b1c4d0ace46b89ad0fbe026c08484e305650b8612482e08847175421184ad0fce19fc12587af022213842718dfe8cff389c13f82a10fd63a2c3e7867f099e2fda211c5d5095a108c149824b1aae389c0d38866884712b45fa842313692fd625584e109c6135c4af8bf508d62e92170cc03029218b4139850f03da12ac29b8167048219947be8e1305c23eba5e4c1e5016e266c0438240974b059c79e4b9d89c2135c78745d5974a17545ce8bcb095614dc235816709423ebc267832310d6214420d8594973b1754431499b9ee2178a2eac5d50a1a2e94255899b0c5a12b45e48b9d0fcd2f262568bff148223745e48e1897ff14342558b9d8a6e11ac0b38e1117392f262898fc0933717545e48ba5095612b44cd87e70f421fac3d7846b050a059c7458faf06461f3a4cdc53d17fe266a5e4c5d50a1a2e9425587df12e628e42568a3502ce384429b846b1f5e0c8c5088e7d135a2e760ec824b203e19d463b45d58baa2e745e58bc9108e1da475e88009793178c05b850f0a6e11ac708808b1ee12e762ea84ad0c5a2e7412581d9095611ac0b39071066a3eba2eac4ab1792218c5e5853708d6059c7d78323187a13844238769100220bc2ea8850987b07941248cb297932e9429e84ab179218b484284ad173a11ac0b38c3d1f5e1fac3d78323050a3a2c3e74b9d973a27f261ecba517922ffe255853708d6059c2508faf099e0c8c27084e317eb40cc4dc8f0f133d2f2625587df13f212b451a862d02ce11ac46b8faf01460c8c6408a10974b2fd45e48ba50a7a12ac4af899b933630325facdc109a6409c5e54ba589562e945768bcb895a219a576d02117fa40ea4cdc40f07a22bb425689b50fce28a44cd8a16979312ac5e44ba5974a12ac256895f13f92e963168ba4979312b44af8a34974b12ac256895f173b237475e87e696f32b647704397872e3dda5afc0890155090e1a8824296af138c26b8f0495cb0a2c7dd841901a22b92554c28b17e632445548c5296a302d47f84aa988262aa40678e149693102c6d64b05881a124a57ec0f906352a760848a9c95b703f46bb46478c8e0fc2465c0d11de90abe0d382ae829f138c658413f84f60ec446583930722053c09f801e958f14bc269857488fb15ec15b847c8c8314943204a25850204446268fe094472b8410c49fb8852169a4fbc297063609440788f1e937f37cc6e549af88e23d524d0c6091a25266e0868f5b0cae145c67b4999885234c24c9c0a31b05262e084809b19d12606297901c895311ac25449758956257e0b3902092af40bc60981f692a3069c772836e91f30c3c6df83b084cf23e41338fe291f30d4c1a684cb08d615b21ffc40906a603ec1ff48ed8736402c00f48e78296343a46dc4d31fe5236609d8f7108e21e9246ac4091b69169e06d8eb28343134c6d9411b98ae1112014c029023601742d381a085db0b4c17648d3881a3dfa466c09f1bdd232e4508218918b2fcc83248bd8682117245cc50d0e45190605a81df0c8122c62038d50914704d47fe48a18a0a0ec244ec14b1ff922660ef8ec6912b0bfc80d47838f062d5a447c3032035222e1388c94911306ac2644887853a2b9a097c12f099921f60f181e110f9221608080ff1c752206184840f1bf521c62858f151cb91f965c68b5f01862b323e6c7d50f9a10843f2469f91961a7c46647f19456106451b43f980a6016457e42e58a0e0fe417247ef8fe21f6c21087d08f8703447b547ad934226fc21089aa8c0b145c82145c397da0ec2148c29104b618142e180d48f4f0e2c4c847a58a0e0e6e1ce839b003d1e7e5d28b9d09162de23cbc4bb1d891e5604d8d8e8f1f08dc283478397960ed45e4477f88e60694264477b97ce132238ad06b158d1c3e13a81a703791c0613d8d9a812b03741ce809482b704640ad46a3868a2d0234fc8db08422312336cee71471198e6138f471a6118ae2868ccc8bf72fbc5fa8e788bb300cc81c40b181b210cc0584035806a0c422c9cbe11ffe2ef223ec0f70ae5116e03a806d1609114e3368d6c888713fc28184a088830d947048360874f06942398fb0874714cc2148e1a8443069409941c386a6338a037c1a508e604ca035c06b07b201bc3f48fb50f7902866f687e880df0f54035822107b201bc0e18275014225d404d8b511449028611083d900d60284089cffb1455028605080d107b201ac13a895b07b201ac13a8fb512f102860e180a1014601bc086806b04420f6413a8e3d0b9630ac31c8d851f9225c2050c06f00d608841ec81c304ea0f444fa89630136044a037c06b07aa09e403783d9136101be110827900d601bc1ec89aa80df09e403580a1136e09e4035806f014226644c5846520a9028603783d304f232dc4ca406f84f209d413d81c300de0ecc0508d850c7a18dc2e086551afe3d1431e85cf0be2027c64f820308821e5a144cd791b09097e0858c3c83870f640e141cb81a2034a0e1c3d5044209ec035827504f2154c0e188930f02234c06888a311b204340e5865508860dec45883d1117e) (ReplayFast.packedGroup 6 0x64c2ec805108f61414601858b059e332c5ac854b134634f41a18335068a0da4174819502d641bc1aa84cf0b6210e427184e10f0627422d8c8650c0a14fc3378bf310d632142d8884f1e0e2162653c2511b2a09dc27f888704a2365427f819304ee086c0ec850f0a0607a42ec8ca718063d3e0d58f54994f0c847b2419384a236542f181e9194e06740c984b902d53d2e0f58f4a994f09446018d9503d207640d584ff1b26140c7a7847d1eaa09446ca84ff1b263d3c07b80f309723dfc1f184ff0a0a329a7a7c2511b2a13fc13b88871e9e3e2c1f18f7f84a2178c7bf8d9503d207ac281850504ee263c4d18321068e0ba47ccc35107013e2e1288f4f0bc63dfc6018d9503d207640d5847b0a0609dc10d809707a20c8c74683470702378426683491a4f216c431886b1a4e211a7a7c1d904a209dc10d84b91f163d3c05383e29e9f09446ca84ff04ee221c1288d9503b212e460181e903d63d3a7c5cc031b2a07a40d5850309fe141413b8f8b059203fc0818f8f86660f327c5c57b1ea92d6613b821b07a2332a38ac71516b13dfe6ca819903d205aa7bcce5d04313dde0718028920b241458cc0c501862c6272dc46b072f396c1cb801e95633f5c5584f759ad21332465cec1052603e411d486590be205c412886510aa232c3b54f239f363c8a7b5c40f06cd3d3e0d58f4e9ecb063c0bb8e2097b33d94242848717b13d965da8483177d3d5626a84c895fb03fc57e4f4f89aa3d2e30484c89e8f00fc68e4f459b2a07a482347d9816e1f645af8ec09e83006c00b80aa9c7b332c10d4c158a1e025c1028e3c859f30541674f3f943228ac2108a429e7b24d47be4f23884608526e6cd9918963bda600c213042a00f46004cf99b9a30a20a8ccf902a23a36746821a9dff14a41298efe8c37186c2a04f1d85fa22c278bd0872112327a78accef06c13c4e1458d6c9e1f39e426d8f7a9e0b37e4184905702a6170a765c38b1d953be6030830100850386140895301c24112183c15104f633e410982f5060e3e6a3d3cf790f4d3bd66dc8b249de70bec7cd4ee789fa386a772c80d1b0a2042770c1c700fd3ace5f381929a7712f40a58ae888d334ec2348df89d271f3c3d790090f41362675981091d2626b249ac505126911ee25e847a974b12e45d243b78a3a0eda640c4ff1b11254613a8950869f10241a74c7f8af231fa233c46719010fe602a83f89d930e447ba4495849a12526f0c4091bc1240e0f289029d8b14647ed4ebf8a9a41d275dc4b91e39360e2598d829d671ebc08887de9d1f026c3c84e8d807e332a69ed013017a07ac69e4e8b8a2614644a04e81889e0da273ec2e909fa129272ec505040a39726c4c5051b124052624c52f189139ee282839307223dc410b4a3d85e20c0451e4c499c263122236c46d1ea9399e33587689cbb3dd449a498f88463dc410d493583d2108c49a8f9a8f4f1e9c4c74e5784a209dc282839307223df2722c14703b2067271ecebf0a0d368e4cf8c6d132911ee28181e903d6368c23d4e35895a1f9a713c1e304c5359e0188d6688070c8c29a90070805386628b8519124d382611e891c9bff0a9408b81049bf702a400f82f30b8537ce748866c8cfb10dc33e4dd78a32145449e4dc199323b0c477482784ea006c00980d71e450f1e1e388269b7f0cac1e64d9b8a323b22494c515125136466778ef8812b07d404a49a3860a0bcc7cd4955920e268c7f08954944707a451149298a2e146449441bd837a06e26c6c0a31da1362621480fb1c35360e2318fb89aff28b420a8a1a9af3144c2ae4d5d853a33526abc39b01b233b26a8c3571989347604580aa9a1306741188196907b12ac41e4d038956334a41ec30319a508f6681823d0956334c2328e43095a0bfc41e4d03847a12ac67bccd30a6e059c1958dce99d30e6c1fd4c97829a04f400f446988ce11a421143998a1611941cc4c9583fa22a2197c32f02e2373a3f0c1090fc106f675d81bc99030be423b4c7f8a660a8c217857298af10142aa466d8cda288262ac0f30475314e19b83b088030e3c2038ae301121002624cbed0a0d30f61ed83b107a2101c21c4bc98a1a0e3c2834975860a010a466c50d17da3e3a2cac2eb1839157e1fd854f0a0d108e05384228567022406f423d847a0f541594423814a007a11ec4ad047a0acc2118a411892219c514862d18aa2372211c4ad047a1f9c15984ad142e319433886371b32314a11ec9750a6e0acc211823d1436059c125867f1c22144c4b48bc9118e23341ed89ea847b108c159867f0496059c29b84ab1c222f2462b855f0b2a08f4467889101a2320211ec67f047a09fc63f8c3d12dd31fe28b8fc0847b092c0b385170a6e08f40ee8fbe8b2b145c4708fc112f5157e29b87eb0fae10842af8595099e110a62bc24b0a6e059c7088bc90cfe145c1ed8db918ae31fc64a827f192e22ec6cc863509ae364264bc67f1cc63fd44b04c95880a092c0b38f4b137a03e421583fc98ff1f143be88cd0f41315e4708a01119a25ea211cc570566108c1ed88c718fe27aa640c4d70455157e210838b047a090413f80b30abd31fe1d08c6183f236e47314c5782ce14dc159842318ae0f6c45d89951b721f14500810917e23c5c170867903ba09fc2df82450166031a62bc3a11b723202211c1670a6e0794124824101fe108a62ac4ad142e))) (q (q (ReplayFast.packedGroup 6 0xb3a5c9c83b00c605825bfc21504f62bac4fb8b7f1707162c1674b7f842a27dc5c1827b04e602c41ea8b7f1466024640380910e2b0a9438a40918aa6153407c80bd0202006c04883fd01e6397c1ab4b8388d612e413d82730162143c104821107b62dfc02889658156076c4b2808d001206525bfc4b9141b076c0ce49f795d625b6058821504e609ec5c1494b842a09ec139894a92cb076c2648bfd0329252e4a58216861f0c3c779494b8a0607a47a748a19142085a4a4ce7b076123ee21388ec911727f42688a008cdb19b44b646898a3e157477786888cdb23ec1458f95129513364b0899517d2247223dc50f18ad11464b28949050a0a1c474441f82d606621b2c1ab09990c1e2c1888a843721944c74215883e085410d81e718063e9c13b814916be09ac1378fa701ea079c3978c870162076c183837f081a05841b2833b067a130c3f284e309ae2f1a183c9f71805086e10a821b0e02107c0a18e3d00a202c41ea9013054a0c6c1838e32863711642288492860f086c05883071011086e10d80b1083e085440382a50296143c41d840d0aaa0f0c22c8a0c85c711ec521421b883e084c2818e8d1ea638f410d8037042a0b3e0b0883a842b08541678b930292052c0a1841f174a079c7d3827716be3eac13580b1097e10f413f8fa705c60ffc41d42e387b2025c33684fb0a22362408b8d5306922dfc1718b4f06363b4a336c66d0a8d085616784bf07b22e4c0a480b1022e107c294850f08d6347410a81eb1f3602f419085bb02e23882506ce331802082c7c942cf972605240a58143083e2e940f38fa7012e02ac06b8fab04d609fc16783e3141a21a423d84d717ed0b3e5d281e71726052420f813b0a1e0b3a4d8c10b021226c25d2cb93028602c40a58b83900e2e0a21ec1db08792836434883b1ade28325c9c0b1083e300c10985031d1a3d4c4048b83854a045c5c1441f87b6107a5c1cd8917052dfe6c48df3143628b41be8a38883f107c10a83ad01620f7c2c18ce0883f268c20f8143041614140a58e071075107e287821b075a0f7c1ed80b1083d27de0a581e713e71cbc41d4889881a357a443c2f71e79090e17b82430c55219600d840706aa2b8a13bc0f901fe09aa128cb7f09ce2e4a0c9c3ad083d02c6058825104ee064c4fb88650276221c27d8143111227ca432c0b104a209dc60884ff110d064e05888651ba2064c1f148898ad622220c9c193028609dc058857b0296222e315883a88030d54200486584a209dc05885310326222c57380fb02760f440a181ab0296219463d825f9046211c42d886304be1da2505c5030cca3e6a469c321097241ba23dc4ad148102c6128847b0e0202c46a288d293e7160408a8f2688f702c423d814313e5234e469883a93e7234c505447b8162143c60884ff0a060f6c68e805113e6076423d49f384ee3e5c12889f31e8911ee12880b11806143c608850303d20f6c27f8d1d00a206ac7a38f5504a202c4608847b097206645d2849b207d2e961a387d986fe20ea058c27704a202c410a8fa70326050c0a48f9b027606ac3ec84d51e951f66281832109722d6433281710fb23dd25acc50309fe3f4a3ecc2dd1e4914e662a82c4848311ac5d240b1816214e43ec824107c6266e25f8aae8a7302940588193075e0eb429c88648ccb0d4426645398292050c13b850f0aaa090c4cd42418326052c058853904a2082c13b83d1180209040b38143027613540d5809710ca3784332431b9be61d62171ca3913f228846f98c58859f396c1f140b181620b8c18d83e304a209dc2bf82ce946711ac7ba431b81620c6c1ef853b014a09dc0c9813b04a2263c72b820b0a1e11c4283431b814a09dc0c9813b04a2263c1908e5705e6052470982e90296050c1a8883a816302c40c9814907a202ac044831a941b3e043388637146628345004a339ce2219a506cd851459282e0a5883a90cb064c0a58143107519b61e1883a816309dc1718251032604ec1e881490286052c1058c0101610f0e2a5858b06860cf41b44125984e20ea058cad9059e152c0558097190e02c46b483c30cda049429a8323079a03dc08182c48cdb066c1a1833d06d220ea1e1c4b909aa1992173c4ad13fa329451442e387860b9c17182510cda367c193466d83260f0c171825104ee04ec0a48f2307c50f0e17383c303260b8c7b8808905ce0c6c19184d504ee04ec12881491e46052c04b81430cda35bc41d466d9ad619966e98d2685cf064c1718f7101120b9c18dc295063516c63368e911afd0b9e1288193030a09dc09d814905c63c8c17383e31b3a13ec6cf878285cf064c1718f71011209440a18277029619940b6818503060f6417385b109f61e0c18d82b710d22f2c3f247839ad63d522d8c193030a05b4128814304ee052c1718f710cca0234173813b02923c8c10583cd1f56135404b8d6b09960d242198d2685cf14d466184a285c7064c0a4801b01560f441ef8e570a1e082c173832105c63e42173c01b01560bcc0b6818503060d1c2d8853b05ce11c417445b18036384c7cc8e7c8327094413b8d9509fe221c65385b10f06064a2f1ca0d141628cc20a8a1e832709440ca850f04ee086c6ca84ff0a0607a42f181930bb201442828ccb02d6268c19081b91b920ba23c1c345032516c61288d9509fe364c653850f04ee086c28181e90bc6) (ReplayFast.packedGroup 6 0x178475c8940812b0024021827b028600340588095095a134440485f8812b0f1c04a8f290a8219c433d85e10c2a26d449e8eb912ed010e01a825310d2003400480b1008621aa04ac2e11369010e5e58f290a8219bc5f988071ada219a006c491008602c401a827304a60032021c0b1006a09cc00482530a1e037c097809510d2010c435409580fa052409d803504e6079c13b82530a1e101404a88d911f614ea021cf290a86010c106c215108d04be434858310d604bc1068f290a8619bc5f9820f042b02743b4420f93e2222c61289f881bf037c0048ae102d6085441d8035041e09cc058850f081a15540ed83c3032d0856435850f04e600d412980b10b06025c0048869041b3ca42a1812f0085037e0f38273001200d412980b10a1e06240be807d01be369c05386091ac62fb428383d10a75037e03e82730a1e037c41d8c87067605820c9c03f006e058206fc0df10d504be620883a81bf20ec2c18c4110d2025c2558f290a82010e338866f0c6e2fcc433882f1bea3b92006c3db060d002600480b1001a050c13d849104320a9428281eb00860f444d183db017a22c461e811720fe0412021c00d0972050c004827b043213fc0f5850501621244152846b006a094c2878193099e08341f180bd0636113c021817502f6126c1a382eb147a088c06f812f04a2139c58b8ace8087003401a8253041a050c004827b043207ac0c984cf097207a4058849108d62d641908335003e065c02181d51012037e06f89e2841b064c00684b90286002413d821909fe1414058846b006a094c19183d5094a160c0ba817b0926259482984c3041a10442198402841b28f41af83468327003425c8143001209ec10c84ff03d607a40ee850501621244235803504a640fc7a184a119c6234c0cf83e302ae05ec00f804306ae10ac20283fd019e20244f186050a8619c433785e10c6e17cc132822511d623a46cc8784808709ec10c84ff0a0a28f4030804281bf181410a400d8012003441d803504a602c428782fd081e0f441ed88b10762160c08b84390726333405e8273054a037c082416588d613245fe84a0801b059426780b1001a00d4129880710d22fdc4354165801a11ac25c80b109922ff4251833503b635a40cb400d801a20ea092d06104d1003601a850f08d6079c004807d029204ec1cb8afd0302061c139825309720f8c482840d0aaa116410884e109c62a845c04009806a00240b28253041e0814106800d0062062c0c9400d8162143c17e840f001a0d841b48351024a162a0b2c0350012062c10781650062064e4b2883a82cb00241a18009067a143c01a846b0012014468e853502f6062c25c825302ca414c19a83e309461034261836082cb018c0b083e2824b252c21140098a1e02c401a8253041a0494004400d86fe160c6664009806a00341298009041a143c22783e2801b02c40068035040a11ac28785350a0e0e541e083bd07aa0acc6ff4009806a0024058820d04a6143c092c3db03250026058800d054a00d423582530a1e3d04092803f1e8e0c440558b5f0a6a021c00483e306360594582422388a219b42c88aaa8013003401a850f08d63d1c29a851109fa2b841298205041e12e40588009032e07540d584c9099e201c43482158a8619bc33d85f30c2a2fdc1558954824b00d47a0825301620034152820d040a083c04b84b90a1e0d1c19183e32026049410a8223080a315c2259023015600dc0df819f13c618142a186710bc218dc26683a518da13bc336825d12b1088e1cf8c13059d085618d8c27160a0acc0b2c44b0209049601a825309720d1c19183e3041a143c41d8c870429003601a8205041e00340b2812505e6108a0b2c46b0e290496006803f05d6124401a820d040a083c04b846b097202c4129850f15c23d1c5af8b790a2209ac0ed827f032e055c09288690a8619c433786370be60ea47048f5d0445049643485450ce218dc7338da2801b00d410684b90a1e0594006844f068d00360b284910fb20c8425c816507aa12441ed8125006a081410780b10a1e0e7c006838183b6065a0b2c491006a0834102820f0972094c058850f0b0625b40ed819702ca27dc4d98ccd070126ce102837b012e11ac28783e30a6a3abc28384cf070628344348a3313663a2c6968a38946731943388637074a20341438994941b21a45fb89b31472046c4dc49f788d6143c19083231ac20034211839f1bca20ea4b6c46b0a1e0d1c190832307c60eac211800d1ac504fe205813e92cb09ec0e0494b88d6059411049058a1e09cc227400988d62ff400484c88e2b05946b1449183ce2b5a21ec14310d10b3e2488ce2842f3a4c3c84215881a3a02108c90515622a9a097cad116322e5a048cee3083d00d601a80b1042a15342a982cf12da0cf413d827301220844403843c81231c5401a82cf13ee252a01ac96d01620854167833d04f609cc2878035042204ec0a482071466396c048403599f611ac10a896d07b612e416780b104e609ec2878965042e141427f812f147a0b7401a8a0c92cb11ac25c827b04e602c42878209007e25924b6c89d12d927de570833b067a107a38ac2cf042a09ec17e830310750b3e4fb821515d609ec5c180b1042a09cc13d8b7f059e154c108880713ee153421ec715020210f407988bc859f2dfc4a5821513ee2bac13d8b93006e)) (q (ReplayFast.packedGroup 6 0x50c09b82130a0a18b4004800709a604fc0558956826f046c3168009000e134c3bf846b0a5e09ec0a1850f026e383409f902102ea0704030903912fd04fe25c8006826f046c3168009000e050c25c902112ae04dc0ba8964826f134c3bf846b0a5e143c09b8205006e1e9209bc4d304f6086428280ab886a2b1c6d980fb0a960ff2003c11b04f6050c055821303d2140c27f8701000e18b42878137027e107c01985d91416332c1a882f7035e3daa09fc11b000e09ec0a180ab042607ac27f85050a1e18b40048fcb0a7a04fc71e8e8d00c206fc1f18341066610dc1b183cd098603fc1b5413f800e046c13d81430156084c0f581e9081e263c44383510f6904de055813f068a0652055c50f0162046c3168009029209ec00380ab041e14c40a1820d0442062c21b8251040a04dc0098061060206fc4ec8265042e375c2a1426581fe0f2c260836a842f067c10b8501059e0cc41e642178ce218dc60a84cc826f143c058811b0c5a00240a4827b000e3f2c055820f0a62050c10682210316045c649843704a23d0404b81d5144607e400f8ad91a3a2d7c043845f079a0c4c1958331020a09fc1678217022e151433b861f05ce099428a848f023e177c2e88d89158204dc5b742658cf61854338863704ca1f8415842e796aa2b140618b7a859f06bc262836284a33be41284221823609ec0a18a230c5a002429880070382414c0308be7032e094456c8e17086e0cd41e6420d841a3de2107c50f023618b4004827b000e3f2c29e83e3023618b4004827b000e050c6d38e5d063a182416781750442083a167c11b000e18b472e831d0012050c82981a5041d02ae287811b0c5a002413d80071f96050c0c681c120a601840d2820f1fca14c412880ab15b2021c21b8f8e84a309ec10c897f0a060d44178831e841f09ec3158da71cba182400f820f1edd085e6eb82e6832b046c3168143032a2f9c829413f823618b40a18eb320a5001e058811b0c5a050c0048149000e1c0409f827b042607a427f850518060f4471e803304a2107a09fc0b1023618b40a1827b000e1c0403281bf033e084c0ee8c03029224a42a186710bc204fa10ac1171b122e3209fc959130e0974140890e800f046c0a1813f000e064e82d803713b1001e0c9811b04f6050c09f8205029202c431680090a1e085403281bf11e20e5475184c50982001a10ac21503263f9210ac0b10292064c08d862d0a1e09ec004857918ae23c20c9c0b10a1e046c13d862d00121c8c08b813f0286029c82c81a5084610041598da70c1208145f68507041a404c0c983ad0925064e2b18565020904fe09f811b028609ec10c84ff0a0a01f40a4862d001202c410a83d504a2064c0c5853d022e23c410b8c0d042109464788431044b3e3c10bc0ff078a152c8154215827e14f41f180b1023618b413d81430292086409f807d00123204478413f8162046c3168215027e045c0a1827b043207ac0a483d1125202f411281d5031606341088e35042e042465842258236050c13d8219042a18b405881c1006204fc1e881eb017a045c0a4822515422c8c55a80c11689089649485430cf219642728d89088a277210ac11b028609ec4d182188327046c316827b028607046b3905282933fec08dc89d023504ee07d810307f9046e10a81e50236087c0a4811b03263e9c601813b0449064e05881930236052441d840f04a20bf44a44251829208540f2811b0a1e029c05285330c12141c659816317d9052610a81e50236052410fc5370c6105260588215047a079408d882f029209cc7d38903011209ac13f8e66829302c40a48193842a08f441785450cde2fcc128414982360854167823d1076208c2a28671060e097c206821f0292064c69f4307907614f4170c26919260f8a167c2731f8d087e41d86370c92211c42d87691c0603441758cf30692087a128c82310d63e144334215842a00240b2825084ef12e4250425181620944004883b04d220bc4118dd70a8619c42f0881512a630cc42d425181620942121c4ad1279085e25689b48237046c41d420d871a143c10280a5014e085a08dc2490236083210bc6091d45046e004850f04e63f2c08d420d841a09240588242841b02c4124820d00120f3c0b28929105e150c33785f3042e208c0848e831029059629784d309720592132c9a9132e30d43d8420d849202c410a800904ca20ec134820d11de25843d0896f0a323942106c82f041a1da440a8d1710b509a6214899907fe3b9a132c0b10492094610a8243905e208c431841d10290856287800904e6046c7e5883a8237085408d8c030292079c139827f04d63e9c13481a916be089641d822384e6029c1218422842b079c139811b04fe09ac13481a901f202c408b80091b12085403e8187031204bc5e58210842b033c0f3850f012e022410a80a7084631244d789290a8619c42e48c62842b025c5af803f006e20ec6d48815108e361c42d420f8ac2383208dc0b1041e36244318dbd09c2046a107c0b1105d04be0c4816f2041037e49f8979144a2862021c9b1008604443f140958c122f22021c9b10f65003617e9004801322740068009016200d412980430286025451f8a43155609ec6b686870d1a178430a89b712f23ae449f4095808609ec0a1803504a6003400480b11e52025417189b912f6150433d86150ce2) (ReplayFast.packedGroup 6 0xc7e13a81a7063a2b5412f81f518ed0c7613a81a71c16276412f80611e42418c7964301826a087a133c9d9043e018479041a588d60c041a9834f069a0694133801e85f710346d684f905f50c6e14b822086231604138840d0aaa13cc27c8c1b01fa3c6a187cc2104fe3c32180c061060236a2183c4cf1fe507a661281e91b4908961a9836f12a2140411242fb852a342a139c41b0f95053e1a48da48297001c7fe88af029e08f43dd814b13ba00244c3810d04e6274428b8bf11fd63952139cffd115e1eec75e83d1138d053e1398ffd0012261c3dd814b13ba243c28c810d029d09ce7fe8009130e1eec0a589dd121e3af44e3810d208a0a044ac80171075052e0038ffd115e0bec7fe827313ca08f43dd814b117220ec13a879512b1052e0a589c685f73ff4173c7bb115e3b14487427380123ff44c387bb19fe243c11e8ca105e20b9c4ac41f383e609ca178c6710cf617ac2f086151e2d0b9e0f6883b13b2342c8318e0a843f342c6378e0a83d712e44af419387ca304a046cca31aca0076209827f158d00267fe821f03d6087c0c9852f0af6001c7fe88af1076085c0fb81d91c16134c286800906ae007404641eba04e20ea0c9c21f0326409c0f541939ffa20ec0ec8dd7000e22bc7fe8e0b03250b9617288d6848708f412142e58fbe362c49b421f843e3ff44f2421f83d607640038ffd115e382c10f42cf800e22ba158ce631c1109ee04f89be84e711cc6b1426d871e2192133c0131aad02e60f880b882d311bc0b442658aa63afa12fc4710cc9094e003902884a30cfc197424995b63b02112c26707fd04c60518130844703c470a4221834e09b4715421f8a26064e4ac8fc10f75005e0d3905b0076064c00b88b10432086e281907a84330d5c1b742178f763af44e342138a1a2d22107c7bb1dee2742106cfa519d1082e0f68bf504d508160608b4a83d3133c7f4416983de05a20f3c101047506862188d76832b040470a4165853614cc5734151800e1fda0a5c0a31afa39ac29f414388623cd209bc29704e215ec2328f1f08aa0b2a099c275034e283a007c3531bca0d340d2801f073633b46988093001d00ee82d803b13b104be2c08c56824b12ac68740b98a6602e208fc50702662fb206fc4d31ff102e615180b90489034e29980b182360912055ccbb0b6a047a053c52f09a636cc08185708013002460440a5821a034a03ec07d125614844a1407d8a46149450e4035946e1fa408689b68067068c70a400987ea39da003c033006a079c0038249043d001e0198009000e094c71240078012001c03e803503ce09cc287803308da14bc23584d301163df41df8e7502fa3aba003c89d000e00cc00480a508d6134c6f289e2814b01f401980090a5e00d40f3850f014a3d041cf9068814b143c019803504e6079c004807d014e02940558c4880fb00d403e80091f4e04bc0194035816200d401985350492037a058c009006640c401ac033006a094c77f85290aee037c0044035806a00cc058800903ca087a058c0330a5e00d405880df83ca18c2058c125000e00cc0588cfb01bd049609280330a6e079401a8630824b049401980090af22c140038cfb10d104960198007024a04da09dc579085e068209bc03302ca0022092c19113c500d600381370162001c1248125006a037a092c007024a04de0a5843c824b001c1098249001215e4582803510d10236297846b03420b940fb40359bd600ce09d8033011a00d4296825303ce09cc600829f047d00d6019825319b202343168125026e04ec01a825e82770f7c019413787c200ca092cdd1006502360198dd1001100ce01981e7011a049409b814313b234dc03e806116bd0496046803304e6079c17e813b15aa049209dc07d1d92381c1c98f70824b09cc0f38223015706a40924033806600243168136806702ac09b850f04f602347e5815107a21cbc0f48701028618b471e8e8d00c200cc0df841f06820d8c1b484c30275054605881430c5a023400380df04f611a40a8413b8a9619f2055c08d0276324c05580b10a1e04dc13d808d1f9609240038194827702c4287813704f602347e58249000e02ac06f41378156001c43440ab9a76023609b81e7015608146014035806a079429690670a9615341ef8c01120631ac11f808d027504de0558137006a18b410642079066290a09fc1631e9d04de055850f026e083431681430e5e1c04282850303d204fc1e884310a623d042ec8225083d04fe106813707a2081c09f83d70aee104424942078156081a104ca1918da27fa103c27b02a104de107813704163ff40038dd113c507ae7fe883a826f04dc10781eb190237441f141eb81561c0410781e9035620ec5758d5105ba331209bc20f03d607a428280ab026e086c203827b040e0824450830f107504de107850f026e15dc10b82091bbd085e055813719b21c0441d4137841e04dc10582139ffa04fa09bc007041e07a405587010356278c09b8d50841f02ac397820d913a20ea102c14b13e5072e58b8aa48157094c00389e30156239a0cac9b71b1228ac3f48979039624fa06fc0df136d05262a9854d117904fe00389e2826f0bec57540df81be28da08dc1010ae502ae1298007097a278a003c50f0a7a046c316814304f6002400384d308d604dc10980ab1f96383449a84b91e860f8a055c11b04f6))))) (q (q (q (ReplayFast.packedGroup 6 0x142c13c8177000e15ec47189e708ca31043158a2f140603440bf81311a0e04d40cf8a0f1bd90e6661d8fdc82ef29143f6886d147e09e41cc894313ce11946aa8a2f15ca05dc51d43c78136362c08583c6873f17dc61f4399859228fa1b8c19f08c20fc21b5c00711c50d963e2891d1d8a22ea1abcbe71ea90cfe291851b128d0c6e20d8b9d08d90c3e20d86691d9d0c1616a8add0b42017217cc3af1f450bce00a8b1285af0f9421c42c9800e0e640a442bd800e0f540a4412d83da092c0038293057a3a246a3812c857b03e476042b79a66304c73241338716108432d403b88ca069c6f68133069a00ea14dc1df050e3d8a14cc28b16a10a3e0888c5a84a304d4687423b84ea0882100c09f1c6e01ea0f8cfef15e5079e04d810b1f89072630a85f10c063c5a094c507011f04a404741c5809601641b885ae837709446cb41b384ea15ec18d4171927e05c440b41999a6e140c1b7417f83c203440bf813106920b5c13141959ad233120bfc0a301a208047298cf282f311940d38b3f04be3c8483d41778b023c2a0b8cf9d05f20644232800f1aa905962be8b0482c72cbc55e80c11699055626281ba8293092c03f812d119612f40a483db02c6055411e8165015a1d7c351416584962ef410e819b03322b346b58bc11976323c2cb8eed19562c3a0b1cfb508950556125841e8293223c0a4412d80fe04b40bf81711a1d04b603f812d111e02b2096c07f049612f4722812d02aa08f40b141558496107c0a4cd5b07c504b6447807f80fe02b414c814904960554465807f000631fc2c0899b054e3414096818f0ebe08ec07c89bd14be2d040b281ab0c66040417184d50ab10526001807f02aa0a641258581054e08ec68280f9025a05243af8165843a2cd459d8b1d051e2cda0a4c24b0476232c6b581990592040415e814882ab01fc00180ad049605540bb833e82ab0a641258155047a04b40bc8db91681058e3af8b4082ab092c0b38c7f13361f1c096817916820b8c08a84d502ba04042ac412d84960cfa03fc3db0007266c1f1800300a2092c03f853302ca0a6c19785531bf604b40f88087047d01fe0018051049601fc70881671bba0f2a03fc50d0006266c125807f025a05540bb9019056a08ea0aac15504960a6429c41558006092c0bf899b09aa106411e834317c22f1426f8bda80ff092c207807f03061242096c0510012058c111836a80ff305c0d94009867a170a001c003049614cc14d8d7703ce266c004847d02f204040e4902710d10026125829b1aee03dc16240039336092c001853702ce19fc1b284b9065e07640cc81ab02aa0f8c1828edd1966103c5ac844318263322001c99b07c6092c096807f0446002414c80970496232c0ec899b0476071407981950202135400187830331000e25583330006178c34f8d8f1045000e5658b8b17762f7c5ea80750005002614c899b049608ec079841906ae06147ea840f001104b64cd83e304960adc760829304e20fd407c84fb04960a4c76080db025a354a15bc2b700fe05b40bc81d917fa0a640ec8c871336092c187839f032a0bca1cfc24b08320acc11e8bcd171a2b345e08bab161e2da403a8f76856f092c15b8ec101f23b0407885ba856f01fc125839f056e03fc2dd439f80fe07645fe817913360c3c1abc24b083208f45c68acd018a2d02187c24b01e60bce26a8fb30991088e27e839e839308f43f241b38a9635d203fc29904960b1462a899b07c6092c0e48fb3093a181c162899b054e1254078822300fe0bcc0ce830f03663d52187c1c904960a9c4cd82c50c0e1274078822300fe16e41938aad09aa03dc7d984c706ae106417e823d17a22f345e28acd17ae2f74587802b00ee071c1ba866685e7025c12582c501e23b04111850d020e266c25581731c96016c03280371cfe022c28884190a8a19c42e482a701de0c3c3b3407f98a60ec47ea82f300fd125612581c91f660b140788ec1027d072612580f3058901fe17e843919d60d5c26a83f900fe08f44f1407f978a2b345ed8bdd17c20724022807e8923052c4f1448f976a0dd45dd446f847a17e221bca43040e1f0c4bc4419886e290a164c581022a0b22139c41904e511b626c8f0288d31024743444f8ea6312c6c2400f8a16119459f800e889739046758f9c887b10545cd4437946e28643f48a3f08673bdc3a68e60885f15f43cb44239ce6108a20fc41f097a266c41f842386fe41b417f8d9110610e6680d8ffd07320bd464b441f8a6e3aec318441d88ca3d52208c40906a62b8a187c53f0ce219242088df3061d104650d87eb12f63f7c516440385d6334a200cd4d1a650ffe2328dae85b711946f242c18a5a12bc1608de908c614240b38dcf0cea0b6c64b426d871e101c2328bc904da23e46ee43f583da0f36737826a879714dc65943c7985a03ba1e2ca0301461fb21e1cd731959070e26781c2878303447ee43bf8cea007a1dec1ed052609c424a43ad8b723b221b5c33d0761088e07b822283df07bc1b543a783b221a21cfc5051965065607c8194860b12e40b3853700a20c1465981990a0a3b6a1cbc1ed1a150e360f682a11a150dae09c83a686d3018c7b54365897241c21b1c3531b520d9400a8062861f0c3c2ee435f86a6354c2808fe301fa34c219fc1150f710cbe0f7816319650c8e6578eec8643383426481a9003d) (q (ReplayFast.packedGroup 6 0x45675b8ffc81e309ec03c403187c231fc003811504ae03c47de8031080a0d0c1ea805d0b75099606a809f047a27fa108c4051abd082e577877081e310a407880f51dce405208ac11505223ef4134820b066e406a105c3db053a10a480e84fd202a03e44c08e3b1f7a27ec4f18cd50af20b2c132800706860d04105821104863b1482642919f7a10a4202901d000e13f4279901501f20f6c1a182bb02b90a0667c8f5a84ef05244db426d85fa406a12dcf51185108e604d87e2843f033c0cc42179b520e3c45881af1fc5082e3be87cf0f4235ec3e24205818a0812020c04108f107d6204844083cb2f642c9411b81fe046a0e6d0131eae381a0b8c171126506de04e809b10ed037e269852f01bd06d60a3803a836311941b7814102a641741aa801e835f00dc74240df88c6037c2548d690659060e5ab8ca881c7060c167800701c6060c45d88e10a26319433886790c6e19646dc8ca518da0e941d488cf118e0e0c17581b70cc6235a071c183000e200445788bb01c60e3446d82251b36233c6dc8ca481c7001c0c18891115e22ec3be81af01c63aac7e688c71926233a0d7c53d000e1df46dc88bb05c2233c65283e70a2e235c6ae88c68307085c0d781b1036a07340c141b183f207940d8818283cb06bc6308a010a26319433d861503f236e41b28e9d025a07b409a821f01c507361c6831d026a327476a891c836b07e40d8cdb916860ac46c741af9daa211a0c1ced512c105fe28a861b0919038e44f8ed51329035682688de81830a8410540af81a21a0a03cc9f9138a3ed4422405d81f204047ab83fc808b15ec711403f8a2a0cfa009c01303ea34dc031403187b600a2011c5990b120bb2005c00b16160174136400b80ba2b0c022802317720d745d9800b16e203c407b80f501e62d9c5dd8bb116a601540608b35036a01945d7835900ee071c5db82d506e616b456e402380162dc401f802300f22b0c018858b081a30640ec811680f3008c01f800b16e203d4079807916a6045c060860705862cd2011c02300f300fc03c80310b160f6c7da80071b7202b459a407980162dc40798b53007e2b0c0608459166a01946438b0507b602b2011c023176a012c01f800b16e2045c07880f701ea0a9c5b38bbb1762015403c8cd11dc22eba03cc023176a002c5b880f316a603dc5dd83b501e22d9c02a80f51762045c1b6804b007e29dc561807901822cd464382c318122ebc26f81c7177e16bc26a86252101008e19a803f00162dc40578b35190e2b0c1958bb3004e03dc1998bbb177a03c407a8b671762015401181af039a18a2057c00b16e22b0c06080f316a500fe01f8bb3015e2d4c19e8ac301822cd41d78028815f002c0798b7080e7021c17c405f8c160a4201fc03f158606c4585403f868a00fc5858183174e017c30e8e0f05a60a0202fc02b00e6169402f400b80162b0c02ec34317720d142708bbc807f2ef4011c4e7175d002e083804d018a34bc59a808702fe2eec00580230792337407c83cb16ce1a146778bb3176e0cc41f482b91771008e0268107018a2cd4697808700ea2ed40118b6700520e841d78bb305a6001c05480371616038c2d44029800e02b2011c04d020e03e4697400b809a041c0bf8bbb018a2cd4697808700ea141427f850304b62c2c011803f043a08e40f28bb105f22ecc0148bb5091e002c07c8b668017008c5dd807501c60c145db80cf1762008c5dd8045001601745d681cd01a9017602984c3177e01740e9858c8053021c53b83c901f22d9c0718305176e0b7c677812b04ee2e9c2618029175900fe12d8b0b009a041c0bf80c5166a34bc04380f9202633741d98bb5091e002e5b38bbb05522ecc01f83af015e3e6c16882dd062e2edc31183e900150aa61698cbd062d0a462cf8eec84b7140c27f804d020e031459a8d2f14ee00dc12d901307a2347212dc037010e0c3206ac25b00aa0aa412d805501aa0a442e28bf8861b07940544281866a2ed2136cac303630c8c32f417f820234ba098ca690aa902966878353032900e675a803908ca0d340d4830d11d900ce09a8124801f28fc436800f12fa05e44f3400f826226ec00789430502001c47187ed02fe28ec08680a5055a033c068860f0c2628bc2f58659193e00cc1e2417f8fda04c44dd800f12860a041b58a45000e238c1368953019e034451784291c2a05fc501400f836209fc3f6800711c6003c13683c1145d06c60d8800711c61fb41368d0701a228bc007c86d06d6291451f89e7069e003a136c00711c617fc6158c9f1932279c04b83c5026a37e451f41b1826226ec00388e3033e09b43f68399147604340d889e7019e034463d8a2e87330dac5228533000e238c66a83a31c3628745178413071603441cc83ec84db096c09889bb06d62914299800711c609643f68419147604346738a03088628bc1368a3e8887279c00388e3026226ec0868fc5012e21b42078f05147d10663f6836b148a001c471841919aa386c5178a1d08260e2c04d8c8288330dac5228131137609fc14083a312850dae20c836a883f0e3c208441983f204c44dd828511c6262c3f6417f81463f242f485ef192218ec7ee80cf01a228bc5518c6d143904c64f3817f026225f44368a3f08ca2cfc68581a704be3c820bfc13112fa21b414b8a3f034e10720bbc10b089d04c63f6886d147e) (ReplayFast.packedGroup 6 0x394717836a838703940d2836d00aa015c68085c7192238bc130827f03850dce00386d08387070c1b5c0070db9070e68085cf0cba068e0d18e3a834b0f94052805506d61a5c00383730d9903961b68509014a03940e18697073e102411283530dea0694385852b072a0b3420880930a0e1194389439f8386029438341c380aa015c07281c31a02171c6488d4f0aae0ca411286ff08ca39cc6aa43298dee0a7439041c38386089414e86a68387039434a82c70bc2183c1428c5081cb0db428480a500aa014c07286970e2215f42028d2509261bd43668e2f0c02173469083dd0e1103961b680e504ea0894108871e81cb0db402a805303861a54148857d080a0f5c24986fb0d96042404d80e50b9618e46cc83dd0df1070e14281c30652262c352432987c20db20e1c05500ae353c301868d1f0a1aa41b683290afa10141eb84930da614742fe81c30d9d0c1e09a8c44858f029402a80570d2a353c34b416586da029437a87070e2238bc0b286cc85330c1c354424d850e015402c8d2b189e3eea124c09f0535091e2458afa835b001c366412f80aa015c648812f0e1a1d246a786fc825f324461c805500b2015c69583f11a361c1205bc9530d91029605283e1016d036602a80530d1e1d6c35d40b78d8a029413c82130e62036430080b70e060bec39240b784f202942c0805500a6015c12c8e2f04c2098c36d827f03c6143c378812f048e335c05b82b3058e32ac0d68af681b31aac052858100aa016402985cd0c9a348467986db08f61d1a052c0d9014a0934124810b0d55092600380d9014a09343a386db00a60a643ae86ab078e079c37882490e050a6602a80591a56192432a8752849b001c14c839f075e0edc1ef83d904990ede32786031c5e01641ef83d90df21ca41de825b0dc90ebe1ef86d0873f34a4073809d0d210a6614c83d90e690e6669c8e2e85331b5402a82990dfa38bc30085cd05821a8214cc6d5077a1ba46b886a0849b015402c8cf317ca1ca206cc0a50e9e1d041ec87370716015402c800707e20ac432786031c5e0a441de80d90dd6149c78d84130ab503663a883bd000e1bac15880d90e6e0f4c03c80e7813e34a206cc0550842156a052c24d06da029400383bd01b20a641ec80e70d5a1a4434e8f2b0d25039e02a80530216027407385cb0c7231b436983c70dcd0a6602a805305621bac71686a481b30294138857f01b2379c03c40d9814a001c1de82710afe379c02986d10dca0f1c34d40a5800e029435984690ded029605280d905620f641db40d980aa014c71786010b9a34841cc40a5875e0294158875100f21bac43e8e2f07a60a2c2ff839f0e6d02961d783bf03c202941e980d90e4e1c6c14c86e281b30e3c20f80d91fc5029638c8469014a1b021dfc6d107a60eda1d7c3af00f2101c74386be875f01540a483d30da238bc30083af07310ede36e86d3034a1a421b6c7550d8a3ed4392424d80aa014c003836d049a1b6c1db87031c5e18042e686ab1a421cc4286840718121b121dbc57b000e09c40a1873d0d561b6c02a80531bce1d6c398424d800e093435784690d9d0ebe2e682c08747014c1e3424d849a0e6634784690d31093602a824d080e3a1c65f86b306e73a9c160424d80aa014c1b980ed049a172a1b9c0a30d7211a438c424d8c7230ac62181ff09de0e94372824d0d710db6003805500a61d3c15886a50d7e093471686ea86d71c3438b80310e2103ee4a880fb03310d9667e8be5019e0d240cc432b9a021a420e5c32b0561058e0e58162842b095c10a422d832e08b40ce43638f8e2c921afcdb914be1552191c3b30f9a106c191435d9ae2226403c41b7836e1e2404f876c869f286c4b48285133d0cfe50c843714550cb613a8efd01fa3ac2195cc9f05210ca600382b0864710543ee431381361fa2107c00701aa026c71a87e883eb326414841a5841e0694196855706bd0696688832b096a14a4107846b04b20c4c1a981a5069a2ff41b184a5065207d2189c32b096a14a42358323067e03447ef822b0c96133c321849f06260eda19fc4b50836147419f89310516042c3ac433f955e269a196c33f08660c8c3248fdf14510cae10784330636003c191832b065a0cfe32a8ef6865b0c6c3248fdf14550cae0d2886886472254107c3230656106c1d98433065a0cfc832868b0cb2083a19fc9e1121e12d4557432d865a2bcc4c3432d8d1a185448d898686470cac20d843306460cb46888988865b0f7c4e48d5b1b022442191c32b065a0cfc1918c9a867f0f7c14582851212356c4c1432b86360cac219800f065a3c044e5432d8836147419686550d0e3a5a196c6371e663072195c31b13c50c8e34586591ded029623280a5095e355212bc00704ad0c3625586c2860b13ac17cc23d0a8100ce28c8c2b0ce63b0c019854085130a246214177813a05da0ddc1bb1bd50b8628b8ea080fb24a403e42dd81460e1c0688c831fee2512160c09b1de106565a884ef1ee504fe25d8ee3049e14b42858465196e343c6698041058204fc0ca82dd077d0b7e11e854485ab08f465042d1821a348a167c24b1a09093612690368587076472681471ecd0aee14f83968573077428342b191ae22b47da87fe81bf093c160404589a614bc02280de85530bd46cb429d836200ea148c97308ca3ff478c814705fe2072134c40f1e09))) (q (ReplayFast.packedGroup 6 0x15402c87570e8635dc20983f2822b005c28a811480cf38bc300864d002e1464274804500aa01641f886e8808b005c01c81c3008a069401c813d072a14d40d681911bd612cc231814d10e2119c192816f00b2014c1aa8067161906b60d68016827b005c01c813d17e21ce209ec033008a37ac09e814d04e20aa414a905e838736c43544045800e011436b8ffb0d5d011600b81a5007201140d6cbef0dd901160d28017007206b47fd86b10a3200e401980170a8212b402286a8835b005c0d686a91e5212b42a041ad802e319402a80570eae1c141838dea834b005c01c82de81cb17842e4805500a638bc07241a38dda3b0c36b41659c621b5a052c6490bc2015402c806b02ca38bc05241658c92178437c8e2f00d504566f586a8814b33cc37e406b80aa016405240398ce21784019806b007204540038165036603ae2f0805500ae03ac3648e270d95059600386d71c5e06cc37f41158ce200e42f081150dda1d5c0d181650dfd04be2ae8d6d025d068e02a805719e9059635386710c9217ac2e4801700aa016402980070dae3484761872d026a084c0a5874b044a34ac3a1412f899e40fc35441158072001c08a8fb50d9d045601c867101d617ac01dc03b01db04d47848ad681d7178471785eb022a1b7a073c6f704d21be2072cd210d2900e636086b11ffa19c432485eb00aa016409a80390d7a33cc35c86b701ca15ec2c086c71a561afa072c40f1a823b0c35740398cde2fcc35b84650a16005c16d8409069a133c6b488d50af600e479d86c6814b1b4467986d480d700cc33882c90bc2001c36b8e2f025a1bfa019c6b50066005c052866f17e6039438b806b072e09fc2378d6d053101ae05286710bc201aa072c0a50ce217840198007071a0592052c01705be00ce0d686b503f21b8400b8713006617fc0b281790e0d01ae0038164802f029403580170d6901ae00b806b01b3001c357406b80d6005c1b680a500a607e406c86bf021a045c04d83c70d62093c02a805316062d8c0d78b2481b3005c1b683dd07ae036435c406b8d1e005e1b6805901ca01ac003857701d6039c1e980ed0d421a94348869d17ca192c3278c2b0c0638bc34a8275065a18ac3498ec3026a005a076c06b06da039c1e980eb0aee001c07280a5025e03b43a0870d1a02171c6488e2f0dfa09d4315871c81db0294075836d01ce0f4c02a805301da1c4438584150716042c6db40ed80d603ac1b680e707a6015402c8053034603b439b41a380aa0164680810d0b8e173461c86131e9a0fba097c05500b2014c36a86cd05621b4c086838b0c8d039e075800701ca029402a805900a6039c36a86cd0d220ac41b98387021a191a073c0eb06da01ac2bb8527000e0394052805701ce045c056812f0e5601e4384810d0136079c59081a70df104be752874104021c32073c0e501ce1a82075c36d07ba0db402a805901d6172c2e38c2b187232440978cf307e20e2c1eb8728825f0db4035800701ca1a8436a872b1c5e028c37e8c4304ea1ba41278fc681d7001c072805500a604bc07586a10daa3484395412f814a015402986970d9a348438440eb80aa014c07580070d22039e073869a80d70394052805500b2014c03587490d5a1c5c09781a50e6504be1b6806b0d5a029438b80e50e92015402c805307a61cfc076c38b034501ae07680e506da015402c812f00d61d040e18079049a171c61c874507a61cda126c0ed00d604bc052871100aa014c07541c38e820294388805500b2014c0d2406b86da32dc0728743025e03b403541a5870e068e084864682cb1b3471786f480d70db4052805500b2068c383888904ea01ac0b2870b0c0219343a241a380aa014c0d1864f0b9e03ae08480ea8347015402c8cf30e8a068c035873883470db42be85090aaa22242058718825f03b435280e50d42068c326812e8347015402c8cf30e8a1a6c1e8869c825f0db430082c704ea222434c40ed81ca029402a805901da1a5c35686a11a56093432786930c2a180c16381ed1ebe342a076c0a501ca0db402a805900a603b43a48717021a191c1c3838b0e660f4c39f40ed81ca001c02a8059014a03b468085c7187234ac09780e50e3a05e43a140ed81ca029402a80590d9a1c34695864f0b9e0b02072c0e501da0dac076836d014a001c01886910d9a068c15840ed834a0db4052805500a6070c13083990aee03b437a82751bce1c2469080a31c8d03b60e180ed06da0e640d1cd01021a173c2e6865d0c260ab413f81a281db0e6413081c300aa014c1d185ef0b9a0e7c07643a3873e310a1ccc261038603941d183990ea109860d280e504c21c14112872687330694072870504ea08441b64261834a0db428480310aee0e6414886eb04ea0984692439986da15dc29381c3034a14240528399080e349437a8d010b9201ea1ccc36d0aee149c0d280a507321bd410086f887330db42bb850904ea349420482610dc5070e0d280e506da1ab434a857704ea379c0e142619dfa0fdc75841c3814a1a5c07286ad00621a941b685770a4e080434d41a581ca06940e186ad000e1a4471785e100621a941b685770a4e01ea0e1c0e506da070c130839907ba1d421ccc00700620ac41cc839f8062001c04d82b084c3070c02a805304c2001c01882b11d5201e2130c0e500aa014c39982610c021734690836a84c3) (q (ReplayFast.packedGroup 6 0x25bc1ed83d513e228244c987d681db15e413a89d70c560f544f88a091c921f5a073c0e7012a269c0768a0902270f4407540ed97e219e433d86590c2a28843eb810d1c9d03ae4f88ebd0fad039e04a81b301ce3fec4b79027144215ec075811d026a24c4725805b078e1f5a075c4ad014e28a2073c1b3012a084c7fd862f189a27c2072c62b01c5022602c80890226037602c80dd0112217a06ec059012a216c06e84ad1a06217417f852f09a60ada06ecffd026a03742a086710bd6080c04d876481bb146428b851510222134120885c81b312f4232901b1eea1b0c6e140a590223b143b24095800e233c80d82ff115502261ef85770a4e001c6d583d920ce02243d3889b133a264447e8ed703be30bc31a84130be6161471d408987c2022404a857720ce0f640528079140e02de44c892e814b149c04480950aee08044f84095800e233a044c52707c215dc83383d9023636ac0038089118622dc158887b016a0444056811709322c42044c577000e12fc1f0906707b215a4033806b8806094471f406792321f041ae89e880b321847fd8a2c80af027c71b405585960f6412b400980a20022029c0530afe03d468240538afe1cea022cc9d101500ee0ce822d0f1d00e6144893e8067290c0188a36803f02b408b804306c5005e00b801f0ce20b7c00f8671002e2fbc01986ed036a1ac2019c017007200cc36f801f0ce214642a084ab0e0a12b437f86a903222bb2019c01f0ce217d400b8033007614647e7854102ae12ac022836b204212b4354404580ae005c019803b00aa311409a801f0ce214642a084ab18ba07542fa8fcf02ae0a9c29e82528077007c33880170a8a001c364805700aa311409a81250dd900e600f8671002e00e4650805500ae00cc00b85130bfa007c30784dd0ca100e600f8671002e00cc36f8ca10d0e39e430784dd1ef5007e0038039026a019c00f8017063a052a00fc5e10066015401d801f016e1b2a00fc03b003e178400b8e2f17de1b7a01dc039026a022400f85e1002e0be428b803b1c5e1be41e886fa80771b441e886d28073007c00b803b008a014c37185eb0072014c02c804500ce007c00b85191d86150425586d708ca0a747db821880b31b4476186e4808b011402980670bd605e40d1405380ce007c2f58017071a0b5417c8beb0db9011600f8017007700ec2f085eb00660154022403980ce014c06c803880a7014c02c80550c9233cc1d080670bd60294035838d1d861ba201cc0950072025400f85eb002e068c01dc03b05f10256029808900ce17ac1c681b10345014e2e4809501ba015402981a4807302241d0806701ca00e407540dd80ce03667da8152812b016402a864919e60e8400f85eb002e01ac3a48ec305aa1ba2044c3a100ce022408a831d02a60292044c01f002e04942a240678d823ff409a8007003e17ac00b86af1d8607f418286b0808b01144a98e2f00cd01163658ec30dbd00ee2f085eb00aa015c275826303fa1b2a00fc0070076007c357403b8076007c09e866f17e617240198007008a0cac158404584ea069c0198017079e22e436986dd0a2e04bc13f8287072e1b2201dc0070076007c09e850d0bc200cc02a80570d96353c4a982630dba1b240ee8533008a11947fe8a6b0a0e05045f6403b81b2007e2f08e2f003e1acc01d801f03f204f42f08089026a05941848dec8113178471781f9074217ac101809701ce059201dc01f0bc238bc37b401f827a19242f5803b012a007c09a820303fa025c27788b100aa0164044401f803e045204ac03b027a0c0c360401f827a0bf409e85eb003e04d410180971d9207f4277840f076222c41c98c9701b9007e09e840f0bd6007c1858ded18d202541a980dd8c92053204ac40f0bd60c2c63486491ed600dc458814c81130fc435e401f827a103c00f839106a211c417b82e906620d8200fc13d081e00ec04a80dd0352007c17e85c2803f037403181a9003e02242868033054e005c29e805500a60fe457c84c3098a095c57f88cd011636bc354823719de091c57a40dd83be13b4076806319e2022400f8ffd01b903b60ef84ed081e37e4076816906b6170c06ec0dd0dd905a602c8057175207ec59c40ed80a6015c58481fb0001037600b823d003207cc23981690642055c35484cf02fd025601d813d0bd607fc04b8df90d8100ee019867b0c2a17ac0d3803b04be03b4133403b8bd604f400b803b04ea19bc5f981ad1bce052c09a8edd03fa077469b8d0b01ba09fc04a89a10ac2133c6bc8756835b005c0d68135029506b62f5803b0c9207f4277814d80aa01641f88742827b04f40a687191f6a1cb20a6c13d0c92172402a805900a633cc0a681ad02a6001c0358d210d4106b602a85c900a6001c0d2c6cf1a421a620a9c225000e039436b414d80b201543248cf3027a17847da80070d9e1c747178328827b1ae406c80550b92014c690868e822b052c00b4045800e059201cc6490bc200cc02a80570dae01ac285846502a6050415d839b0d96353c36e82630a660ae2019c0170072150c00b80330a32144c28a86a9008a019c003902d0db9019e00386c8808b005c28a86a90a26145c28c8033008a019c37386f30dbe0a5c2698cce80cf011401980170a2a1aa4289812d205a1c12022c05500ae38bc300864d00ce311409a8115002e144c27480450066) (ReplayFast.packedGroup 6 0xcc403880050956030c005844900aa067425584f309ea127c03982310ef501ce27a84f90aa201cc2648bfd01fa09aa039c00b09ea15440e09001098d015622485090a1a01541f14071800a12ac061807280ab040c2a480f72056135400585510a92001425580c3033a090402a4025830a2952002c0c3001600941988337068200bc5468a5114fe2a4467285970c4201c41d98005198e12041ba8377153215b454d4071868229440618337005e002c53f8ce50b2e188401285090a1a01c422483e280e30cc41a08a91066e2a341698a9906ea0c5c1da80ff14d90096012834114a100960128481001601c4198833706822a445468a7f05a601dc24b85970b3a18842f3831906ea2a6407b809914dd01c6061834114e900962a484f300e215cc06184d50682002c5288a7f14ea2a2c54c8a9b00ee00940e3837902ad01ce005819680e3030c0058073005e0d045288a7f14ea2a2c03b81c70262113402785990b36168c0388a5320022a5419881c5152104c6005834114fe2944061807700e600bc537804f0b3a179c04cc00b14fe075c545402f813229340178a4880e70ce407b807281eb327406a40c381ea12ac06184f509e60cc47a480c30a1203d40b7850f06620544286813082a312ac285850902a2083a098c237001e02b4531848714b503d62a785510a9203d40ad813102e7142c286850f1b71056e286850f0159054627a84f31e9103d60c480c38016030c1a0819a818705cc0058a7b09c62a1a04cc027004a29ca005c00b031a0542005c00b0a9e142c2a485090a1a143c07a815102ea06040c5818f015a36e452c8a5b14ae291c01280750186013c04c859701fe0f8c6478a61039e056c0808a63066211720c7c54f0aa21524286850f14de294406280ad026103d60a881750a120afc12b84f309f203cc07a824480e7153c2a885490a1e294453780c5018604c40398a6c8253142c2d84119839e0462005c00b02ea0542005c00b09ea04a20c2ca470186295a0a8c54f0a1615442a4850d0a1e02b41af40bb9b72295a04cc50b0a1a143c6dc8a548017002c0c7818d030a0ecc5388a4b004a0d0419d833315062a1404c8a808017142c2848237074e091c26a84f5001608b4543818b14a205d453c83d50a122a6c26381d102a2087411c8119200201b4529400b848e08dc05d86810a12003c27a84d5151212141ab800a817714241ea82370a1a143c00f81750a1208dc285824705c63f4428780d5001e13cc27c80bb048a09fc02b86871ad909362858509046e21a2123c3d50a12143411b850b09e61524287820d11be28dc10089b684732a5c10e82388233046466d849684732a1c116818b1bee294464780250b2e323211bc50d01c508b653a8181150d07267c281c90d19083611b822d041908de07183e113fd083610680e307b227fa106c007117627ac10687c4845b038c4ff82298aee419a106c35d123907f6639890e83430b7c0d08670803b04346dd801d1bc507ee0038045808a1fda0a8c257150d050e00387fc806300c408e40e381c622540fd814302a107ee0038143029604d40fd82df0ce217ac3af820283f7050c114814a82873fec0714137826e050c0fd80071ff622ba0fdc137000e1fdc0a1c13703f6149c00388df0a4e001c7da8802826f04dc0a180e303f904de10681fd0a6614441168137029604d463a8dc0845b083441d4229826a0112106c1fd0a663ff409a8147008907f60fe8ffd0a4e08340fe8147107d08360a181fd8a4e14cc49f81fd11320832113c63f0be6077c76580b5045212241dd420d8a4e14c450c41fd8a4e07f4106884883fb083441a81fd09f60c34003820d0a66228c3fc8c73101908367fd81fd8a4e27fc299807f000e22ec48e817f0a22150c5a186710bc207f44b08137108d07f675687c483f7050c071413789f613fc685856b1a25039627f8ad681b308e4158407f81ca3fec09b80e500fe03647fe41f59e22334a0a1c4fb1e6104de072903d026d03960a19027057a0b7c33885eb01ca001c0fa83d1000507d640088230ebe327a0d0c14b026a17ac4578c9912b1050e0a183db01c5050e2bd80a700fe001c072855701ba15ec6eb80e30a1a050c1738543081e19bc603863f1002208c4318fc10f2230a43e7414387a2038a072c1b304e215ec072883a825312e479c408f800e0b9a03fc07f011e15ec003812904f2379c6dc4129800e01fc04b808f1b723c7441d407f828610c42098129011e00c4003807f1c32150c33886790bd619640e58e9f18fa1df20a1c57b1bb2001c04784fd1a62052c09a8d77115e32744874129886a169a047cffd111e00c429e83e30342050c218839508ca04a4298850b000e11dc283808f1b7d04a6298850b000e11d40948f8e83e71dcc04e88a683872b4c5b080c3173506c619187cd04e61f4a0d6ceb5041906a60fa82b0816314cc15180b0834b042c06883c28347214c7fd8a1682ff265423284bd1ff61b0c41a41698a4a02d41134165881a38020acc007118100460088158802f005c2c3415f802e057a0abc0171969004600b801082a7005c2d9414d896233da0a0c7ad02121fba09ecc91187203441b88d06825f40fc007411d8aae037208ac10b02122692076c8a318e5037606e8ffb0111039e2a086710bd632643ce8ebd12b9022602c80dd01120254073805901da)))) (q (q (ReplayFast.packedGroup 6 0x14a40dd808b1a3101ae2328041183e3b8c3778cd305ea019c65b8f4e80cf15342a5905f02063ad202cc09f00d5015626784d1025d00be01783db00b2025402a8ed51385015604a807700b200bc21d85e500aa019c3eb4055812a01dc02a802f00b203740848ed501d633fc48c82ff05be0584338805b1d31015602a89a700aa1eac003889b01360164017843b0bca019e2538ffc80b300bc1f08a2b00e6217a017c0dd005e015402c894d000e226c0f087ab00ce26ac2898fbe80cf015401789a7196e20aa017c0dd005e001c3bc8059111a019c467810d050a114c46881910ff900be0338059005e1e7406e80710fb602243c6809905360f4c03b4099944a1f2a044c05900ce00bc03887db01ba155c09f87d680e30164033802f0f3a03741428bf717fe136c2c7402f81ba0434044802f12e23af418d895d07a2259a017c1e1050a0bc46ac85ed026a00bc0928ca910be01c44ed402f80aa001c51582df005e3282044ca31104232dc4b74067944221647da89d480b301540038089014a019c04c89a5056201642bb81151b1617ac3078859055a09fc11d40598132019c00382b1011201544d28cff00b102660448067014a026406e8055000e226c143810d1db23b7c22988c30c1a23445f9846b096e39e42678f42813303740338089014a015404c84bb016e06d441540b783be043414382510bd90266033808900aa33fc4d3406780ce0262052c08900ce015400380a5113626ac47e8ebd001605fc41e80ec814b037404c80a510be06d451540a580aa002c05281b510b10296143810d0305026640881b51261022603380550f1a02243ed800b036a1d92044c7d7196e1d92033c06705761d92033c05503da019c56b882a80cf019c15d885880cf019c08e805903da026456b810d10be022413f845301be2172044c52d03da0224127854d0799026615d885a81131e5c42d4067823a019c42d82df00ce1f5c33d81ed00aa269c1578a2080cf07b456b80070ffa016442c87651d7a0c6c42183ff10990156033805501122162032c0051d99015602a8065016e160414982ce80cb02dc00380a502ca22ac04c8065016e05940a5813500fe01642898055047a084c07340a5816e001c4678213014902de03380550132019416f86710bd6001c15887d513aa02dc14881cb1f92025c03c8269144102de0968054814b0264075806480cf0154096809900ca029402a823d00fe01640618f87026a052c6388097016e02ec6fc8066818702dc04c806500fe016418d89668177026403280bb00a902de05b80a4817702ec75e82c90fad02ee16489f0816f0264032811307a20264032807f00b2144c02a823d1146039a052c055000e0b24467409993360152046c0570ca9022615e805480ef026c04f87c080cb28ac164805580aa0194515806500aa217c02a806500e73ed44ed4071812e028c13489f480cb01c40328073028e052a039c0711f6a0192038c0a502850196032885a80cf0c6c5044065800e233c3eb80651d7a27c2032c07f00b20f441098a090636288202ac00707be0f841ec80dd0ad20154033807100e601943ea4073870a0e9431b86550c6a2fcc20d8e951d9d01c61ef83e107b2015403380070ad2248c50387cb03be0f1c08580571b1636342de85ef0056033431d865f074a16941c482ee80ab037400380550ef101966e680b680ab0f7c1f083d9116e0ac46e688c2803b052c09a82df0cde2fcc33886490bd60aec435886313ae07a4277838b1929002e003800b0f5e3b1444f400b81c60f4410e800b003a01c429e80e300ca0bf402a8df1012e0f6c1a28257039a346202ac01d01c6002c28c80710a8219e432c800700aa1df446382fd042e04240448f5b07b60ac2032c21d001601c429e806501c501c600384810a7a03547628e34803b052c09a80070016007463988ae803b04d4240853d01e9002e02a807110d601cc10e805500e20074003831f001501ce02a89e500e3015403880e307a207dc1a480e3000e0f6c039877d0fbe1f3c5f88c9d0ce204d4324814b17ca0d4c06e4073800e14640398fdb118d01ce00380731d8a0ac2039c10d011901c600388dd1d8a1f9a00ec5190a8219c42f0801d18e637c409a814b00e21f9c0708977063a219a038c21d0a7a038c25c806587b6085200ec055000e23843be88dd0276007415840558a320a1c02a85410bf219ec30a8e9a80ab01547bd8d1f0c21015626e85fa805f144c25684e309ae376c6bc889f1202253c34381df0bc21a242e9825c8017202447089b9128225ec25684e318ba0aac2e986110bee3cba002c0050686002a012c5ab00f10016002800b8016056c0b98a64801713940ad800b02e62972002c0050956030c005850b09ea13cc27c85510a921424286850f09ee0cc419b802f00e201540398077090209340e081b9205e130c2af809901fa0dfc1ea8457004a0b2c0a58065028202ea012c00b0aa2030c0e080ff0a16143428780651b72009207ec4ab0a1213dc07e823d1f1a178a07ec00b0aa215242848129033a381412b80ff01e60b2a04cc00b149e2a3c53e82d9152501de00284ab0186002c28584f30aa21524284850d09aa0674071857304622f9c0dc886880e7030c002833100e212ac27984f5093e002c284850b00aa15242b782e30a1a143c2648be71a1209940568a6680ab) (q (ReplayFast.packedGroup 6 0x24e45098d8b0716002611385e8800700f41e88011005e00341ed803b0002103c001841500860d24825837b0682002421f8881026a38a432a404384b60df40858792807b0f4400083db002900ee15887811126069446440378fd200d446f8fc512f100b60058e1911de37bc43f400d87b6001c1e8800104da003400a402b89ce2f0a006c00d00020bf400883d120361814017840f0b62011433885eb0c92001c013c2e518460dec1b0834907d62f8c27788c71f7e1f3a011cbf1186e0d92010c941126e0c6c493400d802200bc00083d107b6008403f800d1f6a236c07d800b04860d2449b82e1124d00361ed8021004e003400082fd00fe0cc41a08cd3042a40bc0114027800a009c2a682fd00020f6c010807f000e0f442c581cd075a095c08b85bb075600dc0d78f2106d209bc13584c50aca141a013c00107b6008403f82fd07a2073412b8117004e162c64385ba804f000403f82fd001a0d046698215014e008e00582428043001c17e800107a2406c00ac8df127e28dc50c8d710fd1004617e8007042d002617e834108fd000e46487d103ce25aa000c00105be19e432c86710bd608f417e800707a2000c1bd837f042e0524008802f03de0aec00a800705fa103c0e581a9012e04d42e1800900c225d200ac6450f521112008c00707a20524000800306fe0dec44782df0cf2196443186d9105d000e00182fd081e00341b08351004e0044613802f0692016c00082df0ce217ac2e4823d000e0f441ed8149002a07bc15d85c3012e072c17081a30f521454077879b1bde1dda00ac00300c60032001c3d105fa103c1b08351001a009c0088327111e00041ef8007074200540108051006e0f6c03083470762000c6c4811703b600ac0be8ab716fa2e1c5c2802319c900ae28081db09fa362420783610692309c01584c9005a0a8c0d580d30a9a0302016c00507060b7c3388649047a160c2aa827d053e37f40598661005e20041f5809b036100ae16f86790b7e011c08b8383005e19643388649047a135415180b11bfa153405980f91dfa032c7cf804f0b2e20bc411886307d636ec141815f0889009e2828ddd006e381a008c005000e0f4420782fd0972052429b816706c2189c2358351001a141c1c98011023e01440308380802331dc2ed4001800e0bf41ed8217005a0f7c1e8821d00560004008800f000e05240218117004e178c44783ab10d20e3415982a3007608d4082403b800a14cc00383ad0ae615d42a680b9020a39fc095822f006e141c26081be805b0014015800100920f7c00383d105fa052421c8011075a0c9c021800f012e223c1d58869071a00b40be817502de0d1c01d837b007a3dac02d804b01de0282025c5cb0b9e30ac32e8445039500f68008154805b0f44003840f05fa052408b821d074200b4010803d006e00341b383410206012c55d8b7516d62e4422d81188097012c5598b7300be2c02025c48701561e7c2618b7a805b00b421c404987a210e4003805102f600b605c80a8804f001c0138335068a05ec5cd8ba3090e2dda013c2fd1732103c1e883a1157e009c01681af006e2d94607807103862d3c16982ed0c32182c2db86170b3e0214646831517420d2c1ac8b9e805b2e640138367160e33bc776802317350046002800700020bcc1d683d102920f7c10e848108d614dc0f58167119a17641ed84390bc600f401b8043022e2afc5bb8b6d160e01b40244001805e001c1e8840f05fa05241ef83db0762045c021838300020ccc198807112be0d8421c85e306922cc432980d880030f7c0158011081e0bf41d88501000e0f440a483db0086045c017802d00022aec595820501b20134080843c805b12e47364011881e0bf41d885050686061c0bd8009001a01bc2c5400187be003c20782fd076213f41c1800707a205241ed80430056045c017888f0742000406c804d06fa10542908f5b0692195c1b086430682083c7eb83b880032ca400882d3153e009c17686190c16185c2cf8eed009e3234000806902c60d2c1ac8b2c802300bc10e80b3046608d407c810100222cc458f8b1b164e0fa42f18ee9165a15d42eb84c316410046169804b01b200b417686190c2e013420a8521062a3db45ca8b770696020c0e780110912048432d404d9192026c3e8402b805e001c1e8840f05fa05241ef83a100560f6c1d88043022e13f41118b85164a0cbc0b380d9005a002403885bb170e04041768b8b0c32105c20a8621198d00ae002802f07be001c1e8840f05fa05241d683a1012e0f6c1d58043022e2e14015805b035e00dc6ee80a90baa02040438071170e01ac026834306c2033400983490b7a17242f5864901de3bac0e5407185fa103c1e883311e2901ae55b8027168e087417686190b6e32e45ae8439020614cc11f402b85fa2e141d0800d16060d0c198802b156e2e1c02fc05f05d9019e4258763015e207a02ec409005d0116632907c808314b42a34019805e0114377800500ba334c181806701c6003c09b854b08ca010400c839d0f4a2bc4049816b1c3a0ff4342856703c9019e687846509aa13240338ffb1ad1019e66982f51a1e119426a84c900823c842a58127035a15347d54045805e0534232805d000e390c3618d0f026a011441f405d800a11940208ee30afe307c2a682110a96334c37783d905ea019c09f805d00d6) (ReplayFast.packedGroup 6 0x10342c0803b01020054019803d00f9005600a803d87161902019c08119060f6c03f4031800e0f8400e824b08260204019803d00a9008e00e824b0132013c0188413000e0f84040803301260114011806b00ee078c1458094808b024c01ec0470bd2017c4628044803b00241f08581003a10340818d05058a041c2268033088200f4053808100da3f140224047801607fa01ec00700a900761f080870b021cec223804a80130f840ec808707aa0f8400481d9010612cc211400980120764009c3e1010d00261f080470062003c0038081081a00cc0248cd5007a006c00a801d18fe14841c58c9f0012004a01ec047081a012466a8033000e0f840188081007a01dc03e8c9f011e17a409e8089061201fa01ec047081a0124019800707c200c40408581007a01ac63f80d100d2078c057863518da000403140af80d60e2c61c8c91188e0fc413184130692067c644403d80620e2c0078521006602040578c7f007a002462140af80620e2c0408c9f0bd204f4002404783b20f8405780b1010e12ac20681d9008e3b8c0d5841c816302bc44780af000e020423280ad08aa12f45a040af87c207640414081800e0f6c3af800707b602041618db8812b02d4618401f812a007a055cb5b017e2e22054c41b050e065201cc039003d00be1fe802e814f0d4c01740a581b600ba050c42b005d0266213802e812f10140174095872a00ba044c46503e901861068a0080ab02247fd8004806f0154030828b006d002e0f081df0079001600580048127002c0b8408f80162862045c00b10a9003e005800e8113002c4014087801620fa042c00b13c5020e00588688103002c3e3407f801627b203ec00b12d501de00588c880e7002c4e540718016244a037c00b0f7901b6005876a80d7002c44940698016220a031c00b117d0186005891e80bf002c437405b8016287a02ac00b14090146005895a808b002c412403d801623ca01bc00b12c5008e00588e48043002c40b401d80161e8a00dc00b0f01005600587d080271e4c005c037007a20ec003803d0296051c00981a1002a00f40a581470016243a009c01b008a069c13a801501c600f40a5814707a2002c2a58407003a3bec46d82210026386449b8791048609fc168401d804611c400a803d0296051c02280e307a2002c003801d0041008e0178015007a052c0a38045034e09d407183d10016051409a80071e5a086413f846b048622bc4ee81fd004639641c68a1a803701140d38275002a038c01e853d0296051c00581450272001c0088dfb0b06006c77d88db1e5a004c3c8824300a101161ed80e280730e3c0174037911e038a00ac0e3007200dc00a403d8002038a01cc2c9007200dc0718ffd026a00040fd4039806e0054071403781c600dc0008ffb011d00de07183d1000e052201acffb100900ce2068046804f322c017401f87f600ba00ac0011075004e0058900800b007c02d805500d2004c0028a43005e1fa400f8a3702ee0f444ff401390d2001c46f8a19002626dc002812d127e077c0348f3f002a084c3f48d8113fd005601781a7000a290c28e8a37002a133c26583491a26117c099401587163b3c1158687019e19240a781988027016c4348013062600540d387e9000a00f401782a7148628dc3f880351b42301449f80cf1815004e0028a43007a00bc00989e2802b25e4002803d005e0a9c52180150fd200d470f401592f2001401e82a700be290a002c027003e005450c800500d200e44344027803e001c0194015800e237c00f8055002a01a40174015803e28dc00a800711be1fa404d8005136e042401b83c303da0a840678dc710d1007e003802711bd005600388df003e009c00a401f800a095c003804504fe33541e8801e808b001c46f87e9127e362c2f5860f000a35244db400590d206cc022800513c5011600388df12f209e42bd802f0fd2278c31589ff026e0b7201ec069054e081c4bc87e91316016a019c05511bd009e3f4803d081600cc017802712f221a402389b704ea278c0228062804f00bc205809b193e03447e285e9021230e44db83cf143221a462380271e7d00ce01e843b0fd2026c0fc803300d225e464f85e90bd62aa4307893f1ec20f3c13b403d88761fa404d8061006610140348979193e17ac3078f61136e00f4434406990d208944f14061805e01844bc886913c609d417d840d008a26dc031c013148501864ff87e901362cca02ac97903c228dc4f187e903ce042c04d802f03fe10241a985ef0b9a18ec07480cf059a00041044013854e0f9402f897904ea069c02a825f00c601840ea81b90e1e31dc06b801280c709fc1438397127d01866ed851f057624fa02fc55704b200bc3f4833f136e0a141e789ff01a2016c051894480b7001c46f40398fd2001c46f83d113fe028c0178037071a00e2028c27f0cd5013e206803c809b267c7fd8828800b0014801404b800a301a024c0050569011e0028ade808b00146604043800a349201ec0051b5900ee0028db4805b00145fd4027800a3022008c0050aa900366338799013e1dba000c3df0001000e2928dc4800309b40038001000600341e8801100fe00b40058e8f10fd004600083d107b6000c70c8011000e00bc17e840f0b62150c33885eb0c92009a001c007007a39cc00783d1000201f4008802f001a0f6c01d80030fc6))) (q (q (ReplayFast.packedGroup 6 0x8c0444005802a001400780170036006400380348033006400f88951399006600c889500fd00666e586370caa18f430a80b8802f006c00780070562007c017825101e1001601c800f005e001400d80832036343c00c8af1066e0b5c2108cb3002e2f740b6802a8037003c00d8895139d006e00d8ffb10ad006e017804d022200e4002803703461344019400f8072017c007804d1422286c088845304fe028c1cb8850801f006c00f805f000e104c07b84d5001e28e40248061011a2382007c007001e39842688687171e18dc0508dcb0081006e01c801f00be001c047803b08360ac403c801b0fbd00ee01c8a390092044401d400f80f20094007408f8062017c0478bd517ba120c26a8bde811f0ccc1988bdd09c2005a02fc0070346237451a805f14820a3c00f89fc8113025477a40398112005407f80bd0072209c049801f007a0244003808e812300e4048833d1f3902460a38deb005e024201cc03d006202240038015003e03cc80980c5012e218c0888038818b225400f8007201a202c41a87f705d63d62044c089005e334c01e801f000e0cf4011815c8187015c30780c18caa02e679b84e50db1022600a803d003e022400380c10172013403980691e56373403640b98182001c01e801f01720ac403c8899142102e604480c1003e02a44f580a90171030600f8089007a001c48e8055126e249c147887e8113001c018808911c200c40448015143600c40448941003e226403040bb8062022205cc0070492231a05bc0b7017224544e6889913a502e648780b9009a3cac03940b98152274205bc8a9116621d4054806e811f02b4011806b011e36e404a8b26811b023462f40b3870a375462f40b1925a245c43c80af8102021c10040ab926e39a450840019a6a06dc1438001013a01ca020c11100e500a60148ab900c50006000820a800b010400240a782d20012051c001069d0286000881a813300044c34097800220ba04ac0011b11024e4428004811f0004404408b9c760012044cc1f0009021e2bb8004810b15f400240838a5a0012040c527000901fe000898c80fb00043c34077800223da026c001009901ce000817e80e300044c2406f8002225a036c0010ee101ae00082a480d300044d640678002227a031c0011149017e00089b480b70004439405580022402029c0010fe90146000882c809f000447f404b8002241a024c0011371011e48e804592123ed4406403f807a0ac2014c001162a3e0a010c0210ee9005e00283e107be000400380171592045c0568b89018a2cf200bc005007e005c0558b3d07be00a200bc00507b20014000800720322cf4059803f1712007c25f83e1067a0cd460f8bdb004a2f3c5e98111021e05fc026809f114a409418781d3002d00fe00283e10047000408b40218042008c01e803f000201e42ab817f021a3b6468a8451121224740bc880c807f0014000817f007a01e4011803f000e149c2bb804510ee06dc03d85eb0406228c03040458002001401f8007008a00f42bb852702fe01e40868021022e046c05680b516221d7c0f98fb500c1011601e835d004100fe0118921007a01e40108d7102b100f61f08004804700141f0800102fe01e4086802300770004002824f000e02b408b8b25045234d2011c001000a05fc03c810d049e001c01081f100460004056811718ce2c92011c005000201e40bf810d049e001c01180ad022e00e63af8b24804700040bf8079021a00840028275049e14b401183f480430004002817f004200544f5891709761e5c217824f01be307c03c81a313de0434268851b0067289c00c4021800200140bf8015000e22d467f8d8b13de17ac2938020805b0f5c00240218aee0f8403d8078803b093c0024001800a09540028007000200b41ec8dab09f600cc0108f310039003e268800e806f146c28e81a28067014c0024031897e0012017c4bb000900b64cd8004804709fc68a402190c6200440a87691ae2214200fc3df0009007640587f7107220dc6b887608037028c00e89ad0392006c14886870d1a07b42f5861504060c04431401d800a0ef41488b3313ba218c02e8e86803735b413f8f8505220e5c431401587b20012007c51d1a9631b2004c3850a3a13c2002c00500123ed40074013812e0284017401180ba029c1b0400f81062254043400b804e029c2098400801302147fd80868003001c1f0805500260af42068581002209c400d800907c200540408047001617a42f980210002007c00e800f01163b1c61f80371b06020a00ecbf3003a008a00fc021010210342c0801104e2011c2f7863b0bd232441e7801f186a019a00fc0a7003d007601f85f300163b1c61f8037003a029c01c402380b63c4c03e4001802a004c80e8001026d00761c5822680270024009401b87c201b4004c3e10b0209e4004802d00dd002600383e100aa002404085810036327c621801d00ca4124038401d809e014200dc00700aa09e404085810bd217bc64885cd0096013c04b8085003606d4028401b878238e463c401587c2001c02a83e10036005400e824b082602042c0807100de310c2f48c390426012c0398097070e337c64183ed0692087c028401b87c2021c00ac3e1003a092c00a804f0041005620685810096008c1f08413000e00c42168015003601dc29280b51eda0344188806a802b) (ReplayFast.packedGroup 5 0x3c0254003803e006c00681df000601cc76882eb19a60122001c01f003601cc00185e91ed1000e00f851f003601cc0ef85f30c7e002c016804d001202d461f8003070a40441dc828d02460eec2de84250912031c064807502a5002e00f8bf30a3e006c03981df00ae0a247638ed10caa0134175800b1f3a0264013801108260dec21f801c801740340058096803b01a40388fb500a1006e62185eb0c1e17a45f98f0f003e003400d801d188617ac30785ef0cb227bc01680b900f1007600f8c430bd217cc05a8d43153a1f2200dcc430bde18ec2f5860f0cb217a45f98dcb002a003401e80b91e1e2852006c01f0102021c01e8015001a006c00e802b188617bc2f5863b00f601e46e589cf14223ed4427402b803e077c02680731b960e14015401d801e007403b889500a9007600f803d001e007403c892500ae3b1c13d860f03ba3e241808812803b007c007808701020804023401b803e003400a803d001e001c158801b00b621e443b8111003a31b200dc01f000e00f4158800d002a006c0268073016a31b431e85c1018e00be085806c8037001c01e82b10222006c00ec63d0c6e185432a8c5f08263434045401b803e001c00a803d003622d41d482eb00723e74463401b803e0ac408880b5018e16f431b8c6d0041003600f802f003a00f400380250036021c00a8021013a01b43bb8a25001a1d7c021805d03e500be00e8007001e21d444a887e803b007c007809f008e007c04f8073007a001c0128087010201ec2f58ec3026a026c3db8ae90419006e00d800f010e005401e800701020074017811100660a0401b820100723ed44634039800e1fea01bc01f112a0832019c01f0222003c003855701623d6c32a8637008e003c0038087010208046cc876c805f007c03c82b1004a0a2444a8936803b007c01e800f000e0134039838b003a0ac40278ed703be00ae0538634803b007c1c58073001e001c20a801d00b63b5c31b865518fa01f200ec01f082a01cc6178d8100d9006e00a801b009a001c037801f071601cc76b86350c7e003c01e8077185201c200dc01f007a003c003801b00f20ac401282891219006e00d8015003e003c0038111003a3d6c32a86570c6e190c614802b0fe621dc2ca8f9c8057007c00781111eb6195c3218c29010e02041008044803b007c0038087010222a410089c08037005401e89dd003e083400380870102006c20a804d0402231a00dc01f041a003c003801b10fe231c05980668037007c106800f0036013461780548037007c057820c8033344c0d3821a800b05d4002401783020012007c01d000b02ec01e80050072053400f8007015a)) (q (ReplayFast.packedGroup 4 0x27c039803d004a3144088860d08a62fcc64d80150016068c0c888408003007c001800d0001001600f8005001a000c0078000800b005400f80050006003401e82b1001234d401080a9209d002600f807300c6013481280bf1a29001600f8003001e06da001c003000e0034007800500d600a401e801f056202b40118b27022200ba002c01f001200347fd8007001e000c0088005002e2b5c18e801901ca1414281836f1986064c05280130562005405b40118012069c13a831f0379002e00f8073123a02a44f540098012001c00188008013001c00a800300a6000c00787f300061fec0048003015200fa004c003001a00d2001c01f001201cc001800f00b20152004c003002a002c0088009001e24946bd8291015606d440940098012004400a8003001e203c13d81351a1e2052004c085002a0024001801b003a0194007890a803b003c47587bf0f15006e0088003001e02146bd801b081a3ed402188ee80373fec48740118006003c00f80468017000c00f800f0016183c02b80468017007c007804700ae0302004c01f00060034005802d0012003c49080c31275002e00f8003001a002c0078920801700240068003001600440078915010a35ec40c806511e90046001800d001e24b2005c0570caa183c05c8a39112a277a004c003001a) (ReplayFast.packedGroup 0 0x188007001e007c001800d1a6a007c00080050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24572 : (runProg 6 (evenMask 217) (s24572,get4 s24572 0) p24572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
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
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h64 h76 h78 h79 h84 h100 h108 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s24572 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5202 u22 22) u50 50),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5778 u50 50),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R Z2346 u125 125),Z3595⟩,⟨⟨Z387,Z5322,Z387,Z387⟩,⟨Z1554,(R Z6538 u28 28),Z1554,Z1554⟩,Z2613,Z3875⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5437 u50 50),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u100 Z1751 100),Z6933,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u121 Z2961 121),Z4403⟩,⟨⟨(R u84 Z1007 84),Z5586,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z7439,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u126 Z3306 126),(R Z4950 u78 78)⟩⟩,⟨⟨⟨Z35,(R Z5227 u22 22),Z35,Z35⟩,⟨Z1360,(R Z5817 u50 50),Z1360,Z1360⟩,Z2413,Z3642⟩,⟨⟨Z458,Z5347,Z458,Z458⟩,⟨Z1592,Z6737,Z1592,Z1592⟩,Z2661,(R Z4091 u78 78)⟩,⟨⟨(R u1 Z825 1),Z5472,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1794 100),Z7070,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u57 Z3032 57),(R (R Z4531 u38 38) u50 50)⟩,⟨⟨(R Z1044 u22 22),Z5623,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2136,Z7480,Z2136,Z2136⟩,Z3372,(R (R Z4973 u50 50) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5268 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1391,(R Z5856 u50 50),Z1391,Z1391⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3718⟩,⟨⟨(R u12 Z548 12),Z5381,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1650,Z6791,Z1650,Z1650⟩,(R u117 Z2758 117),(R (R Z4231 u22 22) u50 50)⟩,⟨⟨Z897,(R Z5498 u50 50),Z897,Z897⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z7135 u28 28),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4623⟩,⟨⟨(R Z1128 u118 118),(R Z5708 u38 38),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u108 Z2219 108),(R Z7650 u28 28),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3439,(R Z5013 u78 78)⟩⟩,⟨⟨⟨Z292,(R Z5291 u22 22),Z292,Z292⟩,⟨(R (R Z1471 u30 30) u61 61),Z6134,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u57 Z2522 57),Z3789⟩,⟨⟨Z653,(R Z5407 u50 50),Z653,Z653⟩,⟨(R u65 Z1700 65),Z6890,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u56 (R u54 Z2890 54) 56),Z4319⟩,⟨⟨Z943,(R Z5545 u50 50),Z943,Z943⟩,⟨(R Z1971 u118 118),Z7275,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3242,(R (R (R Z4926 u22 22) u38 38) u78 78)⟩,⟨⟨(R u57 Z1242 57),(R (R Z5738 u38 38) u50 50),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z7768 u28 28),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3524,(R Z5037 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5209 u22 22),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1320,(R Z5790 u50 50),Z1320,Z1320⟩,(R u126 Z2382 126),Z3610⟩,⟨⟨(R u65 Z418 65),(R Z5329 u38 38),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1564,(R Z6566 u28 28),Z1564,Z1564⟩,Z2629,Z3883⟩,⟨⟨(R u12 Z770 12),(R Z5454 u38 38),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1755,Z6947,Z1755,Z1755⟩,(R u126 (R u121 Z2992 121) 126),Z4431⟩,⟨⟨(R u84 Z1011 84),(R Z5603 u38 38),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u57 Z2091 57),(R Z7448 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3319,(R Z4956 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5238 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1365 u28 28),(R Z5823 u50 50),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2430,Z3649⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z5364 u38 38),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1614,Z6753,Z1614,Z1614⟩,Z2665,(R Z4103 u78 78)⟩,⟨⟨(R u65 Z845 65),Z5476,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1845 100),Z7074,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u121 Z3046 121),Z4555⟩,⟨⟨(R u117 Z1067 117),Z5627,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7506,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3380,(R Z4982 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5275 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1422 84),Z5974,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u108 Z2485 108),Z3735⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),Z5388,(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨Z1655,(R Z6843 u28 28),Z1655,Z1655⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z4255⟩,⟨⟨(R u84 Z904 84),Z5511,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1871,Z7193,Z1871,Z1871⟩,(R u126 Z3200 126),Z4647⟩,⟨⟨(R u7 Z1139 7),(R Z5712 u38 38),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2224 108),Z7713,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3452,(R Z5020 u78 78)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5301 u22 22) u50 50),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1495 u125 125),Z6162,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u121 Z2542 121),Z3835⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5421,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1706,Z6894,Z1706,Z1706⟩,(R u57 Z2940 57),Z4339⟩,⟨⟨Z958,(R Z5553 u50 50),Z958,Z958⟩,⟨(R Z1976 u118 118),(R Z7360 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3254,(R (R (R Z4931 u22 22) u50 50) u78 78)⟩,⟨⟨(R u121 Z1270 121),Z5753,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2310,Z3563,(R (R Z5045 u50 50) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5214 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1331,(R Z5796 u50 50),Z1331,Z1331⟩,(R Z2396 u78 78),Z3616⟩,⟨⟨(R u65 Z428 65),(R Z5334 u50 50),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1579 u15 15),Z6646,(R Z1579 u15 15),(R Z1579 u15 15)⟩,Z2651,(R Z4059 u78 78)⟩,⟨⟨(R u12 Z777 12),(R Z5459 u38 38),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1763,Z7038,Z1763,Z1763⟩,Z3018,Z4443⟩,⟨⟨(R u84 Z1016 84),Z5609,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u121 Z2117 121),Z7454,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3337,(R (R Z4960 u50 50) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5245 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1372,Z5831,Z1372,Z1372⟩,Z2439,Z3689⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R Z5371 u38 38),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6762,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u100 Z2695 100),(R Z4195 u22 22)⟩,⟨⟨(R u65 Z856 65),(R Z5482 u50 50),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z7079,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R u121 Z3056 121),Z4583⟩,⟨⟨Z1107,Z5636,Z1107,Z1107⟩,⟨Z2187,(R Z7588 u28 28),Z2187,Z2187⟩,Z3386,(R Z4986 u78 78)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z5279 u22 22) u50 50),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1431 84),Z6022,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u108 Z2493 108),Z3756⟩,⟨⟨Z609,Z5392,Z609,Z609⟩,⟨Z1659,Z6854,Z1659,Z1659⟩,(R u56 Z2830 56),Z4275⟩,⟨⟨Z908,Z5516,Z908,Z908⟩,⟨(R u117 Z1903 117),Z7200,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u126 Z3206 126),Z4671⟩,⟨⟨(R u7 Z1148 7),(R (R Z5719 u38 38) u50 50),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z7746 u28 28),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,Z3491,(R Z5027 u78 78)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5313,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1530 126),(R Z6362 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u121 (R u117 Z2550 117) 121),Z3859⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5426,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u100 Z1739 100),Z6899,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4363⟩,⟨⟨(R u84 Z999 84),Z5564,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1990 7),(R Z7413 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3259 u125 125),(R Z4939 u78 78)⟩,⟨⟨(R u121 Z1277 121),(R Z5762 u50 50),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2320 u46 46) u61 61),Z3570,(R Z5056 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5221 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1339,(R Z5805 u50 50),Z1339,Z1339⟩,Z2404,Z3632⟩,⟨⟨Z447,Z5342,Z447,Z447⟩,⟨(R u79 Z1585 79),Z6702,(R u79 Z1585 79),(R u79 Z1585 79)⟩,Z2657,(R (R Z4079 u38 38) u78 78)⟩,⟨⟨(R u1 Z814 1),Z5465,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1788 u36 36),Z7051,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 Z3022 57),(R Z4515 u38 38)⟩,⟨⟨(R u84 Z1020 84),Z5615,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u121 Z2125 121),Z7465,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3352,(R Z4969 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5261 u22 22) u38 38),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1379,(R Z5842 u50 50),Z1379,Z1379⟩,(R Z2448 u103 103),Z3710⟩,⟨⟨(R u79 Z531 79),Z5375,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1641,Z6784,Z1641,Z1641⟩,(R u100 (R u84 Z2702 84) 100),(R Z4215 u22 22)⟩,⟨⟨(R u84 Z891 84),Z5492,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1856 100),Z7112,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u121 Z3060 121),(R Z4599 u50 50)⟩,⟨⟨(R Z1124 u118 118),(R Z5642 u50 50),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2212 u44 44),(R Z7592 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3425,(R (R Z5005 u38 38) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5285 u22 22),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1447,Z6114,Z1447,Z1447⟩,(R u108 Z2499 108),Z3762⟩,⟨⟨(R u79 Z638 79),Z5401,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u1 Z1672 1),Z6886,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u56 (R u54 Z2881 54) 56),Z4295⟩,⟨⟨(R Z938 u20 20),(R (R Z5536 u38 38) u50 50),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1954,(R Z7248 u28 28),Z1954,Z1954⟩,Z3231,Z4703⟩,⟨⟨(R u84 Z1219 84),(R Z5727 u38 38),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z7753 u28 28),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3503,(R Z5031 u78 78)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5318,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1541 126),Z6442,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2608 u118 118),Z3863⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5433,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1744,(R Z6922 u28 28),Z1744,Z1744⟩,(R u121 Z2953 121),Z4383⟩,⟨⟨(R u84 Z1003 84),(R Z5575 u50 50),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1997 7),Z7421,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3293 126),(R Z4944 u78 78)⟩,⟨⟨Z1288,(R Z5768 u50 50),Z1288,Z1288⟩,Z2332,Z3579,(R Z5198 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5206 u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5781,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R Z2347 u125 125),Z3596⟩,⟨⟨(R u1 Z392 1),Z5325,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1555,(R Z6542 u28 28),Z1555,Z1555⟩,Z2619,Z3880⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5438,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u100 Z1752 100),(R Z6936 u28 28),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u121 Z2962 121),Z4415⟩,⟨⟨(R u84 Z1008 84),(R Z5598 u38 38),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2083,(R Z7444 u28 28),Z2083,Z2083⟩,(R Z3315 u120 120),(R Z4951 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5229 u22 22) u50 50),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1362 u28 28),Z5818,(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2415,Z3644⟩,⟨⟨Z459,Z5350,Z459,Z459⟩,⟨(R u79 Z1598 79),(R Z6738 u28 28),(R u79 Z1598 79),(R u79 Z1598 79)⟩,Z2662,(R Z4093 u78 78)⟩,⟨⟨(R u1 Z827 1),Z5473,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1799 100),Z7071,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u57 Z3033 57),(R Z4535 u38 38)⟩,⟨⟨(R (R Z1046 u22 22) u53 53),Z5624,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7486,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3373,(R Z4977 u78 78)⟩⟩,⟨⟨⟨Z87,(R Z5269 u22 22),Z87,Z87⟩,⟨Z1392,(R Z5862 u50 50),Z1392,Z1392⟩,(R (R Z2478 u46 46) u64 64),Z3719⟩,⟨⟨(R u12 Z551 12),Z5382,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1652,(R Z6808 u28 28),Z1652,Z1652⟩,(R u117 Z2761 117),(R Z4235 u22 22)⟩,⟨⟨(R u84 Z901 84),Z5501,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z7136 u28 28),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4627 u50 50)⟩,⟨⟨(R u7 Z1132 7),(R Z5709 u38 38),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2220 108),(R Z7694 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3443,(R Z5014 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R (R Z5292 u22 22) u50 50),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6142,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u121 Z2535 121),Z3823⟩,⟨⟨Z654,Z5410,Z654,Z654⟩,⟨(R u65 Z1701 65),(R Z6891 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u56 (R u54 Z2891 54) 56),(R Z4327 u38 38)⟩,⟨⟨(R u84 Z945 84),Z5549,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1973 u118 118),(R Z7297 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3243,(R (R Z4927 u22 22) u78 78)⟩,⟨⟨(R u57 Z1248 57),(R (R Z5741 u38 38) u50 50),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u108 (R Z2291 u76 76) 108),Z3545,(R Z5040 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5211 u22 22) u38 38),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1322,Z5791,Z1322,Z1322⟩,(R u126 Z2386 126),Z3613⟩,⟨⟨(R u65 Z421 65),Z5330,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1566,Z6594,Z1566,Z1566⟩,Z2632,Z3885⟩,⟨⟨(R u12 Z771 12),(R Z5455 u38 38),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1756,(R Z6961 u28 28),Z1756,Z1756⟩,(R u126 (R u121 Z2996 121) 126),Z4435⟩,⟨⟨(R u84 Z1013 84),(R Z5606 u38 38),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u57 Z2095 57),(R Z7450 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3326,(R Z4957 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5239 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1366 u28 28),(R Z5826 u50 50),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u79 Z2431 79),Z3651⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z5365 u38 38),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6754 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2666,(R Z4115 u78 78)⟩,⟨⟨(R u65 Z847 65),Z5479,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z7075,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u121 Z3047 121),Z4559⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5630,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u108 Z2166 108),(R Z7529 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3382,(R Z4983 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5276 u22 22),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1425 84),(R Z5990 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u108 Z2486 108),Z3737⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z5389,(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨Z1656,(R Z6845 u28 28),Z1656,Z1656⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z4259⟩,⟨⟨(R u84 Z905 84),Z5512,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1894 u38 38) u53 53),Z7195,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u126 Z3202 126),(R Z4651 u50 50)⟩,⟨⟨(R u7 Z1141 7),(R Z5715 u38 38),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2225 108),Z7724,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3454,(R Z5021 u78 78)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z5302 u22 22) u50 50),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1496 u125 125),Z6166,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u121 (R u117 Z2544 117) 121),Z3837⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5422,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1712,Z6895,Z1712,Z1712⟩,(R u57 Z2941 57),Z4343⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5557,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u7 Z1981 7),Z7404,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3255,(R (R Z4935 u22 22) u78 78)⟩,⟨⟨(R u121 Z1271 121),(R Z5755 u50 50),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2316 u46 46) u61 61),Z3564,(R (R Z5046 u50 50) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5215 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1336,Z5800,Z1336,Z1336⟩,Z2401,Z3618⟩,⟨⟨(R u65 Z430 65),Z5338,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1580,Z6662,Z1580,Z1580⟩,Z2652,(R Z4063 u78 78)⟩,⟨⟨Z778,(R Z5462 u38 38),Z778,Z778⟩,⟨Z1765,Z7042,Z1765,Z1765⟩,(R u57 Z3019 57),(R Z4447 u50 50)⟩,⟨⟨(R u84 Z1017 84),Z5610,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u121 Z2119 121),Z7456,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3339,(R Z4964 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5246 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1373,Z5837,Z1373,Z1373⟩,(R u79 Z2440 79),Z3690⟩,⟨⟨Z493,(R Z5372 u38 38),Z493,Z493⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6780,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u84 Z2696 84),(R Z4199 u22 22)⟩,⟨⟨Z859,Z5486,Z859,Z859⟩,⟨(R u108 (R u100 Z1852 100) 108),Z7080,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R u121 Z3057 121),Z4587⟩,⟨⟨Z1108,Z5637,Z1108,Z1108⟩,⟨Z2189,(R Z7589 u28 28),Z2189,Z2189⟩,Z3388,(R Z4989 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5280 u22 22),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1435 84),Z6094,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2495,Z3758⟩,⟨⟨(R Z621 u15 15),Z5395,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u1 Z1663 1),Z6866,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2862 117),Z4279⟩,⟨⟨Z909,Z5519,Z909,Z909⟩,⟨(R u117 Z1905 117),(R Z7217 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u126 Z3209 126),(R Z4675 u50 50)⟩,⟨⟨(R u7 Z1149 7),(R Z5724 u38 38),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2271 108),(R Z7749 u28 28),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3498,(R Z5028 u78 78)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5314,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 Z1533 126),Z6370,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u121 (R u117 Z2551 117) 121),Z3860⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5429,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u100 Z1740 100),Z6900,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u121 Z2949 121),Z4367⟩,⟨⟨(R u84 Z1000 84),(R Z5566 u50 50),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1992 7),Z7415,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3260 u125 125),(R (R Z4941 u38 38) u78 78)⟩,⟨⟨(R u121 Z1279 121),Z5763,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2321 u61 61),Z3572,(R Z5193 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5222 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1340,(R Z5806 u50 50),Z1340,Z1340⟩,Z2407,Z3633⟩,⟨⟨(R u12 Z452 12),Z5344,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1586,Z6710,Z1586,Z1586⟩,Z2658,(R Z4083 u78 78)⟩,⟨⟨(R u1 Z817 1),Z5466,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1789 u36 36),Z7053,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u57 Z3029 57),(R Z4519 u38 38)⟩,⟨⟨(R u84 Z1021 84),Z5616,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u121 Z2126 121),Z7471,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3353,(R Z4970 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5262 u22 22) u38 38) u50 50),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1388,Z5845,Z1388,Z1388⟩,Z2454,Z3713⟩,⟨⟨(R u79 Z538 79),(R Z5376 u50 50),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1643,Z6786,Z1643,Z1643⟩,(R u84 Z2707 84),(R Z4219 u22 22)⟩,⟨⟨(R u84 Z892 84),Z5493,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z7128 u28 28),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,Z3069,Z4603⟩,⟨⟨(R Z1125 u118 118),Z5645,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2213 u44 44),(R Z7594 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3427,(R (R (R Z5006 u38 38) u50 50) u78 78)⟩⟩,⟨⟨⟨Z247,(R (R Z5286 u22 22) u50 50),Z247,Z247⟩,⟨Z1461,Z6118,Z1461,Z1461⟩,Z2500,Z3763⟩,⟨⟨(R u79 Z641 79),Z5402,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u65 Z1689 65),Z6887,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u56 (R u54 Z2882 54) 56),Z4307⟩,⟨⟨(R Z940 u20 20),(R Z5540 u38 38),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1957,(R Z7252 u28 28),Z1957,Z1957⟩,(R (R Z3232 u61 61) u64 64),Z4707⟩,⟨⟨(R (R (R Z1232 u72 72) u87 87) u120 120),(R Z5730 u38 38),(R (R (R Z1232 u72 72) u87 87) u120 120),(R (R (R Z1232 u72 72) u87 87) u120 120)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z7761 u28 28),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3505,(R Z5034 u78 78)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5319,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 Z1544 126),(R Z6494 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2610,Z3864⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5434,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1746,Z6925,Z1746,Z1746⟩,(R u121 Z2955 121),Z4387⟩,⟨⟨(R u84 Z1004 84),(R Z5576 u50 50),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2030,Z7432,Z2030,Z2030⟩,(R u126 Z3294 126),(R Z4945 u78 78)⟩,⟨⟨Z1296,Z5773,Z1296,Z1296⟩,(R Z2342 u125 125),Z3589,(R Z5199 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5207 u22 22),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1317,Z5788,Z1317,Z1317⟩,(R u126 Z2377 126),Z3608⟩,⟨⟨(R u1 Z398 1),Z5326,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1557,(R Z6550 u28 28),Z1557,Z1557⟩,Z2620,Z3881⟩,⟨⟨(R u79 Z754 79),Z5441,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1753 100),Z6939,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u121 Z2963 121),Z4419⟩,⟨⟨(R u84 Z1009 84),(R Z5601 u38 38),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u57 Z2086 57),(R Z7445 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3317,(R Z4952 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5233 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1363 u28 28),Z5821,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2418,Z3645⟩,⟨⟨Z476,Z5351,Z476,Z476⟩,⟨(R Z1601 u87 87),Z6743,(R Z1601 u87 87),(R Z1601 u87 87)⟩,Z2663,(R Z4095 u78 78)⟩,⟨⟨(R u65 Z840 65),Z5474,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,(R Z7072 u28 28),Z1805,Z1805⟩,(R u57 Z3034 57),(R Z4547 u38 38)⟩,⟨⟨(R u117 Z1056 117),Z5625,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7488,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3375,(R Z4978 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5270 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1393,Z5868,Z1393,Z1393⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3722⟩,⟨⟨(R u12 Z557 12),Z5383,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1653,Z6827,Z1653,Z1653⟩,(R u117 Z2764 117),(R Z4247 u22 22)⟩,⟨⟨(R u84 Z902 84),Z5502,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z7191,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4631⟩,⟨⟨(R u7 Z1135 7),(R Z5710 u38 38),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2222 108),(R Z7695 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3446,(R (R Z5015 u50 50) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R Z5296 u22 22),(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨(R Z1473 u61 61),Z6150,(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u121 (R u117 Z2538 117) 121),Z3830⟩,⟨⟨(R Z673 u30 30),Z5417,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1703 65),Z6892,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u56 (R u54 Z2894 54) 56),Z4331⟩,⟨⟨(R u84 Z947 84),Z5550,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1974 u118 118),Z7304,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3244,(R (R Z4929 u22 22) u78 78)⟩,⟨⟨(R u121 Z1265 121),(R (R Z5742 u38 38) u50 50),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2295,Z3547,(R Z5041 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5212 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1326,Z5794,Z1326,Z1326⟩,(R u126 Z2388 126),Z3614⟩,⟨⟨(R u65 Z422 65),Z5332,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1571,Z6622,Z1571,Z1571⟩,Z2635,Z3886⟩,⟨⟨Z774,(R Z5457 u38 38),Z774,Z774⟩,⟨Z1757,(R Z6995 u28 28),Z1757,Z1757⟩,(R u126 (R u121 Z2997 121) 126),Z4439⟩,⟨⟨(R u84 Z1014 84),(R Z5607 u38 38),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u121 Z2112 121),(R Z7451 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3328,(R Z4958 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5240 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1369,(R Z5827 u50 50),Z1369,Z1369⟩,Z2433,Z3661⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R Z5366 u38 38),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6757,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u56 Z2671 56),(R Z4119 u78 78)⟩,⟨⟨(R u65 Z849 65),Z5480,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1847 100),Z7076,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u121 Z3048 121),(R Z4567 u50 50)⟩,⟨⟨Z1103,(R Z5632 u50 50),Z1103,Z1103⟩,⟨(R u108 Z2175 108),(R Z7568 u28 28),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3384,(R Z4984 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z5277 u22 22),Z141,Z141⟩,⟨Z1427,Z5998,Z1427,Z1427⟩,Z2489,Z3739⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z5390,(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z1657,(R Z6846 u28 28),Z1657,Z1657⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z4263⟩,⟨⟨(R u84 Z906 84),Z5513,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1897 u53 53),Z7197,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u126 Z3203 126),Z4655⟩,⟨⟨(R u7 Z1143 7),(R Z5716 u38 38),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2241,(R Z7739 u28 28),Z2241,Z2241⟩,Z3456,(R Z5022 u78 78)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5305 u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1497 u125 125),Z6226,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u121 Z2547 121),Z3854⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5424,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6896,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u57 Z2946 57),(R Z4347 u50 50)⟩,⟨⟨(R u84 Z997 84),Z5558,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1984 7),Z7408,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3257,(R Z4937 u78 78)⟩,⟨⟨(R u121 Z1274 121),Z5759,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2318 u46 46) u61 61),Z3566,(R Z5049 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5216 u22 22) u50 50),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1337,Z5801,Z1337,Z1337⟩,Z2402,Z3619⟩,⟨⟨Z436,Z5339,Z436,Z436⟩,⟨(R u79 Z1582 79),Z6666,(R u79 Z1582 79),(R u79 Z1582 79)⟩,Z2655,(R Z4067 u78 78)⟩,⟨⟨(R u79 Z794 79),(R Z5463 u38 38),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1782,(R Z7043 u28 28),Z1782,Z1782⟩,(R u57 Z3020 57),Z4451⟩,⟨⟨(R u84 Z1018 84),(R Z5611 u50 50),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u121 Z2121 121),Z7458,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3341,(R Z4965 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5258 u22 22) u38 38),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1375,(R Z5838 u50 50),Z1375,Z1375⟩,(R u79 Z2443 79),Z3707⟩,⟨⟨(R u12 Z503 12),Z5373,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1634,Z6782,Z1634,Z1634⟩,(R u100 Z2700 100),(R Z4203 u22 22)⟩,⟨⟨Z864,Z5487,Z864,Z864⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z7097 u28 28),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R u121 Z3058 121),Z4591⟩,⟨⟨Z1114,(R Z5638 u50 50),Z1114,Z1114⟩,⟨Z2207,(R Z7590 u28 28),Z2207,Z2207⟩,Z3390,(R Z4990 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5283 u22 22),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1438 84),Z6102,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u108 Z2497 108),Z3759⟩,⟨⟨(R Z623 u15 15),Z5396,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u1 Z1666 1),Z6884,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2876 u87 87) u103 103) u120 120),Z4283⟩,⟨⟨Z915,Z5520,Z915,Z915⟩,⟨(R u117 Z1914 117),Z7236,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z4687 u50 50)⟩,⟨⟨Z1182,(R Z5725 u38 38),Z1182,Z1182⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z7751 u28 28),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3500,(R Z5029 u78 78)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5316 u38 38),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u126 Z1535 126),Z6394,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2590,Z3861⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5430,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u100 Z1741 100),Z6919,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u121 Z2951 121),Z4371⟩,⟨⟨(R u84 Z1001 84),Z5570,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1995 7),Z7416,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3263 u125 125),(R Z4942 u78 78)⟩,⟨⟨(R u121 Z1280 121),Z5766,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2323,Z3574,(R Z5195 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5224 u22 22) u38 38),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1341,Z5809,Z1341,Z1341⟩,Z2409,Z3635⟩,⟨⟨(R u12 Z453 12),Z5345,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u79 Z1589 79),Z6713,(R u79 Z1589 79),(R u79 Z1589 79)⟩,Z2659,(R Z4087 u78 78)⟩,⟨⟨(R u1 Z821 1),(R Z5467 u50 50),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1790 u36 36),(R Z7058 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u57 Z3030 57),(R Z4523 u38 38)⟩,⟨⟨(R u84 Z1022 84),Z5617,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u121 Z2128 121),Z7472,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3357,(R Z4971 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5263 u22 22) u38 38),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1389,Z5852,Z1389,Z1389⟩,Z2463,Z3715⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5377,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1646,Z6788,Z1646,Z1646⟩,(R u100 (R u84 Z2708 84) 100),(R Z4223 u22 22)⟩,⟨⟨(R u84 Z894 84),(R Z5494 u50 50),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z7132 u28 28),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,Z3071,Z4615⟩,⟨⟨(R Z1126 u118 118),Z5646,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u108 Z2216 108),(R Z7595 u28 28),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3433,(R (R Z5010 u38 38) u78 78)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5287 u22 22),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6126,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2504,Z3764⟩,⟨⟨Z644,(R Z5403 u50 50),Z644,Z644⟩,⟨(R u65 Z1692 65),Z6888,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u56 Z2885 56),Z4311⟩,⟨⟨(R Z941 u20 20),Z5543,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1963,(R Z7254 u28 28),Z1963,Z1963⟩,(R (R Z3233 u61 61) u64 64),Z4731⟩,⟨⟨Z1235,(R (R Z5732 u38 38) u50 50),Z1235,Z1235⟩,⟨(R u108 Z2280 108),(R Z7766 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3519,(R Z5035 u78 78)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5320,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1547 u78 78),Z6522,(R Z1547 u78 78),(R Z1547 u78 78)⟩,(R Z2611 u118 118),Z3866⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5435,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u100 Z1749 100),Z6926,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u121 Z2956 121),Z4391⟩,⟨⟨(R u84 Z1005 84),Z5579,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z7434 u28 28),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u126 Z3302 126),(R (R Z4946 u50 50) u78 78)⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5774 u50 50),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R Z2344 u125 125),Z3591,(R Z5200 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5208 u22 22),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1319,Z5789,Z1319,Z1319⟩,(R u126 Z2380 126),Z3609⟩,⟨⟨(R u65 Z415 65),Z5327,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1560,(R Z6562 u28 28),Z1560,Z1560⟩,Z2623,Z3882⟩,⟨⟨Z758,Z5442,Z758,Z758⟩,⟨(R u100 Z1754 100),Z6943,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R (R u121 Z2964 121) u125 125),(R Z4427 u38 38)⟩,⟨⟨(R u84 Z1010 84),(R (R Z5602 u38 38) u50 50),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u57 Z2089 57),(R Z7446 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3318,(R Z4953 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5234 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1364 u28 28),Z5822,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2428,Z3647⟩,⟨⟨Z486,(R Z5363 u38 38),Z486,Z486⟩,⟨Z1606,Z6746,Z1606,Z1606⟩,Z2664,(R (R Z4099 u50 50) u78 78)⟩,⟨⟨(R u65 Z843 65),(R Z5475 u50 50),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1817 u67 67) u103 103),Z7073,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u121 Z3045 121),(R Z4551 u38 38)⟩,⟨⟨(R u117 Z1058 117),(R Z5626 u50 50),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7491 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3378,(R Z4981 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5271 u22 22) u50 50),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1421,Z5958,Z1421,Z1421⟩,Z2484,Z3733⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R Z5384 u50 50),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z1654,(R Z6839 u28 28),Z1654,Z1654⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z4251 u22 22)⟩,⟨⟨(R u84 Z903 84),Z5508,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1867 100),(R Z7192 u28 28),(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z3119,Z4643⟩,⟨⟨(R u7 Z1137 7),(R (R Z5711 u38 38) u50 50),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2223 108),(R Z7696 u28 28),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3451,(R Z5019 u78 78)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z5298 u22 22) u50 50),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1487,Z6158,Z1487,Z1487⟩,(R u121 Z2541 121),Z3833⟩,⟨⟨(R Z674 u46 46),Z5418,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u65 Z1704 65),Z6893,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u56 Z2897 56),Z4335⟩,⟨⟨(R u84 Z952 84),Z5551,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1975 u118 118),(R Z7322 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3245,(R (R Z4930 u22 22) u78 78)⟩,⟨⟨(R u121 Z1268 121),(R Z5745 u38 38),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2308,Z3550,(R (R Z5042 u50 50) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5213 u22 22),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1328,Z5795,Z1328,Z1328⟩,(R u126 Z2391 126),Z3615⟩,⟨⟨(R u65 Z427 65),Z5333,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1574 u15 15),Z6642,(R Z1574 u15 15),(R Z1574 u15 15)⟩,Z2637,(R (R Z4055 u22 22) u78 78)⟩,⟨⟨(R u12 Z776 12),(R (R Z5458 u38 38) u50 50),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1758,(R Z6999 u28 28),Z1758,Z1758⟩,(R u126 (R u121 Z2998 121) 126),Z4441⟩,⟨⟨(R u84 Z1015 84),Z5608,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u121 Z2115 121),(R Z7452 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3333,(R Z4959 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5241 u22 22) u50 50),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1370,Z5830,Z1370,Z1370⟩,(R u79 Z2437 79),Z3663⟩,⟨⟨(R Z490 u76 76),(R (R Z5367 u38 38) u50 50),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6759,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2694,(R Z4191 u22 22)⟩,⟨⟨(R u65 Z854 65),Z5481,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1848 100),Z7077,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u121 Z3055 121),Z4571⟩,⟨⟨Z1105,Z5633,Z1105,Z1105⟩,⟨(R u108 Z2177 108),(R Z7578 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3385,(R (R Z4985 u50 50) u78 78)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5278 u22 22),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1429 84),Z6018,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u108 Z2491 108),Z3741⟩,⟨⟨Z599,(R Z5391 u50 50),Z599,Z599⟩,⟨Z1658,Z6851,Z1658,Z1658⟩,Z2825,(R Z4271 u38 38)⟩,⟨⟨Z907,(R Z5515 u50 50),Z907,Z907⟩,⟨Z1902,Z7199,Z1902,Z1902⟩,(R u126 Z3205 126),Z4667⟩,⟨⟨(R u7 Z1146 7),(R Z5718 u38 38),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2269 108),(R Z7743 u28 28),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3458,(R (R Z5023 u50 50) u78 78)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5312 u22 22),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1498 u125 125),Z6342,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u121 Z2548 121),Z3858⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5425 u50 50),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1735 u36 36) u38 38) u50 50),Z6898,(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R (R Z1735 u36 36) u38 38) u50 50)⟩,(R u57 Z2947 57),Z4351⟩,⟨⟨(R u84 Z998 84),(R Z5560 u50 50),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1986 7),Z7409,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z3258 u125 125),(R Z4938 u78 78)⟩,⟨⟨(R u121 Z1276 121),Z5760,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2319 u46 46) u61 61),Z3569,(R Z5050 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5220 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1338,(R Z5802 u50 50),Z1338,Z1338⟩,Z2403,Z3620⟩,⟨⟨Z440,(R Z5341 u38 38),Z440,Z440⟩,⟨Z1583,Z6682,Z1583,Z1583⟩,Z2656,(R Z4071 u78 78)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u78 78),Z5464,(R (R (R Z810 u72 72) u76 76) u78 78),(R (R (R Z810 u72 72) u76 76) u78 78)⟩,⟨(R Z1787 u36 36),Z7048,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u57 Z3021 57),Z4467⟩,⟨⟨(R u84 Z1019 84),Z5612,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u121 Z2123 121),Z7459,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3351,(R Z4966 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5259 u22 22) u38 38),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1376,(R Z5841 u50 50),Z1376,Z1376⟩,(R u79 Z2446 79),Z3708⟩,⟨⟨(R Z519 u15 15),Z5374,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1640,(R Z6783 u28 28),Z1640,Z1640⟩,(R u84 Z2701 84),(R (R Z4211 u22 22) u38 38)⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z5488 u50 50),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z7108 u28 28),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R u121 Z3059 121),Z4595⟩,⟨⟨Z1116,(R Z5641 u50 50),Z1116,Z1116⟩,⟨(R Z2210 u44 44),(R Z7591 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3422,(R (R Z5002 u38 38) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5284 u22 22),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1443 u76 76),Z6110,(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R u108 Z2498 108),Z3760⟩,⟨⟨(R u79 Z637 79),(R Z5397 u50 50),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u1 Z1669 1),Z6885,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R u56 (R u54 Z2879 54) 56),(R Z4291 u50 50)⟩,⟨⟨Z917,(R Z5535 u38 38),Z917,Z917⟩,⟨(R (R Z1919 u69 69) u103 103),Z7243,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,Z3211,(R Z4691 u50 50)⟩,⟨⟨(R (R Z1203 u20 20) u22 22),(R (R Z5726 u38 38) u50 50),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u108 Z2274 108),(R Z7752 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3501,(R (R Z5030 u50 50) u78 78)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5317,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1539 126),(R Z6410 u28 28),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R Z2607 u118 118),Z3862⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5432 u38 38),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1743,Z6920,Z1743,Z1743⟩,(R u121 Z2952 121),(R Z4379 u38 38)⟩,⟨⟨(R u84 Z1002 84),(R Z5572 u50 50),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1996 7),Z7420,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3291 126),(R Z4943 u78 78)⟩,⟨⟨Z1282,Z5767,Z1282,Z1282⟩,Z2325,Z3575,(R (R Z5197 u22 22) u38 38)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5225 u22 22),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1358,Z5816,Z1358,Z1358⟩,Z2412,Z3641⟩,⟨⟨(R u12 Z456 12),(R Z5346 u50 50),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u79 Z1591 79),Z6733,(R u79 Z1591 79),(R u79 Z1591 79)⟩,Z2660,(R Z4089 u78 78)⟩,⟨⟨(R u1 Z823 1),Z5471,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1793 100),Z7069,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u57 Z3031 57),(R Z4527 u38 38)⟩,⟨⟨Z1023,(R Z5619 u50 50),Z1023,Z1023⟩,⟨Z2131,Z7476,Z2131,Z2131⟩,Z3359,(R Z4972 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5266 u22 22) u38 38),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1390,(R Z5855 u50 50),Z1390,Z1390⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3716⟩,⟨⟨(R u12 Z547 12),Z5380,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1649,Z6790,Z1649,Z1649⟩,(R u100 (R u84 Z2712 84) 100),(R Z4227 u22 22)⟩,⟨⟨Z895,(R Z5497 u50 50),Z895,Z895⟩,⟨(R u100 Z1860 100),(R Z7134 u28 28),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z4619⟩,⟨⟨(R Z1127 u118 118),Z5652,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 Z2217 108),(R Z7596 u28 28),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3437,(R (R Z5011 u38 38) u78 78)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z5290 u22 22),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6130 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2507,Z3784⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z5406 u50 50),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R u65 Z1698 65),Z6889,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u56 Z2888 56),Z4315⟩,⟨⟨(R Z942 u20 20),Z5544,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1965,(R Z7255 u28 28),Z1965,Z1965⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4921 u22 22) u78 78)⟩,⟨⟨(R u57 Z1239 57),(R Z5737 u38 38),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z7767 u28 28),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3521,(R (R Z5036 u50 50) u78 78)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z5321 u50 50),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1553,Z6526,Z1553,Z1553⟩,(R Z2612 u118 118),Z3868⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5436,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u100 Z1750 100),Z6931,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u121 Z2957 121),(R Z4399 u50 50)⟩,⟨⟨(R u84 Z1006 84),Z5580,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u100 Z2067 100),Z7435,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u126 Z3303 126),(R Z4947 u78 78)⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5777 u50 50),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R Z2345 u125 125),Z3593,(R Z5201 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24572 ok24572)
