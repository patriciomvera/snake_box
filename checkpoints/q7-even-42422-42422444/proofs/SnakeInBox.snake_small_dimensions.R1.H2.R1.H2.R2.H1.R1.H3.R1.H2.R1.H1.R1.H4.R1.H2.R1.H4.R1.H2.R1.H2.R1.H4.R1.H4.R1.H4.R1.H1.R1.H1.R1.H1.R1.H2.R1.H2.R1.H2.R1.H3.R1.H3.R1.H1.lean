import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s28941 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 57349) (lf 57349)) (node (lf 53330676293657) (lf 126458065109076) (lf 53330676293657) (lf 53330676293657)) (node (lf 1630279) (lf 828753601236353050) (lf 1630279) (lf 1630279)) (lf 130857387704518)) (node (node (lf 79791760605864921497911300) (lf 15704612970) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 101166210785318) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 7674737344151785357360) (lf 114912724082885) (lf 114912724082885)) (lf 974947)) (node (node (lf 1187857) (lf 1116998268757737496) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 7453232278088559411208) (lf 16040452263) (lf 16040452263)) (lf 1728659) (lf 3293453)) (node (node (lf 85232590831888008332066826) (lf 1117012562409111592) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 7305703363693911605260) (lf 35738356244535) (lf 35738356244535)) (lf 12913153249393756454942) (lf 3211591))) (node (node (node (lf 1335429) (lf 864776899690758172) (lf 1335429) (lf 1335429)) (node (lf 1008911880453062800) (lf 9150503894947532996662) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5436416071) (lf 6494001599448057430048) (lf 5436416071) (lf 5436416071)) (lf 8121000009)) (node (node (lf 1663115) (lf 1053954470104891403) (lf 1663115) (lf 1663115)) (node (lf 129205167022243) (lf 6272523563778688778248) (lf 129205167022243) (lf 129205167022243)) (lf 8707854109071898132620) (lf 8121147447)) (node (node (lf 11879456905) (lf 8264916049926136627228) (lf 11879456905) (lf 11879456905)) (node (lf 97318457409680) (lf 7674728314962298044424) (lf 97318457409680) (lf 97318457409680)) (lf 1826967) (lf 3162395)) (node (node (lf 18143888236557) (lf 9150503889449974857772) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695649) (lf 6051252713483388846100) (lf 141300197695649) (lf 141300197695649)) (lf 193520556818464) (lf 3244369))) (node (node (node (lf 2483101701) (lf 126453166161960) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 8634058121173113978952) (lf 1351717) (lf 1351717)) (node (lf 14027399305) (lf 8781397866791225835556) (lf 14027399305) (lf 14027399305)) (lf 131407411765419)) (node (node (lf 112711552966797) (lf 774704900767711256) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577771) (lf 6493929528659879837704) (lf 130304007577771) (lf 130304007577771)) (lf 14966989007) (lf 1810621)) (node (node (lf 14161207443) (lf 9150566931048665137180) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 7231790286609372577804) (lf 101717107957911) (lf 101717107957911)) (lf 136354475966664) (lf 3162407)) (node (node (lf 103914654638221) (lf 112162668904506) (lf 103914654638221) (lf 103914654638221)) (node (lf 15235342531) (lf 828759098391920660) (lf 15235342531) (lf 15235342531)) (lf 1859683) (lf 3277151))) (node (node (node (lf 13221666949) (lf 13422911560) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 9150621013826612281444) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314768067) (lf 101166210334758) (lf 129207314768067) (lf 129207314768067)) (lf 7449960495)) (node (node (lf 81605370723245044590002182) (lf 11543085080) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 6125057697579801018376) (lf 1433647) (lf 1433647)) (lf 114912724066449) (lf 3252619)) (node (node (lf 1237015) (lf 15435874344) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 7674539165976971395084) (lf 34638576050203) (lf 34638576050203)) (lf 990912328639266970) (lf 3473723)) (node (node (lf 4228112411) (lf 116561655005256) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 828753600967917590) (lf 125907840311491) (lf 125907840311491)) (lf 130307497435301) (lf 3482023)))) (node (node (node (node (lf 548869) (lf 85771235328024) (lf 548869) (lf 548869)) (node (lf 87046201075363972919820304) (lf 125358956118106) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12027736542807803314182) (lf 828755800259641370) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1071983720075411622)) (node (node (lf 900799099506311300) (lf 16644137080) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90067113590792198824411146) (lf 909820591069544490) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849485) (lf 1071964475802632260) (lf 121509793849485) (lf 121509793849485)) (lf 2007219)) (node (node (lf 5435957261) (lf 1117004865827602456) (lf 5435957261) (lf 5435957261)) (node (lf 35737416622121) (lf 6494019600652427411464) (lf 35737416622121) (lf 35737416622121)) (lf 1531287650685304900) (lf 3244303)) (node (node (lf 102814874558611) (lf 1117019159478976552) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732417495893667069982) (lf 5682272796012252938260) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 15101321435) (lf 3342663))) (node (node (node (lf 1335431) (lf 94567328481320) (lf 1335431) (lf 1335431)) (node (lf 3422855203) (lf 8412697184591615311930) (lf 3422855203) (lf 3422855203)) (node (lf 44535120437257) (lf 936849888300892192) (lf 44535120437257) (lf 44535120437257)) (lf 991273)) (node (node (lf 81000833945388945089052676) (lf 1026940568519524363) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633913990596238000266) (lf 7453115184498247565320) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 5436465227) (lf 1007723)) (node (node (lf 14027202705) (lf 109961632350236) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 8781541966586139164680) (lf 3959873587) (lf 3959873587)) (lf 14161600663) (lf 3293467)) (node (node (lf 1279039888305635340) (lf 105565330604086) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1153027620096835744) (lf 828750302298767380) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 123710025212065) (lf 3391829))) (node (node (node (lf 4630618117) (lf 11543863340) (lf 4630618117) (lf 4630618117)) (node (lf 94569074278532) (lf 9150611991234194735176) (lf 94569074278532) (lf 94569074278532)) (node (lf 99739700883462732043010058) (lf 7305676355290286866468) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1071986469458493610)) (node (node (lf 7527046286980976582794) (lf 900805692213133336) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 5903651732698609958920) (lf 97318390243469) (lf 97318390243469)) (lf 16040714443) (lf 2097390)) (node (node (lf 1220629) (lf 918828887084204072) (lf 1220629) (lf 1220629)) (node (lf 101167352135830) (lf 8191020978444014092300) (lf 101167352135830) (lf 101167352135830)) (lf 50033349713947) (lf 3309863)) (node (node (lf 6936696433977169445004) (lf 125356808634426) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613893) (lf 7674728321559367811092) (lf 1613893) (lf 1613893)) (lf 15772459235) (lf 3408225))) (node (node (node (lf 188423) (lf 14227767307) (lf 188423) (lf 188423)) (node (lf 1035927981531652230) (lf 1103463281961631756) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634058123378647646346) (lf 936849888703545382) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16040943823)) (node (node (lf 1433745) (lf 12482723864) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 738665109840494600) (lf 7449485359) (lf 7449485359)) (lf 941365585509941392) (lf 3416479)) (node (node (lf 10256632915856606773254) (lf 954868679756480552) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 103366643826858) (lf 828750301761896460) (lf 103366643826858) (lf 103366643826858)) (lf 14832853197) (lf 3309887)) (node (node (lf 6375858207) (lf 126457259802696) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853765) (lf 7674728322658879438870) (lf 117111478853765) (lf 117111478853765)) (lf 9003074083391570215076) (lf 3408249)))) (node (node (node (node (lf 548875) (lf 112155286503435) (lf 548875) (lf 548875)) (node (lf 106113677893777) (lf 125359358771296) (lf 106113677893777) (lf 106113677893777)) (node (lf 15503794375) (lf 7453277323980437848090) (lf 15503794375) (lf 15503794375)) (lf 843849)) (node (node (lf 1138699) (lf 1116994971498381370) (lf 1138699) (lf 1138699)) (node (lf 102816082665643) (lf 114361558278224) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724033677) (lf 999913478834339920) (lf 114912724033677) (lf 114912724033677)) (lf 134155586912434)) (node (node (lf 3288604689) (lf 10469310492) (lf 3288604689) (lf 3288604689)) (node (lf 3288703017) (lf 7674638242969750470664) (lf 3288703017) (lf 3288703017)) (lf 14832804037) (lf 3195157)) (node (node (lf 120409073868947) (lf 112161729380396) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028272) (lf 7674521155976508391444) (lf 175926223028272) (lf 175926223028272)) (lf 14967070927) (lf 3260747))) (node (node (node (lf 1597579) (lf 100059182333963) (lf 1597579) (lf 1597579)) (node (lf 12013838499) (lf 9150503900445091135552) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 7674737335355692335136) (lf 13490512069) (lf 13490512069)) (lf 13355992209000575549514)) (node (node (lf 95117487743109) (lf 1053965465221333003) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055131661) (lf 6124985639985762959368) (lf 26941055131661) (lf 26941055131661)) (lf 5302214727) (lf 2105589)) (node (node (lf 1812111379) (lf 126454307012636) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 5682263784414951669772) (lf 12550824099) (lf 12550824099)) (lf 1745097) (lf 3440925)) (node (node (lf 86322065875085) (lf 119858981978166) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 7674566191972782178324) (lf 5033730115) (lf 5033730115)) (lf 123710025113761) (lf 3359067))) (node (node (node (lf 9463472261) (lf 1035922481624170540) (lf 9463472261) (lf 9463472261)) (node (lf 125355869642884) (lf 9150611993433217990732) (lf 125355869642884) (lf 125355869642884)) (node (lf 120410416455883) (lf 7453277329477995986980) (lf 120410416455883) (lf 120410416455883)) (lf 15906726093)) (node (node (lf 385041) (lf 327704) (lf 385041) (lf 385041)) (node (lf 103915460010125) (lf 7674539163777948139528) (lf 103915460010125) (lf 103915460010125)) (lf 1712209) (lf 2105593)) (node (node (lf 117108525670547) (lf 12482723880) (lf 117108525670547) (lf 117108525670547)) (node (lf 136902151184567) (lf 7453160222693544607756) (lf 136902151184567) (lf 136902151184567)) (lf 12765696388194831515674) (lf 3244331)) (node (node (lf 8117414155484147122316) (lf 112163071557696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55531042086981) (lf 8191048005539336503318) (lf 55531042086981) (lf 55531042086981)) (lf 15504007363) (lf 3424613))) (node (node (node (lf 1237127) (lf 15033491552) (lf 1237127) (lf 1237127)) (node (lf 2751782949) (lf 720657312494387220) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921869) (lf 7674737338654227218470) (lf 44535388921869) (lf 44535388921869)) (lf 1076488969238724782)) (node (node (lf 1695883) (lf 14227767320) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 8191093033839028895752) (lf 4228243495) (lf 4228243495)) (lf 1728595) (lf 3227913)) (node (node (lf 18143619768341) (lf 1026930672914726952) (lf 18143619768341) (lf 18143619768341)) (node (lf 102816283967642) (lf 7674566187574735667212) (lf 102816283967642) (lf 102816283967642)) (lf 15101304989) (lf 3506497)) (node (node (lf 10671579287) (lf 119860458373196) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311429) (lf 6493974574551758274586) (lf 125907840311429) (lf 125907840311429)) (lf 7449927719) (lf 3506553)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774704907143184412) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008894837821505680) (lf 128658162139236) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1646665) (lf 7674737332057157451802) (lf 1646665) (lf 1646665)) (lf 6912811049)) (node (node (lf 614411) (lf 981894679258415176) (lf 614411) (lf 614411)) (node (lf 129205167038635) (lf 5682227753418909384712) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886822541) (lf 8781587036667273412678) (lf 130305886822541) (lf 130305886822541)) (lf 2040053)) (node (node (lf 10805715085) (lf 1035913683047612444) (lf 10805715085) (lf 10805715085)) (node (lf 106114751783085) (lf 936849886690279432) (lf 106114751783085) (lf 106114751783085)) (lf 1827027) (lf 3227927)) (node (node (lf 8043618171440365453450) (lf 128654404042796) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557171361) (lf 828747003763834900) (lf 106115557171361) (lf 106115557171361)) (lf 1826975) (lf 3457357))) (node (node (node (lf 7158066364012550996100) (lf 116557561364520) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 9150639008433912496192) (lf 15235080355) (lf 15235080355)) (node (lf 13490512009) (lf 828753601907441700) (lf 13490512009) (lf 13490512009)) (lf 131407546245291)) (node (node (lf 112711552868493) (lf 1117018061242564708) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351106279510458380) (lf 666607515802435592) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 7449731143) (lf 2007261)) (node (node (lf 12013707411) (lf 7379562406379015110684) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680295) (lf 6272559594774731063308) (lf 34638307680295) (lf 34638307680295)) (lf 2040009) (lf 3211553)) (node (node (lf 121506572230797) (lf 128655075131446) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161584323) (lf 6494001592850987663380) (lf 14161584323) (lf 14161584323)) (lf 17248821457) (lf 3490139))) (node (node (node (lf 10000375941) (lf 12885426187) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 8634103167064992415834) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314784459) (lf 7305676356389798494246) (lf 129207314784459) (lf 129207314784459)) (lf 15906480301)) (node (node (lf 647179) (lf 119852807553048) (lf 647179) (lf 647179)) (node (lf 8707655931444491223180) (lf 828750301493461000) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 6510223437) (lf 17248821441)) (node (node (lf 116558702747794) (lf 14227767336) (lf 116558702747794) (lf 116558702747794)) (node (lf 16644513974) (lf 6272586616372495335436) (lf 16644513974) (lf 16644513974)) (lf 120410684874907) (lf 3178801)) (node (node (lf 2214846487) (lf 125357211287616) (lf 2214846487) (lf 2214846487)) (node (lf 97926681115943860034904068) (lf 6272631657866327261206) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1876069) (lf 3539307))) (node (node (node (lf 22541666230281) (lf 15301959780) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786647049) (lf 792721503602212896) (lf 26940786647049) (lf 26940786647049)) (node (lf 12248998395249496195084) (lf 7305703380186586021930) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 663601)) (node (node (lf 1433759) (lf 15435874328) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 828753600028393480) (lf 11879702695) (lf 11879702695)) (lf 14295916739) (lf 3178765)) (node (node (lf 1269787) (lf 1008922871206674472) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 828753600296828940) (lf 12953559213) (lf 12953559213)) (lf 8265136760400524181660) (lf 3195205)) (node (node (lf 1318945) (lf 136353133035596) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 7674566195271317061658) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 131407143526599) (lf 3391869))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 90117) (lf 90117)) (node (lf 53330676293649) (lf 128657088397396) (lf 53330676293649) (lf 53330676293649)) (node (lf 56629748359235) (lf 7305658335394219212826) (lf 56629748359235) (lf 56629748359235)) (lf 130857387704486)) (node (node (lf 79791760605869319544422404) (lf 16643981319) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 32438747504683) (lf 134702523793446) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510062301387) (lf 891820490707484740) (lf 121510062301387) (lf 121510062301387)) (lf 974931)) (node (node (lf 1140957193) (lf 918844280247222296) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 7674593206973476683784) (lf 1450033) (lf 1450033)) (lf 14698569923) (lf 3326221)) (node (node (lf 85232590957989897410068490) (lf 1117015860944044072) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244511) (lf 882806691430170636) (lf 35738356244511) (lf 35738356244511)) (lf 1576312652513787934) (lf 3227975))) (node (node (node (lf 1597573) (lf 900805696709787676) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 8412670160794827784246) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 828753601639006240) (lf 44535120453641) (lf 44535120453641)) (lf 8120999977)) (node (node (lf 1155085) (lf 1117004867103031372) (lf 1155085) (lf 1155085)) (node (lf 6862972516324592599178) (lf 6493884492663606050824) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 8707854107422429315212) (lf 2039929)) (node (node (lf 14026940553) (lf 100066027552796) (lf 14026940553) (lf 14026940553)) (node (lf 864788446912544912) (lf 7453376393276635529224) (lf 864788446912544912) (lf 864788446912544912)) (lf 1630359) (lf 3195163)) (node (node (lf 15944730714125) (lf 9150593961442522431532) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197630113) (lf 6125039689778361270292) (lf 141300197630113) (lf 141300197630113)) (lf 1585320401457250336) (lf 3260753))) (node (node (node (lf 4630585349) (lf 128652189450280) (lf 4630585349) (lf 4630585349)) (node (lf 55528357437477) (lf 9150566955237920948296) (lf 55528357437477) (lf 55528357437477)) (node (lf 936859236700815496) (lf 6494019616045590200356) (lf 936859236700815496) (lf 936859236700815496)) (lf 129207851638955)) (node (node (lf 6346382602072256233604) (lf 10469212184) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 828744803935240200) (lf 95119232770189) (lf 95119232770189)) (lf 16040730831) (lf 1153055660864929980)) (node (node (lf 12013756563) (lf 9150593952646429409308) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 7305577262904345001996) (lf 101717107859607) (lf 101717107859607)) (lf 1794139) (lf 3211559)) (node (node (lf 121506840682637) (lf 116560715481146) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161633475) (lf 936849887495585812) (lf 14161633475) (lf 14161633475)) (lf 7181475939) (lf 3318163))) (node (node (node (lf 13221798021) (lf 13690830859) (lf 13221798021) (lf 13221798021)) (node (lf 819750800901554310) (lf 9150639028225121796196) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8043708269824413548682) (lf 882806693175001126) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 61030076833839)) (node (node (lf 1187979) (lf 864785690750451736) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 6272631650169745866760) (lf 3288719403) (lf 3288719403)) (lf 123709085524113) (lf 3285391)) (node (node (lf 84022336846697872777953286) (lf 15704342568) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104751532957909034) (lf 6051252709085342334988) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 999919527894007962) (lf 3522875)) (node (node (lf 6375596059) (lf 119860189937736) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 936849887629803542) (lf 125908377182403) (lf 125908377182403)) (lf 1099008066820260036) (lf 3539313)))) (node (node (node (node (lf 548871) (lf 94567328481304) (lf 548871) (lf 548871)) (node (lf 87046201075363972919787536) (lf 126458467762266) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12027736546106405347334) (lf 7231889373497756303386) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 843877)) (node (node (lf 900799099506311300) (lf 918836587893719098) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884478223274941366282) (lf 936842188833816618) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 936857586492899398) (lf 130305886871693) (lf 130305886871693)) (lf 1859795)) (node (node (lf 2214731785) (lf 1117012562409111576) (lf 2214731785) (lf 2214731785)) (node (lf 3288719401) (lf 7305676339897124077576) (lf 3288719401) (lf 3288719401)) (lf 1531287650685304852) (lf 3260687)) (node (node (lf 120407060603027) (lf 1117021358502264872) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732412989545260630046) (lf 5903633724897170210836) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1843423) (lf 3162443))) (node (node (node (lf 1597575) (lf 1105960) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 8634058113476532584506) (lf 2886000675) (lf 2886000675)) (node (lf 4899512329) (lf 7305793446681575456800) (lf 4899512329) (lf 4899512329)) (lf 598057)) (node (node (lf 81000834017446539126980612) (lf 1053962166686400523) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913991695749628042) (lf 7674476113383164837896) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 5436465223) (lf 1007707)) (node (node (lf 7674638256168252833928) (lf 116558702215196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550856883) (lf 7674755336560062316552) (lf 12550856883) (lf 12550856883)) (lf 14966907031) (lf 3326235)) (node (node (lf 88521223397525) (lf 109963377180726) (lf 88521223397525) (lf 88521223397525)) (node (lf 9445602263833815416992) (lf 7231844334202947633172) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 15101321425) (lf 3424597))) (node (node (node (lf 2483200005) (lf 837764098019508268) (lf 2483200005) (lf 2483200005)) (node (lf 125355869642914) (lf 9150620998433449492552) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291179273090748661770) (lf 828759099465662500) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1062978719843958954)) (node (node (lf 7527046286980775231620) (lf 1035913683047514136) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304007577765) (lf 6125012661583527231496) (lf 130304007577765) (lf 130304007577765)) (lf 14966972615) (lf 2097374)) (node (node (lf 46731190542357) (lf 954857684640038952) (lf 46731190542357) (lf 46731190542357)) (node (lf 828762948696850582) (lf 8781316788803793485836) (lf 828762948696850582) (lf 828762948696850582)) (lf 12765696389844703002698) (lf 3326247)) (node (node (lf 8117288054694580748428) (lf 126456320278586) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 46734412161093) (lf 7674737328758622568468) (lf 46734412161093) (lf 46734412161093)) (lf 15369789635) (lf 3440993))) (node (node (node (lf 319495) (lf 14228217940) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 792710508485935116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 999900283486847014) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16040943791)) (node (node (lf 1695889) (lf 12885426200) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 7231862342004387381256) (lf 3154468903) (lf 3154468903)) (lf 1008921229322190992) (lf 3482023)) (node (node (lf 12282159251) (lf 1008911876090232872) (lf 12282159251) (lf 12282159251)) (node (lf 103366643826842) (lf 7231844329804901122060) (lf 103366643826842) (lf 103366643826842)) (lf 14832853149) (lf 3350935)) (node (node (lf 10805829787) (lf 128656283091016) (lf 10805829787) (lf 10805829787)) (node (lf 125907571875973) (lf 7674755344256643710998) (lf 125907571875973) (lf 125907571875973)) (lf 1099008066820014244) (lf 3424633)))) (node (node (node (node (lf 286739) (lf 119852807421963) (lf 286739) (lf 286739)) (node (lf 123708011454621) (lf 128657893703776) (lf 123708011454621) (lf 123708011454621)) (node (lf 15503777987) (lf 936849887898239002) (lf 15503777987) (lf 15503777987)) (lf 843817)) (node (node (lf 106507) (lf 1035933476740448320) (lf 106507) (lf 106507)) (node (lf 129204361732267) (lf 114361558327376) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510062301325) (lf 7674737355146901635140) (lf 121510062301325) (lf 121510062301325)) (lf 991349)) (node (node (lf 5436088337) (lf 864776894657396764) (lf 5436088337) (lf 5436088337)) (node (lf 4362477613) (lf 8781442887394336833544) (lf 4362477613) (lf 4362477613)) (lf 14832803989) (lf 3277077)) (node (node (lf 6862900449933387776138) (lf 116559775957036) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1441187619047604256) (lf 5903651739295679725588) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1827035) (lf 3293515))) (node (node (node (lf 1335443) (lf 100064886702120) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 9150539929242110165056) (lf 15235063971) (lf 15235063971)) (node (lf 110514274869385) (lf 8781541979780278698016) (lf 110514274869385) (lf 110514274869385)) (lf 13355992209000575549482)) (node (node (lf 112709673787525) (lf 1035953267949748324) (lf 112709673787525) (lf 112709673787525)) (node (lf 24741897609229) (lf 6272559592575707807752) (lf 24741897609229) (lf 24741897609229)) (lf 6375989323) (lf 2105581)) (node (node (lf 1812127763) (lf 128653330300956) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 5903624713299868942348) (lf 12550824083) (lf 12550824083)) (lf 2040021) (lf 3490077)) (node (node (lf 103914386186389) (lf 123157516910646) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033746499) (lf 6272631656766815633428) (lf 5033746499) (lf 5033746499)) (lf 15101305041) (lf 3391835))) (node (node (node (lf 10000343173) (lf 1116987274916986924) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 9150593983432754987092) (lf 1368103) (lf 1368103)) (node (lf 129206509478091) (lf 8781442902787499622436) (lf 129206509478091) (lf 129206509478091)) (lf 15906726061)) (node (node (lf 647185) (lf 102258474024984) (lf 647185) (lf 647185)) (node (lf 130303739076749) (lf 6051252706886319079432) (lf 130303739076749) (lf 130303739076749)) (lf 6510223439) (lf 2105569)) (node (node (lf 117108525670533) (lf 12885426216) (lf 117108525670533) (lf 117108525670533)) (node (lf 12886417590) (lf 7674521151578461880332) (lf 12886417590) (lf 12886417590)) (lf 122610245066955) (lf 3309867)) (node (node (lf 8117414157133615890572) (lf 116561118134336) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 97926090784102505085681668) (lf 828750302432985110) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15504007331) (lf 3359083))) (node (node (node (lf 1368199) (lf 15033171979) (lf 1368199) (lf 1368199)) (node (lf 26940786663433) (lf 101165002874900) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 8781541983078813581350) (lf 42336231399437) (lf 42336231399437)) (lf 909393)) (node (node (lf 1302663) (lf 14630469656) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 8781388844198808289288) (lf 7449468967) (lf 7449468967)) (lf 6107603027) (lf 3260681)) (node (node (lf 13745439023113) (lf 1035937872303685672) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559227) (lf 6493992581253686394892) (lf 12953559227) (lf 12953559227)) (lf 14832804045) (lf 3522881)) (node (node (lf 14966579355) (lf 123158993305676) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 828750302701420570) (lf 125908377182341) (lf 125908377182341)) (lf 6912794663) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 10470088732) (lf 1106053) (lf 1106053)) (node (lf 1008911880453079196) (lf 136354743648356) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 44535120453701) (lf 6125057710773940551712) (lf 44535120453701) (lf 44535120453701)) (lf 991333)) (node (node (lf 1155211) (lf 1035937874786959432) (lf 1155211) (lf 1155211)) (node (lf 102816082649251) (lf 5903588682303826657288) (lf 102816082649251) (lf 102816082649251)) (lf 8707854109071898132676) (lf 2007269)) (node (node (lf 11879456909) (lf 1116978477548240924) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 891787497708175368) (lf 106114751766673) (lf 106114751766673)) (lf 1728711) (lf 3277079)) (node (node (lf 8043618172539877081226) (lf 136350985551916) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557105825) (lf 7305604288900155785236) (lf 106115557105825) (lf 106115557105825)) (lf 1843297) (lf 3490125))) (node (node (node (lf 1089541) (lf 119856096297000) (lf 1089541) (lf 1089541)) (node (lf 12013887651) (lf 9150503904843137646664) (lf 12013887651) (lf 12013887651)) (node (lf 14027399365) (lf 747687702258040868) (lf 14027399365) (lf 14027399365)) (lf 130307900137643)) (node (node (lf 95118293049477) (lf 1117019160754192486) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351106279510409228) (lf 7305577260705321746440) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 7449862223) (lf 2007229)) (node (node (lf 14161191059) (lf 9150449837458353291292) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 6493920523659648335884) (lf 34638307581975) (lf 34638307581975)) (lf 15101239497) (lf 3244321)) (node (node (lf 88521223348365) (lf 136351656640566) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235326147) (lf 828753600833699860) (lf 15235326147) (lf 15235326147)) (lf 15101206689) (lf 3162463))) (node (node (node (lf 11074117765) (lf 12886040640) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 9150612001129799385178) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410416439491) (lf 8781415882289246978086) (lf 120410416439491) (lf 120410416439491)) (lf 1957999)) (node (node (lf 385055) (lf 123151745089560) (lf 385055) (lf 385055)) (node (lf 8707709976289488486540) (lf 7231844327605877866504) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6510223433) (lf 3187075)) (node (node (lf 116558232961156) (lf 14630469672) (lf 116558232961156) (lf 116558232961156)) (node (lf 136352328261814) (lf 828747003226963980) (lf 136352328261814) (lf 136352328261814)) (lf 999920078253867210) (lf 3244337)) (node (node (lf 4228128799) (lf 128655746220096) (lf 4228128799) (lf 4228128799)) (node (lf 117111478853827) (lf 6493992586751244533782) (lf 117111478853827) (lf 117111478853827)) (lf 6778560549) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 15435874315) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288670245) (lf 101165808132128) (lf 3288670245) (lf 3288670245)) (node (lf 1495239061920104460) (lf 7453277332776530870314) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 202317522141232)) (node (node (lf 1695903) (lf 15704342552) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 747672309095251976) (lf 16040468655) (lf 16040468655)) (lf 14295916691) (lf 3195149)) (node (node (lf 50031738724379) (lf 1026937269984591912) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559197) (lf 7305658327697637818380) (lf 12953559197) (lf 12953559197)) (lf 1826911) (lf 3227973)) (node (node (lf 35736342732825) (lf 119860995244116) (lf 35736342732825) (lf 35736342732825)) (node (lf 8412670170696942895236) (lf 6272631660065350516762) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 131407143526567) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 87045020344130017658339344) (lf 136353669906516) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12027628456416746422278) (lf 7453232287984164061210) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 127008761233574)) (node (node (lf 79791760605869320014209030) (lf 16644104312) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 58826892337187) (lf 101166210834470) (lf 58826892337187) (lf 58826892337187)) (node (lf 114912724082829) (lf 909834889216999492) (lf 114912724082829) (lf 114912724082829)) (lf 811091)) (node (node (lf 2214731789) (lf 1008916274136809496) (lf 2214731789) (lf 2214731789)) (node (lf 26941189365801) (lf 8191102041038283653128) (lf 26941189365801) (lf 26941189365801)) (lf 14698569875) (lf 3162383)) (node (node (lf 102815008792731) (lf 1035953265466703912) (lf 102815008792731) (lf 102815008792731)) (node (lf 96111964126363120197550110) (lf 909828289194442764) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1576312102422429726) (lf 3260743))) (node (node (node (lf 1138823) (lf 1008892087766876188) (lf 1138823) (lf 1138823)) (node (lf 2617548835) (lf 8412697182392592056374) (lf 2617548835) (lf 2617548835)) (node (lf 4899528713) (lf 7231916398394055458848) (lf 4899528713) (lf 4899528713)) (lf 6778593321)) (node (node (lf 42334217805837) (lf 1053958868151468043) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633859947400709554314) (lf 7231754255613330292744) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 8707854109071898083468) (lf 206716307161204)) (node (node (lf 11879587985) (lf 102265050841116) (lf 11879587985) (lf 11879587985)) (node (lf 105564995960976) (lf 7674737322161552801800) (lf 105564995960976) (lf 105564995960976)) (lf 14967005383) (lf 3244315)) (node (node (lf 18143888187405) (lf 9150638997438796218412) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620096901296) (lf 6272613642368306118676) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 193520556703776) (lf 3342673))) (node (node (node (lf 1409392645) (lf 136348770959400) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565667) (lf 9150593976835685220424) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 765702100767555620) (lf 1663051) (lf 1663051)) (lf 1071986469458690250)) (node (node (lf 7526974222789667537028) (lf 837755296490422296) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739125901) (lf 7305586267904576503816) (lf 130303739125901) (lf 130303739125901)) (lf 13893198023) (lf 17248936159)) (node (node (lf 14161240211) (lf 9150638988642703196188) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 7453151215494289850380) (lf 100617327796375) (lf 100617327796375)) (lf 52232909905947) (lf 3227943)) (node (node (lf 103914386137229) (lf 119859250413626) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235375299) (lf 936830091722735636) (lf 15235375299) (lf 15235375299)) (lf 7181492323) (lf 3342687))) (node (node (node (lf 7231862348606289805445) (lf 13691347020) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035923583015338118) (lf 1103490769484300296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634004080183119200394) (lf 891813892429758502) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040943847)) (node (node (lf 1187975) (lf 1008900880973791256) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 6493992579054663139336) (lf 3288719399) (lf 3288719399)) (lf 1008921229322191048) (lf 3318163)) (node (node (lf 10256524826167014998022) (lf 16643981352) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11585104751532957909018) (lf 6272613637970259607564) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15101305051) (lf 3211583)) (node (node (lf 4228112407) (lf 123158724870216) (lf 4228112407) (lf 4228112407)) (node (lf 125907840344261) (lf 999881586957074454) (lf 125907840344261) (lf 125907840344261)) (lf 1099008066820260004) (lf 3359091)))) (node (node (node (node (lf 155659) (lf 1105944) (lf 155659) (lf 155659)) (node (lf 106113677910173) (lf 128657491050586) (lf 106113677910173) (lf 106113677910173)) (node (lf 12027736546106338197510) (lf 7305676349792728727578) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 6913040457)) (node (node (lf 109960357789828) (lf 1026922978950807610) (lf 109960357789828) (lf 109960357789828)) (node (lf 90068884532267570048622602) (lf 909823889604427824) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510062301381) (lf 1071965575314260038) (lf 121510062301381) (lf 121510062301381)) (lf 1859763)) (node (node (lf 3288473609) (lf 1117015860944044056) (lf 3288473609) (lf 3288473609)) (node (lf 4362477615) (lf 828759097586614280) (lf 4362477615) (lf 4362477615)) (lf 14295916741) (lf 3293455)) (node (node (lf 120409073885339) (lf 105564659515436) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581121) (lf 6493929535256949604372) (lf 1581121) (lf 1581121)) (lf 15101321423) (lf 3195211))) (node (node (node (lf 1204363) (lf 327691) (lf 1204363) (lf 1204363)) (node (lf 11208532131) (lf 9150639005135377612858) (lf 11208532131) (lf 11208532131)) (node (lf 5436416009) (lf 7674728328156437577760) (lf 5436416009) (lf 5436416009)) (lf 1925227)) (node (node (lf 81000834017453136398098442) (lf 1117012563684425818) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1417261) (lf 5682263782215928414216) (lf 1417261) (lf 1417261)) (lf 6376005711) (lf 1007675)) (node (node (lf 1204243) (lf 123155772080156) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 8191291192222633558024) (lf 12282388643) (lf 12282388643)) (lf 122059885166742) (lf 3375389)) (node (node (lf 88521223397517) (lf 112162400469046) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 7305631310497920057364) (lf 1597507) (lf 1597507)) (lf 15101321377) (lf 3473749))) (node (node (node (lf 4630683653) (lf 900814492802809900) (lf 4630683653) (lf 4630683653)) (node (lf 125355399856260) (lf 9150639012831959007304) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385855918090) (lf 792723698531827748) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1071985919098699946)) (node (node (lf 139275) (lf 1116978477548142616) (lf 139275) (lf 139275)) (node (lf 103915728511117) (lf 6272586614173472079880) (lf 103915728511117) (lf 103915728511117)) (lf 16040714439) (lf 17181819102)) (node (node (lf 10182728842672787832836) (lf 1035922479140667432) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101167352037526) (lf 5682272791614206427148) (lf 101167352037526) (lf 101167352037526)) (lf 12765696389844703002650) (lf 3162411)) (node (node (lf 8117414157133615939732) (lf 136351925076026) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 55530505183301) (lf 7674755343157132083220) (lf 55530505183301) (lf 55530505183301)) (lf 15369789603) (lf 3490145))) (node (node (node (lf 581639) (lf 14630469643) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 101164466003980) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 1071957877524906022) (lf 1679437) (lf 1679437)) (lf 16040911055)) (node (node (lf 1302667) (lf 13422362648) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 7305649318299359805448) (lf 4228243499) (lf 4228243499)) (lf 1008921229322158224) (lf 3178761)) (node (node (lf 12282224791) (lf 1035933474257109032) (lf 12282224791) (lf 12282224791)) (node (lf 103366643761306) (lf 7305631306099873546252) (lf 103366643761306) (lf 103366643761306)) (lf 15101305045) (lf 3408193)) (node (node (lf 10805829783) (lf 136352864600136) (lf 10805829783) (lf 10805829783)) (node (lf 125908377247941) (lf 6051252716781923729434) (lf 125908377247941) (lf 125908377247941)) (lf 1892455) (lf 3449251)))) (node (node (node (node (lf 548883) (lf 128649974185995) (lf 548883) (lf 548883)) (node (lf 123708011454609) (lf 136354475212896) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503843527) (lf 909811792090742810) (lf 15503843527) (lf 15503843527)) (lf 8121016393)) (node (node (lf 221195) (lf 1116998270033264704) (lf 221195) (lf 221195)) (node (lf 102815948431523) (lf 936859781019861066) (lf 102815948431523) (lf 102815948431523)) (node (lf 130306155323533) (lf 7674755369545411149892) (lf 130306155323533) (lf 130306155323533)) (lf 958565)) (node (node (lf 5436219409) (lf 1008892084880736284) (lf 5436219409) (lf 5436219409)) (node (lf 4362477609) (lf 882806691161735176) (lf 4362477609) (lf 4362477609)) (lf 14295802005) (lf 3162391)) (node (node (lf 8043492070650799079562) (lf 119858310889516) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926222913568) (lf 6051225691885624573972) (lf 175926222913568) (lf 175926222913568)) (lf 14967070879) (lf 3342667))) (node (node (node (lf 1597587) (lf 102263909990440) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 9150566950839874437184) (lf 11476983971) (lf 11476983971)) (node (lf 14027399367) (lf 6272640672762163413028) (lf 14027399367) (lf 14027399367)) (lf 13355992209000575352874)) (node (node (lf 95118293082253) (lf 1053967664244621323) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 6493920521460625080328) (lf 26941055082509) (lf 26941055082509)) (lf 7449731147) (lf 2105565)) (node (node (lf 10134659219) (lf 136349911810076) (lf 10134659219) (lf 10134659219)) (node (lf 837769598262853778) (lf 6051198665889813790732) (lf 837769598262853778) (lf 837769598262853778)) (lf 1843401) (lf 3522845)) (node (node (lf 121506572230805) (lf 125356540198966) (lf 121506572230805) (lf 121506572230805)) (node (lf 13356277955) (lf 6493992585651732906004) (lf 13356277955) (lf 13356277955)) (lf 15101304993) (lf 3440987))) (node (node (node (lf 11074084997) (lf 12214951990) (lf 11074084997) (lf 11074084997)) (node (lf 56628540153895) (lf 9150593986731289870426) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410282221763) (lf 909828290805055524) (lf 120410282221763) (lf 120410282221763)) (lf 15906676941)) (node (node (lf 253963) (lf 105557411561496) (lf 253963) (lf 253963)) (node (lf 6936768500368374268044) (lf 6125039683181291503624) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 53331750395977) (lf 2105537)) (node (node (lf 85771907383428) (lf 13422362664) (lf 85771907383428) (lf 85771907383428)) (node (lf 136352328261814) (lf 5903651734897633214476) (lf 136352328261814) (lf 136352328261814)) (lf 122610245066907) (lf 3457325)) (node (node (lf 1302559) (lf 119859653066816) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 7231844335302459260950) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15772442819) (lf 3457387))) (node (node (node (lf 1630343) (lf 15033524320) (lf 1630343) (lf 1630343)) (node (lf 3288670247) (lf 909811794976522266) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 8781559997477323096102) (lf 44535388872717) (lf 44535388872717)) (lf 909361)) (node (node (lf 1433735) (lf 15033171992) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 6272640657369000624136) (lf 7449600047) (lf 7449600047)) (lf 1745107) (lf 3293449)) (node (node (lf 18143619768329) (lf 1117002666804314152) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685107373) (lf 7305649320498383061004) (lf 12685107373) (lf 12685107373)) (lf 14832803997) (lf 3547567)) (node (node (lf 14966579351) (lf 125358016593996) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172896167502018) (lf 7305631313796454940698) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 65428391780423) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 10469212171) (lf 1138821) (lf 1138821)) (node (lf 8265006124671624773776) (lf 136354877866086) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4899528773) (lf 6493992592248802672672) (lf 4899528773) (lf 4899528773)) (lf 827465)) (node (node (lf 1269899) (lf 1117002668079775816) (lf 1269899) (lf 1269899)) (node (lf 129204361715875) (lf 6051162634893771505672) (lf 129204361715875) (lf 129204361715875)) (lf 8117504253868195217548) (lf 2007253)) (node (node (lf 14026940557) (lf 94568469331996) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912544912) (lf 7305793433487435923464) (lf 864788446912544912) (lf 864788446912544912)) (lf 1728663) (lf 3293463)) (node (node (lf 1286173) (lf 8265006130714777223212) (lf 1286173) (lf 1286173)) (node (lf 106115288670369) (lf 7453178241490100633620) (lf 106115288670369) (lf 106115288670369)) (lf 53332689952801) (lf 3178833))) (node (node (node (lf 872488965) (lf 125353654517800) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 8265096218100487585864) (lf 15235113123) (lf 15235113123)) (node (lf 114912455598217) (lf 7674593222366639472676) (lf 114912455598217) (lf 114912455598217)) (lf 131407411962059)) (node (node (lf 112710479093893) (lf 1117021359777448042) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292645) (lf 7674512142180183867400) (lf 97318390292645) (lf 97318390292645)) (lf 14027448523) (lf 1941725)) (node (node (lf 10403111059) (lf 8265042150715703230492) (lf 10403111059) (lf 10403111059)) (node (lf 65425170161703) (lf 828743704692031500) (lf 65425170161703) (lf 65425170161703)) (lf 16711950549) (lf 3277089)) (node (node (lf 103914654638229) (lf 105565599039546) (lf 103914654638229) (lf 103914654638229)) (node (lf 13624729795) (lf 7674593213570546450452) (lf 13624729795) (lf 13624729795)) (lf 17248821409) (lf 3211615))) (node (node (node (lf 13221601413) (lf 13422878792) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952419553286) (lf 9150639022727563657306) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129206509461699) (lf 828759099599880230) (lf 129206509461699) (lf 129206509461699)) (lf 7449960551)) (node (node (lf 647199) (lf 125351036780568) (lf 647199) (lf 647199)) (node (lf 8707709974640019669132) (lf 7305631303900850290696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 53331750363153) (lf 3195139)) (node (node (lf 954848892909928580) (lf 15033172008) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644571321) (lf 7305604284502109274124) (lf 16644571321) (lf 16644571321)) (lf 999920078253867162) (lf 3309873)) (node (node (lf 6375612447) (lf 136352327729216) (lf 6375612447) (lf 6375612447)) (node (lf 125907571876035) (lf 7231862349700968775702) (lf 125907571876035) (lf 125907571876035)) (lf 13134604253569890156580) (lf 3408241))) (node (node (node (lf 79790579942186610048679940) (lf 15436177510) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2751766537) (lf 101165808181280) (lf 2751766537) (lf 2751766537)) (node (lf 1495237412451287052) (lf 7674638261661448142890) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 958563)) (node (node (lf 1695919) (lf 16643981336) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 7231871349203642138632) (lf 11745452199) (lf 11745452199)) (lf 1794259) (lf 3244301)) (node (node (lf 50031738740763) (lf 1035944469373550632) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992669) (lf 7305676342096147333132) (lf 12684992669) (lf 12684992669)) (lf 53332690034719) (lf 3342661)) (node (node (lf 53328528777241) (lf 123159530176596) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412670172895966150788) (lf 6493992588950267789338) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 127008828350631) (lf 3441021))))) (node (node (node (node (node (lf 286725) (lf 9060024331) (lf 286725) (lf 286725)) (node (lf 87046200935750735069642768) (lf 123159932829786) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217785703672605851654) (lf 6494019610548032061466) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 130857387475110)) (node (node (lf 79174032212100) (lf 16643981323) (lf 79174032212100) (lf 79174032212100)) (node (lf 58827831877675) (lf 792727000757698602) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 936856486981271620) (lf 112713566560397) (lf 112713566560397)) (lf 111830139851395718072385586)) (node (node (lf 3288473613) (lf 1008918473160097816) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622125) (lf 8781397851398063046664) (lf 35737416622125) (lf 35737416622125)) (lf 1744981) (lf 3211535)) (node (node (lf 120407194837147) (lf 1117018059967332392) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732417495893935505438) (lf 936849886958714892) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 15101321435) (lf 3293511))) (node (node (node (lf 1204359) (lf 1035913685531148316) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 8486529194683838267446) (lf 2885984291) (lf 2885984291)) (node (lf 5436416069) (lf 891813892027105312) (lf 5436416069) (lf 5436416069)) (lf 991305)) (node (node (lf 80999653353768227677749252) (lf 1008926172627337306) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633913991695816810634) (lf 7305541231908302716936) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 1695823) (lf 140754200461496)) (node (node (lf 14027071633) (lf 105563585773596) (lf 14027071633) (lf 14027071633)) (node (lf 105564995944592) (lf 8191246156226359771144) (lf 105564995944592) (lf 105564995944592)) (lf 14967005335) (lf 3277083)) (node (node (lf 1279039888305635348) (lf 102266795671606) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1153027620096901280) (lf 6493974571253223391252) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 123710025212113) (lf 3375445))) (node (node (node (lf 2483134469) (lf 11543085067) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565637) (lf 8486529204579442917448) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 7231889378995314442276) (lf 58829979623499) (lf 58829979623499)) (lf 1071986469458690218)) (node (node (lf 7527046280383705464964) (lf 864776894657298456) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511141) (lf 7674521149379438624776) (lf 103915728511141) (lf 103915728511141)) (lf 14966972619) (lf 17181819102)) (node (node (lf 7748434236364146507923) (lf 837764092583575592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101167352135846) (lf 7674512144379207122956) (lf 101167352135846) (lf 101167352135846)) (lf 52232909840411) (lf 3260711)) (node (node (lf 121506572181645) (lf 123157785346106) (lf 121506572181645) (lf 121506572181645)) (node (lf 8338874188302428700867) (lf 7453367392674450538516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15504023779) (lf 3375457))) (node (node (node (lf 73735) (lf 14228185172) (lf 73735) (lf 73735)) (node (lf 1035927981061849222) (lf 666609718516678668) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478226456714) (lf 909828290939273254) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 131407411994799)) (node (node (lf 1302673) (lf 12214255640) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 828752500516749320) (lf 4228259887) (lf 4228259887)) (lf 8265082710607389065360) (lf 3350935)) (node (node (lf 10256632915856673923078) (lf 954863182198259752) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 102816351084699) (lf 6493974566855176880140) (lf 102816351084699) (lf 102816351084699)) (lf 14832853205) (lf 3277119)) (node (node (lf 6375596055) (lf 125357748158536) (lf 6375596055) (lf 6375596055)) (node (lf 125908377215173) (lf 7453367393773962166294) (lf 125908377215173) (lf 125908377215173)) (lf 1099004218327990436) (lf 3252619)))) (node (node (node (node (lf 286731) (lf 1138712) (lf 286731) (lf 286731)) (node (lf 123708011454623) (lf 136354072559706) (lf 123708011454623) (lf 123708011454623)) (node (lf 13490512067) (lf 7453250302382673575962) (lf 13490512067) (lf 13490512067)) (lf 991335)) (node (node (lf 109960827576454) (lf 1053944576715079738) (lf 109960827576454) (lf 109960827576454)) (node (lf 90068884532267569981440010) (lf 936845487771353136) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323589) (lf 936859785516154954) (lf 130306155323589) (lf 130306155323589)) (lf 1728691)) (node (node (lf 5435957257) (lf 1117021358502264856) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605737) (lf 7305703361494888349704) (lf 35737416605737) (lf 35737416605737)) (lf 14295916693) (lf 3326223)) (node (node (lf 120409073901723) (lf 109962706092076) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356162593) (lf 828744804740546580) (lf 35738356162593) (lf 35738356162593)) (lf 15101321375) (lf 3244363))) (node (node (node (lf 1335435) (lf 1138728) (lf 1335435) (lf 1335435)) (node (lf 11476967587) (lf 7822320312737077985344) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614661) (lf 8781532972581023940640) (lf 114912455614661) (lf 114912455614661)) (lf 61030076604459)) (node (node (lf 81000834017453136196747268) (lf 1035951068926492768) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941055131685) (lf 5903624711100845686792) (lf 26941055131685) (lf 26941055131685)) (lf 7449747535) (lf 25502367860)) (node (node (lf 1543675923) (lf 125354795368476) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 5534689831825006821388) (lf 12282388627) (lf 12282388627)) (lf 1843413) (lf 3391773)) (node (node (lf 121506840682651) (lf 116560447045686) (lf 121506840682651) (lf 121506840682651)) (node (lf 4765294659) (lf 7453205263087864905748) (lf 4765294659) (lf 4765294659)) (lf 141302345490641) (lf 3490133))) (node (node (node (lf 4630814725) (lf 1026915282369413164) (lf 4630814725) (lf 4630814725)) (node (lf 1026915284114751620) (lf 9150593979034708475980) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 7305703376888051138596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 15906726117)) (node (node (lf 253969) (lf 94560953106456) (lf 253969) (lf 253969)) (node (lf 130304007577741) (lf 7305604282303086018568) (lf 130304007577741) (lf 130304007577741)) (lf 16040845519) (lf 1949918)) (node (node (lf 83418980732527781374738436) (lf 12214255656) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 100617260679318) (lf 7231799293808627335180) (lf 100617260679318) (lf 100617260679318)) (lf 12765696389844702937114) (lf 3195179)) (node (node (lf 8117414157133615939724) (lf 109964048269376) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 55531042054213) (lf 693636810148102166) (lf 55531042054213) (lf 55531042054213)) (lf 15772475619) (lf 3514795))) (node (node (node (lf 1122439) (lf 14630871130) (lf 1122439) (lf 1122439)) (node (lf 22542605918217) (lf 936825696159399948) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 7453376409769309945894) (lf 44535388921925) (lf 44535388921925)) (lf 16040911023)) (node (node (lf 1433739) (lf 13690830872) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 7674584199774221926408) (lf 7449468971) (lf 7449468971)) (lf 1008921229187940496) (lf 3211529)) (node (node (lf 819742003734659206) (lf 981894675969933352) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 846779546229620890) (lf 7453205258689818394636) (lf 846779546229620890) (lf 846779546229620890)) (lf 15101305037) (lf 3440961)) (node (node (lf 14966595743) (lf 116561923440716) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289221) (lf 6272613645666841002010) (lf 117111747289221) (lf 117111747289221)) (lf 7449927751) (lf 3473785)))) (node (node (node (node (lf 548899) (lf 85771235426332) (lf 548899) (lf 548899)) (node (lf 864779649745649808) (lf 126459138850916) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8486430125394151096454) (lf 999883785980330010) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8121016361)) (node (node (lf 352267) (lf 918844284475113544) (lf 352267) (lf 352267)) (node (lf 129204227498147) (lf 5460866824533992112136) (lf 129204227498147) (lf 129204227498147)) (node (lf 121509793800333) (lf 8781560015069509140550) (lf 121509793800333) (lf 121509793800333)) (lf 958549)) (node (node (lf 9731940489) (lf 1026906483658653724) (lf 9731940489) (lf 9731940489)) (node (lf 91880723694654925561987088) (lf 891813890416492552) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 9003002017000365523092) (lf 3211543)) (node (node (lf 8043618172539944263818) (lf 123156845821996) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557171377) (lf 6272586620770541846548) (lf 106115557171377) (lf 106115557171377)) (lf 1827023) (lf 3375437))) (node (node (node (lf 1597603) (lf 105557411561483) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 9150593972437638709312) (lf 12013854883) (lf 12013854883)) (node (lf 114912455614601) (lf 6494001601647080685604) (lf 114912455614601) (lf 114912455614601)) (lf 13355992207350703931434)) (node (node (lf 112710479126669) (lf 1053967666459263076) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351106279510458404) (lf 828743704423596040) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 6375989319) (lf 2105533)) (node (node (lf 10403094675) (lf 8264979100320919928860) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 6124985642184786214924) (lf 1499191) (lf 1499191)) (lf 2040033) (lf 3178785)) (node (node (lf 103914386186381) (lf 126456051843126) (lf 103914386186381) (lf 103914386186381)) (node (lf 13624713411) (lf 828752501322055700) (lf 13624713411) (lf 13624713411)) (lf 123709890896033) (lf 3473755))) (node (node (node (lf 13221568645) (lf 12483387450) (lf 13221568645) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 8486529214475047567450) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206375243971) (lf 828755801064947750) (lf 129206375243971) (lf 129206375243971)) (lf 15906676909)) (node (node (lf 385035) (lf 109955994943512) (lf 385035) (lf 385035)) (node (lf 8707709976289488486564) (lf 6493974564656153624584) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5436448841) (lf 17249018049)) (node (node (lf 954848892909928580) (lf 13690830888) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261814) (lf 6051225687487578062860) (lf 136352328261814) (lf 136352328261814)) (lf 122610245001371) (lf 3522861)) (node (node (lf 2214846491) (lf 123158187999296) (lf 2214846491) (lf 2214846491)) (node (lf 97926681115943859833552900) (lf 7674566193072293806102) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15772442787) (lf 3506539))) (node (node (node (lf 1122313) (lf 15301640203) (lf 1122313) (lf 1122313)) (node (lf 2751782921) (lf 909811795379175450) (lf 2751782921) (lf 2751782921)) (node (lf 1495239061920104516) (lf 8781587019075087368230) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 7449747505)) (node (node (lf 1695879) (lf 15301640216) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 6494001586253917896712) (lf 11879702699) (lf 11879702699)) (lf 14698586323) (lf 3326217)) (node (node (lf 18143619751945) (lf 1117004865827602472) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685107357) (lf 6494001588452941152268) (lf 12685107357) (lf 12685107357)) (lf 14832738461) (lf 3178821)) (node (node (lf 999887088878043286) (lf 128656551526476) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 7822338331541218279556) (lf 7453205266386399789082) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 61029808136231) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 10470121500) (lf 1204357) (lf 1204357)) (node (lf 1008911880453079184) (lf 136355146301546) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 40136939708425) (lf 7231862355198526914592) (lf 40136939708425) (lf 40136939708425)) (lf 827433)) (node (node (lf 1400971) (lf 1035940073810214988) (lf 1400971) (lf 1400971)) (node (lf 129205167055019) (lf 6124949611188743929864) (lf 129205167055019) (lf 129205167055019)) (lf 8707800064226900869260) (lf 8121147495)) (node (node (lf 10805715081) (lf 7084324429206577840156) (lf 10805715081) (lf 10805715081)) (node (lf 105564995961004) (lf 7453367386077380771848) (lf 105564995961004) (lf 105564995961004)) (lf 1827015) (lf 3326231)) (node (node (lf 18143888236565) (lf 8486367059599694495788) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197695665) (lf 7674539170375017906196) (lf 141300197695665) (lf 141300197695665)) (lf 193520556818512) (lf 3211601))) (node (node (node (lf 1409359877) (lf 126452897726504) (lf 1409359877) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 8486484168583169130568) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490495625) (lf 8191102056431446442020) (lf 13490495625) (lf 13490495625)) (lf 131407411962027)) (node (node (lf 112711552835717) (lf 85764591550488) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292621) (lf 6124994647185017716744) (lf 97318390292621) (lf 97318390292621)) (lf 14027448519) (lf 1941693)) (node (node (lf 12013723795) (lf 9150503880653881835548) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 666609714825691148) (lf 101717107957927) (lf 101717107957927)) (lf 16711950537) (lf 3326241)) (node (node (lf 121506840682645) (lf 109963645616186) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161600707) (lf 6494019607249497178132) (lf 14161600707) (lf 14161600707)) (lf 141302345375905) (lf 3244383))) (node (node (node (lf 11074183301) (lf 13422362635) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 9150639026026098540640) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314800843) (lf 7305703377987562766374) (lf 129207314800843) (lf 129207314800843)) (lf 7449960527)) (node (node (lf 647215) (lf 128649974317080) (lf 647215) (lf 647215)) (node (lf 8707709976289488437388) (lf 7674566185375712411656) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 101553310987325458780586000) (lf 3219847)) (node (node (lf 116558702747780) (lf 15301640232) (lf 116558702747780) (lf 116558702747780)) (node (lf 1531963) (lf 7453178237092054122508) (lf 1531963) (lf 1531963)) (lf 999920078253801626) (lf 3359035)) (node (node (lf 2080595991) (lf 112163608428616) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 6494001593950499291158) (lf 117111747289283) (lf 117111747289283)) (lf 125909316706469) (lf 3457393))) (node (node (node (lf 79791760533807327459983364) (lf 15704342539) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288670217) (lf 936836691678330912) (lf 3288670217) (lf 3288670217)) (node (lf 1495239061920055308) (lf 8781541985277836836906) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 958547)) (node (node (lf 7600842271574581133446) (lf 1035930175722176536) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 7305658325498614562824) (lf 16040452267) (lf 16040452267)) (lf 1728707) (lf 3260685)) (node (node (lf 85231410240267290920763402) (lf 1117009263874179112) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864795044787617948) (lf 7453250294686092181516) (lf 864795044787617948) (lf 864795044787617948)) (lf 12913153249393756454942) (lf 3162439)) (node (node (lf 53330676293661) (lf 125358553464916) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670172896167501956) (lf 7453223280784909303834) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 131407143297191) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p28941 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33da6ecc6f90e431fcc3904dd78126041c15a8047014d3756097817102c5374e08d83249ba302740f98dc88e1707b407f40e181c21c2c3ed87c10afd1d3e3a7828e9963027c658468780de015404545498a921a1a044c06f0111373e38580e09b9b015466b40898a6a02226e5c129097e03fa6e4c1291b43130407f47e79a8602aa38cc2fb06491c4e3ed87128e13019c07080670e121f9c38c8da102c5371e1c782049b8b025c6a24dc38efe1bb2383c0e10e0e1e363fa878c9b83027c17b80fe88cf0284233470580ce038438287f30dda020400382509b7f049410c478381c21c1438487f30fce1bb43c1807f00121012235c0a108d536f603982f901fd36ee21484de9b6f078404a8db69b7303ac07e83208e930cec3a44db782660cec6a24db5807a02aa6d9c0eb0649367608684b11b3936be2548067076636ba6d8c0671b5f108c2034dad821a12dc2f98d9c9b57038438486f1010136a62dd84ec8e1f1c3c0704da78b3a16020b2c06702ea05926d2c0e71b4703e41904da1866e098a6cfc6f10f41367613f84250dc3019c3704d9b8dca102a6b9c1751ae5366638280e084a3094412c4d978b7610d42764d9580be05526c9c06704de010403e4d918de21d6a6c7c175021609cc17287489b1b019c021842b00fd362e0ea80e701f20e24696c38d06491d260338d4d0f861d2412b8013000e34b26a6c0670dea1c746a64d8980ce05d40b347678fb61d9a6c3c0e701f20c92371c01901c21b8c36e47538f861d4a6c2c0fd09d91dee3f3877a9b0708bc16d47898ed61e226a1cd4301c1360611782489aff1c1c070479186c203843c8817e8edf1dbc1ca4d7d82360c726b3c05f1acd35ee0338103014e01fc6bcc6f10df90a261b082888fbf01cc3ef4d77812e0a226bac30f072935ce033810b03b208140b18d490e7535be08d8d6e9ae304941924d5f8f4a1dac38147018ea61f0c380493385f20c923f5c09b02360b246af476f8fd61dba47dc8fb1406052c4994d6f85920c826b6c2f904c51fe635787e90ff61fe23efc2f90fbd13be27785a08f671fec3d94d6b862a0e423f5c7ed0fd51c3638680e08f531fec3d44d1f8232347a6b4c4c301fd1d0608b87409acf08b4124474f81c21b8c3a7474d8fe61d323a2c7e70e89359639d86f18fce1bc26b1c06902c935860ba82049a8b01a46a2475f900a1d7a65ac1270b76087a3f2c05319cd1bee3fa86fa8d0f1a1c3578cb50fc9357e02d80c29abb1d0c6adc7f50e9d35460358d509a871c143f986f88e83026c02880c28dcf014402981d08dcb1e2407086e70e1d1b6e3a087490db61b9437687871a85356638480e08dc3038438287090db61b8437687831a87350c0404d5781c2101c3848d558fce1e0a6a9c7490f861e1a6a8c22b04b1353e1d9840c9a9b01f40028162810f014c0434d4b814212f407f4d479a8e03826a4c7e70e31351e3858ce302c5351607087090dc21c640b4475d8dca1d726a1c009080d347e04d81bb1a3d1c563f987149a6701a46994d4180d2010408581751a4301f40708d210dd91c9e3ed87269a5334a43a04d3f83be058a69ec7f30e811c8e3fa87228eff1fcc3bf4d3b81c21c243708783080934e607087918e461b8e3fa87068dbf060439187270dbe1b8c383879101c2002c2244d378e6e081a0cbc09d032d34d6073831c9a6704cc698c0e10e121b8438c81649a5f04d40b7471b8e361f6c3a34d2d82c601f4695c7151a531fcc37647118fea1c42693c1a1103133760508cdc9a4b1b943a442518e920384372870c8497092c01082508337027409e819a9a470c5c07087591a431fcc3824d1f80b2030a3efc22d04c50236037808c8dd71bac3ef4d1d804600dc1244cc580ae33123fbc7f70d5d346e08f80869a3302740cd4d17846e08e43484d1583fa1682689c17b034d344626d859e8f631abc2d187b10ff1343e66f80388f631fec3e446e98dd21fe435746a58d261a92398c7310f571fb43d5472d8f6220143964d0d82861a423d3c7a71a1720143d84d0986d60db419882a49a0f08f417f82a49a0b0dec3614d0385fa0a92680c5730caa0fb424d44ef8fd61fb43e544e589ca03ac2774cff8da21a9a67ec01f006a0fda67dc231045e0dba67cc52b0a4a051a67bc06f0242021a67ac13902a916de1de85b699e7028426283bd08d533c609a815499df0dd41b74ced8daa33ae1bc86c299d303ac07d821899cf01bc08f808899cb1e14671c7db0e35338607880f70071337e11882330d213376263846a99b701bc09384410111336608f81ed0431335e08f8cd580de021a669c11f00de10fc04447bb8fe61eea110c13502ad086e11080e7043533462d88ccf898213b2666c12519970e7419245bf89be1dfc3f9879c8b6f028426284628b5f16fc2db86c28b4f16bc2d386c2998702841db8cc2999312fc03a842f076a105a663c06f097e10dc20b4cc580de048c21e80889987120425e846299831abc1c887f90ff61db265fc57706fa1b0a65ec5770d8532ee35584471973152c65bc6af0f6232d640287f6996718e4658c2ff054d32be11a82a2995b1aac2238634856f0adc655c6af0eaa1f843ff4ca98d56111c2a84ca78bfe327a652c1450329328e34986a10d4913ee27c84fb00713286356832907020d8a64fc23505fa09aa64ec313056d326e26b84db149d) (ReplayFast.packedGroup 6 0x26404b8ea09d531fe43524ea789b211ea752c30303f20ea2751c1ff03513a862e186369d3f13cc2a84e9d80d61e1c6aa8d251ab2003c12c4e9b813212d43c54e998136046407f4e97803e092260bc5690ac12f9602e80c487170d841c54bd180be09325e7cbcf03be2f925e7cbd1179e079c60b4bd183ca07840f48bd097cb078c0f08be49d2b1bec3c04e9387661094748c4071d1f370c0404da183de049c6d0480180d2200467281688feb011403481051d161fd4746c7150df13a2e0d280a6870b0b9c1c783849d131a6c1264e878086043413f842b01013a162e786449d070b9c1c7870d0ed20e12740c10708e601243f34e7f8086107c2038e7d9b8601fa73dc0510189072e09e81ca8b23164473cc4fd0ab539de0f8813d032539d632c84a29ce715546524e2b814e38ac1034e7183ca0cec0b1456589fa15942c3855a9c5304240248475015516be3278e28859b39b468f81bb00b20b3c166821b02be1a742d74de98bae37a2737c5f90d2139b60928d1f0376016416780c502be15cc34e8e609cd715d43614e698242399e220808e9ccb1e242024791812e0bb43c8474f812e0bb41b0874e9a5334a412c4e638b761392730c3a307361b0a72fc4bf082d381e0ad8575039d364e1678e069aa713cc2a54225844a364c694825684b7354c12d4e5d8872022a72dc12906493966256878a9caf0bec3644e558b62087a729c3970d8539463698e4f8b161b2a726c03d085211d403f8d799af202a2725c6510c95392633486c69c8f007c66a4d378e2a34da722c5c90bc5390e17d831c9c830d841c3470b80e21c2a71fc0f9042d38f609484e89c7703f42734e398a86060a71bc6d50d9138d62b986c29c670d840f0817e9c63173c3254e2f875e1012716c06307ed38ae37d87389c5317243254d539aa6102a713c4750151389621f808c9c4710b40404e21806e0932249ccdf04990b4616982d10d85071e08e81c70926031270fc3b507ed38763c5870f0dda1e2404080090809386e3a58789081138660288cda9c2f1e2c69b4e158b5613b2709ccfb049138460ce815c805300a41244e0f8de20202706c4cd076a105a705c5f31c130ebc2034e07892a031a702c65305ad380e0ef81331ac50b6626680fe85ab0b6435f82d49c0304ec3484dff823a12440634dfd876a0fea6fdc65305b50ee61dd83b90d2137e602d82d30932031a6fbc07d1a5634fa6fac6d30b161b1a6f9c7151ac5375608f8dcb80a633526ddc7ff0f9a167a6dbc12709cd36d63cd87fe9b631d1c67181689b5b05d469f47659ab61d926cecd4902d1366612e8d53080d363e09981688e1301cc38446df81321b7a3f3c0930fcd094603582509af702646ce4d4f85ca36b236dc06d0db535060ec8d408513025c1444805821e36ea2c2c4bb0b09200e1788db6900312cc6a747fb812635ea3fac1d91ba91fce03a8dca82cb07640b247ed83b2363a3f0c4ab1b611f6e0498db48fab017c124408180ce020203ec06700f9020e033808280ff019c03f408580ce021231ac6a90c6918de35486368c671aa431946318d5218c22a7c6ab0a9d152e355854a8bbb1a542ee417f812a05fa12bc06b04ad02ae04980aa815f024c057428b812e0a2a0c0c0950301060e04a8182881301b4204440780da101a053c093014d112e04c844a880b01b4202440d80da1032205c06d0815096e035825a84bf01ac12f425980d6096212ec06b04b905a6034816882cf01a40b3416380d2058a224c0990891113604c844c8153024c05440ad812602b23e8c4d908ed142e34b850a851f025c147444f8132113a1b1c6ad06c5154635585508a9b1aac2a643658d5a0d92284c6970a110a3604b828c810f01c404347cf8fda1f42397c7fb0e5d1e2e3f98d988eeb1fcc3c547738eea1dca3b1c7750ec51d5e3ba87568e6b1dd439a47cd8f9e1f323dcc7cf0f711ebe3e787ae8f371f3c3cd47338f9e1cca3e9c7e10fa91e663f087988f8b20143e9476b8ed61f123d2c76b0f491df63b5877c8f831f6c3e0473d8fb61cf200cc7f500311de63fa87788d5f200c35747ff90021aba3fec7ff0d5d1b763fe86ae80331b7400c4df186c2078417683849a7f04cc0348d3e9bd7075c6f54d6d80e635b2683c09f1a0d340e04f8d0299ff1a6467f4cf580be33d2668c12719a1118e05084628197026c06540c78136031a2f2c69b0bc9329e0398ca684c701cc131446581421192234c0a108d109ae039826a84cf01cc133426580e60992134c07304d10aae04f82aa8547027c15142a5813e0a92153c09f054d32be04f8cae8553027c1544cb3813e32ca20bc075082d05be038816e811f01bc04740c581360312061c09b0185032604d80c88bc71a6c2f145eb8d3617aa2f3c69b0bcd17a634d85e88a2f1a7428b408b80de022a353c6990d4d329604e8ca4832b02740ca4193813a064a0ccc09d0331334e02b8cd2993f01cc64f4def8da61b0a6f6c6550d85346e0388d1a9a5f01c46974deb812a04c40cf817e9bd3175401c47558fc21d520e5c07103da05ba0e4c1cb0d8207225d7cbaf0342067c5a24baf96de068c5d74de785ce04441c783169a37014468d449b8cb2126a6f2c051022e33526f1c1ef0b5a08626f0c51302bd377e1ba836c9bbb049c27447c39a9a1da63e187689bb71ad436083a48f2b1dac3ca4cf780aa)) (q (ReplayFast.packedGroup 6 0x3bd61be8ef49faf04bc6984fd582ea05dc5c84fd38be62ac27e8cad504ea2b5a7e7c0f501ca0c927e6c27704fe308240dc3730751203640d880c9f9715ac3614fc9956a09dc5dc4c3d80e601c4195834e95df30f413b8aee9f8f09cc1378c4a9f8b005c2064fc38cae17aa7e0c07500e63efe2e386049f7b1bcc3c28423080a002403f46438c82190c300438583b60e127ddcd2b02cd1b6e36d8258847f1a2c347823e9f730dd41b54dd98212078c0d185471c4e37647d44fb785e60962707c4df1c1e1e827cbc0511f2d389602b8e249f6b338420b4fb3899a105a7d8c5cf0c993ebe07d80eb043d3eb62438fab876e118a7d4c131034606027d3c2e9020e35622aac5551a313e9668b826282fb0d841588fa502fe0014009817c9f4b1ca439387530dfe0a2400380a6997b0ddc65e4fa38a8e060a0bec2e302f9363e0ef8d8e9f4301a40f3870c9f3f13fc1e286909f3b155c2db4f9b85d6097a776c1b11dd93e660f281689f2f045c0454f9587e6017c2f44f93826e34627c8c4c90c7a0f142324f8f8ffa1f4c3184f8d8fa61eda7c5c3731ded219e47b892f029627fa40dc81b0296219a396c07304ca00bc07f41a98e5a06a27c4c3730d853e1e27a869099d71b646754f8580a602327c1c4fd0ab63b342964f818b8e178a770c5e50bc6018c7704f7f8b920a4c3234db59b6a1f427bec65d0b8a18c27bdc37d0cb2030416d4f7987ba0fac01c4e318142027c7184f7795f2318c20f8c649eeb315c633862f18d93dce45d861310893dc62e384110c092d96314882e906720cc7b28b65112134a66948080906720cc4448f6590762d4e36b86a6969f3d945a9846f169d3d96238847317d13d3678885a09df315dc25048338c521a4c35686e90fd2328c4194c7d8d5a1ffa622c6a10d5a30ea5cccba91732068459e4c3b8d263aa261ac65b0d912fee04d809f05b60b5432b8f5a96cb18a441a4ae99742068459a483b90760d6242ac82f048621e2424c09f1eca21240d081a3174921267b2809b013e2ce40cf8b6490773d3407780e30142026c00e809f005e1a6436b8cd504c620ec1bd8e07073a084c42a8857105e2fec124884915d2090c43c85af11020a1c61a86c30aee15ac432886f088e2dfc15a8c7a986b21d407880e3013e195443284eb09b20c4463e4ae9813e2ba25fdc39d06f6027c77c801d005e3dc45ecc65704992ba65fd8bd906c230ec574827318992f666228bd9067630d25c9c4470a9520ee299883a9717028404e85671ee520ee41d88a7903e203c0a5886a9077207c41d8856913313cc285483b805a00740aa80e319aa3d34076809b013a3d54407853704322e2c29c883b02f62ab40ba8b92907720ec453889903fa01ec5574b8b97122cbc0d08b8a9c0f026c016801d013a381c0e44bfb8136027c04e8b5717f60ac45fe4f7389ee15827b8c37b0136027c04e82d505ba0e7435e81ce9edf187c4224f6d807a01f27b5c6d50d953da619282d49d130de404d801d013e00bc6768e8905b93d9e29086ca9ecb026c04f809d16b22fbc0d28b969ec71f4c3194f6185b63d7e07780e306493a4e2588e929ebb171c3484f5b803a00bc1264f599d6e18ca7abc7fd0dd619ea7aac0a1013a3d1a7a9c6ad0dd10d8e35683629ea31fc46514f4f89da12827a6c02d01da05ba7a5c1a5033e2d827a4c3030cf53b1e76386dc9dbf3b7c2844f4789fa164c2b14f4585fa08d41324f439b1a3d0669581629e7f0be479d4f3d80ba031a1b1c2870fee1d7c1b146b18d6208f611d823d0d213cee11682649e733b8c1be80c49e6f04a42754f35824a0e7418e4f33896a0ecc2fb840c9e6317dc2054f2f88ca11ac2b48eba9e5b0264259878a9e570bc40f48d589e53041c0888a9a9e4f0494792c1ef01fd3c8e25f84e89e4308bc1514f1f89e615322eec5c30bb93c76238846f16813c6e3fc8ca299830c4c6604e7d9cfa101278cc64d0ca2118a78bc4cd0d8d3c560938119168d3c4e25584231d1f3a3c20543c18a3e0f0436385f9082d3a6e01e8471015135de2a3844882fb0ac40be470180be056a0bec0a70e0235da005c4b50c5e0bbc084847101521be43a687750896113400580171d3605f41474f118f9a1ffa787c6510c8d3c366618b449e1704bc0998b308b5316a40e1821c9e13050c68c4f0780321bba698c0691a613c1603180389e070b8c11382af05153c0625c85ef080d3b362628ecc9dff14bc29a83f69dfb0b3c193c11b018d0c7e19380e9063d3bee1d381bf0d853be616b82db03860b4277bc32b06d13bd62bb80c103a53bce77889650c3e286a778c6290c36257a777c6d70d853bb609b819282b3057c00f81589dd71cbc3e44ee98d2a1ffa773c6970ff93b9608e84ea9d9b0ef420b4479879a135c7508ecd08f10ffe766847c87eb0fd401183fe9dc704740634ee1876e0fda76fc7af0ffd3b7627b85169db70fb428b4ed98fee1f1431a4ed78ffa1f4c31b4ed587da17a2769c5c90c893b4610983a69d9f1ccc3ff4ecd8f8a1e5a765c5cd00713b263d787f10d491ed604a80991d3e13cc3da8ec78f56142a762c2010b493b0e0a985169d8317342e580389d7f13dc2ad4ebd831a3aee27e855c9d730dd43614eb78fa61ff275ac2990c8d3ace2c986ca9d6315ec3654eaf85320da2755cdb51d553ab611782a49d5702640498ea69d43) (ReplayFast.packedGroup 6 0x1812874c697196d439e03183faa1cb13cc76f50e382f20db2870c0330549437e08c80c2936f1a7c4db4ecb8bd617941f88ecaa1bb080478850db8ee635d286cc2410bc9435e2ac86909dbf1a5c76f42bb81460aea86ac1ff03f623d24f5c53913d541f6363865b0c611f3e02d80ca8bbb0f4434b87ff0dba41f43cd87cf08fa0acc2ee50d38cb61802868c3731ff1433e02d80c4a19b14140c8855ca19712f423250c9877a13142324f8f8cb61aa42e18f8ea18f12f427650c588d612f425250c383fa3c42860c03508d53b0e2b983ef1d8542fe3498695143542f636886caa17703ec0b750b985ee0aaa857c0f901f642ba85bc12301153b5e01a802302b503de01580f68edf1dbc35240f781ee11aa33ec4c905fe42ba31bced70cfa19fc31b8ed99f1a154276bc7f71dae342c76c50b5996e3a7a859c3c521630edc2f150af855600dc23550ad87ca3e02855c1f1027a0652854c12709d9429e2648f9f08d5429626d8f10a1470f0c01a86990a5a3e7c195816ea14305bc296509f80720ccc84ec5010d211e9e2798e9f0f4e142284dc68b02d6051a84cc16b212f14040a3509580c609323e3cd0b0f8d424e011824ca12307ac1d44eef8d323bba847c0f9043d423611785e8a1170fc4844c2470bd1421e3498697140942160f580fea1070fc42524ed78d523b5a840c2f7064941fe34a907c9dd7080446141a783fe169477581a6a0fb1aa42e18ed6a0f707fc7884e0f821e383a0bec2e702f938ae0828e2a8f2307843c8474f83c21d3a80cc11120313ef60878fbc9f4f024c7d34f2b80d63caa789c10f1e2520060f3880087170bb41c5503d8ca640f2808c1312021401602390049f47078c7d14f878d3a3e1a798c4b91e61389e0848e268b5307bc2d44e8b808a3a2a726c1091c990a2617682888b0b07a42c247fb807a1fea3ecc5670fb141062549040a05307cc8145013808a404a7f5c5771fd541e617d8ccc9eff194c7bf4f29821a3ca279cc11d1e713af62b58ebc9b2704746c947db82061f6a83bc37306d53b4e3278ed28aab07cc2aa4e7383e639ca0e3c059038d341e31f8d069d6f1b443644caf85fa32ba245c63b09160b1475b9073018d41d6233846509ee0edc28b50738042008c15280fd08c93d262fb86da9db31a142a84eb781d203ac152803708c93a862678cab85fe03fa61ac4d90b3d21fe35986c690e71acc36548478d9a0ea432d8f488fb3063482347978a3e18023abc22d04c518d63548eb70c690ae665582b888f70cac1a344798eae1f6423d885f0132024c32b86530cb221dc43f847910c511ee3ab847b10c619643ec447b90e6211c43b87570132024c23d87970f8a3a8443f86530fb121ce4238877186a218c26c853510e530d63ab86770d2a026404b865110fe1aa476c48478eae195c3ecc847062220b23abc82d0eae21fc32790728eaf20b43ab9075108d1d5e0498097186a1f643ab82b8986b1acc04c80970c6b30d431a50758cae41ce30f8876a0e30be4134506f8066007c12647838f06000c0088e7ca0db00cc1b883691a2e0ddc27e8194a0d708b4133506988c616ba833c68d0c0941962e4864f0bc93c6678c8646a0c705d43a45061821a1b6a82fcd2b00fd41761d78408a0b704740644de7855e379a82cc4c905fe190433846db9d221b6a7cdc22b1f35415e2c98ebaa0ab1b4c365505380be05722eec3d10bb9412e30e904aa0a31874308862714c1413e2e38600a09b183c31489729493412c524862912e1412e3158627130d292e305861d0c36292a523ca490c1e291a2aac1450aa941262208f969cf7045c73d504789ee1572822c6910772410e2e98038a0830ec423784489a0708d4681503f92222474121892ea07b0a6416b503b85f2099281cc3af095638a437e90379aaa101281ac21919d6085a7dbc5f71f6d40ce2bb81d2a033069480c50318ae6145a817c1ad018940b62798508a057394c1ae4f119e221692814c557032916e62d985b8a04b07648125027849217a2812c1111a61408e1ca85a50f9a1dc2810c68f069d407e0ec901d825e358a80dc1e71ac5406615a80a6a01715d4805501786260e52801c42b2005006e163801aa02b070436140298b1213b200dc01b005116e62dc86c2a027069408280a8a02301140d1814e9bb301346ec500f8d16145a806c573201713d428b500995b62b7c20d8adc9fdb3fb458e842716493fb62108feca00f0cec3f65005856a02aa801c42d192540062bf876b0e3d3f3e7e78e53873e394a7ffc37703293546347852c85d708ac128426f85d63542112c26f04493ff633286c89ff72cac2398aaa9ff30cac1b54ff7884a322a613cc290846309a7facc2b084630b27f9c42d162d3fc63c28d5519c635640068d629fdf171c2f24fed883a2c823a4c2f10e912fd620f8c8696db3fb45fa81a316d93fb60d2819f16b93b6e27a85731db53fae32c80c109493fa61d984489a67077c6994fe795922abc54b81a115592b267f38a9b03462b227f3c1a5033e2a627f2cc83162d3a4600b80071d213f8e021807f1fc30f543bc86ee9907108c2148c829fbf1bb43bf84049d2b3a540544fdd8a7221727edc35116a5217642e862b10553f6632b86c29cff0c541ca4bd3875e39fa561c17115852e3e5e9817502ee2e3a5e9cba902e62f4a6d8cdb104bd2b1e56381711579))) (q (q (ReplayFast.packedGroup 6 0x1ba43fb8cbb0f92342c3e289af0a8a167a477ca0d0d2e23bc4f8899513aa13647ab865b0cba0f1450587978b8e1e5a477c697141a447c4e8899112ae436c477511f89e61a5c26c915f223e32ec29c898ea23f14e44e74cbb9eae32ec32d857b0789446e17f8e36881f1a5c86e43c789fe103c1e350db8402436c3575027898e119a7aec4ff0d213d5e1898f569ea3278c315895a9d930084019815a9a1345644dcc05d03a126be2238ca90a9e1a142bd86310cb60f12473c35319fd21d67bc85e290d70fac2f3484799761fe62bd90bc8fdf0c444b247e989fa1a423e3c4c708c91a963ec887501ee0ddc3fc90870d4a27c45038a0f0f8e1b547ae89b119461fbc3f884d90dd61f342cf85a50af607e442347c7940e265450689d50ffa1bac26c83130c1e19ec7a88a0a8d4b03dc3528a0509e6287c43a89f9088e285450690870ff20ddc3e389dd196e26ba3e3ca1f088e266c3ff87f70ffa1ee43e286eb1d3e05e481384d91efa0c4c50e8ec90cf51a9643a80f7210e1fe48a788e71eba1f1c43584f30d4a111c4d787b30f92136488d46a586ee21944d68d090d4205e435287e90f66450c78f486b86ee21ac4f78d09088e05e426c914322a91f1e1bb8a03110227dc2798d0902f213647b5857b0b3e1f1c2a648e7a29e283407b89b922c6447c65b8377141a111c74f81791ff2136478d8a0d13523c4410088e6a2cb15ec2cf511f941a3c6c88f89aca2c727bc4c989d3088e1fdc3fe87c50dd613641898f7d0cf63d4450050d38b8e434a4dcca0d01ee280c78d911f1371453e07b837713fa13cc50687ff0f72453c0bc8ff91e3626ca8b0c30104c54576117912ca23f1aac1bb869b1ff205e43ff90e50f720f2478f857b223e448a7aec3771eb9434e20886009ea3171c764c41121a53af610083948ff321d407b8ebd1d921fe44fc89ed140a283c8af8a1e8ff321d407b8ebd1d92283484387f91ea23c6c4d84f51941a421c8b08f511e3626aa7a8c4f30796457481684470f5e3d444dc51619e3626b24d7d1430a951fe607b8ebd141a421c3fc8ca3135d3b264f989e5136628544fe8ec9140d457e279844722bb0f2c26a850908ee1e643d64ec987961a84764511ba286167a764cec920593af643a80f7141a421c19583771ff23bdc0bc911b0af644bc8ae8ebd141d4576506915b996e3c7a897c9ef13c227ec501912f13f93af64f889e30796185476f8ebd1415446e36586cf0d660bfc88d5159839a074408c80c6a2a313cc654511ba11a0a94862c021006e0fda7aecf8b065644947b58e370b2e149c17f8e130ce13af62788e138d363d7243ac29b0fb3164c75e429b8caa21d41f285770fb2451c862809b0536178c1bb90fa90eb15dc43a9057228e0ddc81386551c26179243ac6550aee3d3c0c6914722a20f8488d83770d1a173443a8368a23706348a383770caa446c2f25151831a451c32a85e30bd6173412450838aee195405e9082a28f15dc32a8023017a0fc4862511b9b0209241988368a04f1a341b54391861e0e427e0ca5509e6294a7a7c09b0142038c0788f4e987b44ec1b44875a2a244f2438c09d06d50a6e84680f5053644f23ecc0370046172c81340f78a6603dc3ec83f307c60fb427a910b10e20ddc36a8f6b0d92165c7e0914690e321c41bb913f227a30f48ac888490e321d4438913c8fb315d427b87d9031a1584263911aa293136426d89de81ef14cc07b512f888e13548aa512b88ce441e26384c9078903de8958575225e03dc50684f50a2e14c42729149220e0d5c8ac89f911fa277426c8a9121b945665068c3b0d421a4c4d689a911ce455e26c90dca293452450a4d018b8a19743194a0d8d561aa450640f7a25e0ddc68080f722ad340676d81510a6213d432a85751a02128c05b84ed01f6165c25f90a0a2af195476a84f522163b0c12451558b3e1f1c2a751538c4e184450e515181ea0a928a7ca0713e632a4509514d86ee0daa8a5c6270c5225528a4c62713c9451e89e809d228b0dac1b6809f2275450e2bd8f6aa283027404f836c9f8303d47e08670a27f038c076821f1c0d44f61bb913b007206241b5513b86620ccc01c5139813a026c0e85137843e073a883c3770daa441c0d5913586da027c68450bb99e6119c85d852ca26707340e88119043d44c635586a914b9431686284a2a25f0ddc1958369225e0a942e690f8a25f0cac1b4912505fe1484367512d85ee0a92895c5930fb1342636a8d0906da44a617f86c8a24f0f1c01c51258656440c1a7512386561b3c890c3691a0e1a4288fc68f0d9e0da417f868f0d960da4359908ca23b1a3c1a4511b87da0edc232511989b236ea885c69b2215445e10883a8a22b17342e38fb4a15b1954856511399be092207bc68b01ed44460bc8550a1cb1aac872510f8dd21db41ca510d8b8e179a885c3310b9a1a4287fc3b708d10f1636886c681ef15cc1f685170caa03dc34685cd078a0dac235813701f612f487f8194a21307fc2d0510786b20e9a882c5d30d21440e6818368a1fb1a2c87e510187de129287fc57301423b0c01c83b7094a06c428b50fd84c2182287dc68d06d113be27786a4a1f30cac7c350f780c20fe2751c0a51d4541168228a16a1eb159c27b90f380c6017c28b50f18d320cac348508da11a0a92877c32b06e142362e6908ca1db0f4476f50eb84c6) (ReplayFast.packedGroup 6 0x3140118462971b05dc0ba8b8ca33f1724323519d89b21ec2823c567208d168675885a0a3370434040519987ce195c7c051978b9e3ad28cac64108c9359608582051aca01fa682c5751a09464e27e85930a593c1e7838080a32301d403980710c0a1a341a74eaf86ea3aba8c7ceb5053243ea75ac6531d6946362ff8f8ca033011480c4fbd89563ef21c5c1e10715407e0b8901e9beb03046fa508b8cb2422a33ec6410cf93b5632a8ed4a07b0dd481e5005820e40122d4c1190b513a2e0828e8a94af15ac52b516f8cae45ba836c6ab0a91362e17a8d8a9fe30cc48364d4780d2351a77dc37b1df53a0e0ed8e82893f01a47f8449d893e1af424e518b8852010c03f51898e8e1bcc03e800704b139f60ba8fbd0846338c0b28015000a39f28c3c0951a65461618d831901fd460e029808a8cdf19bc3645181824e35a2398c6c905fe0aec1b6814303290e4e18983928a1713cc0a5850b0e62344a8bfc2fb1e4d45f602b808ca26f027404d9136a2f7026c05084a2869705ac1a551798966151c7f45177a04e427265bc09d0136038c0768cb6a2eb045c06351738b960f8c2f145918ad61642560c17702e22b0265dc7230ddd164665d85610b2207cc07f5171897a139a8b7c5cd048a1792847c0e9211d45b60f58d18a2d7074c0e781370e012e3e1978d1895872e3c56c8ac3156d45a61f684a4a2cf0f8c27c8516a2cb13d4761484d8d6e074a405c80b105201ec426513781c603b489b51438142450a8b1c0e301de0c728afd0270fd1295e0c58a56a2b30bdc17d86468a8b039c2a250b18b921794858915580c6178a69ac0f91a69389e0248e268d4b1a3411886a4a29f07c409e816e9d2f00cc74b5143876e00e2897c00d0f1544a686e899aa24b0f0c23151238996105a613cc2715b133862b58505031633843e3856099c315ac65d855d08ca062c6704187830e157288fc975130613544bb5103a04e1a427e3c03f00fd2c365868ae71f8e30e286ec9cd050e287a7f9c4211fe542ee28c8cdea16317243258d810bc9409e19690269bff01746ff50438a3a1a427b1c4fd19752c367b18b0ca067130c2735027865e00e27c7c4c109cd3e3618082649ceb39d48994f6384f209b457c4f1b9ef23ba6280832f0d213af60608ef8961b31747e38b0c9d530cd41dc478380da1e0a752c06102b5380609c8e009427284c62e8277161939d60f781cc9beb15dc73a4cbb8ad6156a65bc21f039129660b681f68e9f08ac3a74a578a0a157250cc16d0a59284e13a827f15f1269e4e5895104aa269a015c37d053200ac0c6836c8057172432982990c8e192c264802b2162118a506c9dd062a2592015c02b0b92194c14c864b0142191c1be80c10aee422c7bd845705ba0bec122832501ca049401c8189039d282e2b88dee8057194c34d8a1314320a642e486530c96191c2648a0b06fa0284231802b1419286634d86530aee33b2509c56b19d9283633580ff030a0db2505c37d016a0c6c16d4a038a5e03da4fdc61d13d927de2e1863093e3111c3e2c6951f1e37d236ece5101ed103e3c6879e857744a41b4429b9f1a32a207bc29b081e03dc50c429b85360aec36e86930d52103c07b89fa8dbb03dc20786dc8a9f409c85d440f8c36103a23dc6311f1a153a207c40f0536187423d468384021abc3b983950cf23c42340c6910ba2410a319c3df0a2d0aee34e82ba88f714c44f642bb86ee449427a852122450a6e4fb80f705760ddc3ec8a1913e21a4c3fb87c514063fe48928ef708f605e41a182811d521a04341869f0c660a6c32d8a570d9e14ac3034a038d2627ee78d89b493ef0aec07b86dd881e286a2eecd5f09bd0a6e14d87f70f721f142a689fb0c650aee30d82ba8a131a3430042bb881e266c20789f70a12282c5018a1f0fb244c42ee83130d2a1ba43b6837713f20e5418986950ffa1d5436e87ab09e607e415d4a0b93ee1424279840f0fb244c41bb91351ed605e42bd854d14131ee47744a03881e2772284c40f0fb2283a15dc50b0a1205242ed82bb206527fe3ba86f893ef186c4fb46238c46259a4fdc57b0cb61b3a4fbc40f140927ce1408c9c881f27cc20780f71421177635485dc88f70cac881847a93e7103c29c861d13c9177622385dc91df136478847e391de1f8a4f7c3131d792666374876d202d23be3b99016881f03dc1bb86d1081e44d47b58179031a3adc2bd85390a66196c1bb899913ce28244ff84db11de3c7a4ccc61d1331276e12188d093331a5450689e3196e3c7c4cc440f8a661f6429c80f7141a276c4f78a0d13e6279c47b84db081d27ce34b8a0d13e618744c749f386261ba430e876d1d7a23b24f8c6ab0d5229624f7c9ff13c223c434a84db21b9276e4e7861d13b127463fe85c31ec526be26786ca85b301d416c49998a66278223bc44708ed265608f808e932301640ad484786023e92352c5e300c6092207bc7d901ed0a6e35487fe81ef0a6c07b454581f6139a07bc0f706ee1a942a28a13140e27cc4fe84f30d2e211a2a2c6d10a8a44d47b581791d6e14e42bd865b225e14e48a488ef1e3e3d42477c7b70f661bac3e4867b1d4a168a2a2ca0d0a8a27dc4cc8a0313b6136434b86e91eae1f2432d9165078915168958a0d11de27ec4e9899313de0c4c22384d90a8a2a54546859f9e6e04a407e83228a8b27bc26c89d31326)) (q (ReplayFast.packedGroup 6 0x2bb440c8aba90fb026c04f809d15ea2b84558881985662b2440c486196da2da241ecaa70be62a7a414cb0f0be62bda413c09b013e20f44138a9d055e2a8a413c2b105662b92411c889004a03bc01788230b8e43aa411ceb7245a03c40778670902f1d5c7f74619902e209c30c8822804b183401247658136027c59c8b35055e2cea312cb350bb62d02306c0e3003a3352113c09f013a43ba012c60d1052009443e85f3066e03bc04d801d013e00bc04e8265049a2b8457a8acb153e089c1598afb07161d94144460d9052009430685f3116622ec29c86248c1b03bc017826b0c1a218445d46259136189442048618062007429c853311360fec20e8afc8c1b03bc017826b01da00b4306816f157d1836077802f04d6027c57a809d15962bec1b082ed03be04cc0508b010962026c54f806d01da038c048860d0832469c3c087851aaa1c8c3b38d5902fe0e1c082819d071a085c56a460d80620074430860d083a22e457e853307f522360d0820690ab027c04e884e905320a444a483b813e02746ef4829813e027467f882906a220ec427c37306d920a667f8323105120d60f0817d834205f2414c0ef01c6026c00e809f005e0274126832505aa0d4c877883515c62c2442a827b1051210e076809b10862a8c7948115196a2aaa421c107021204145888cb515ad20d604d809f05aa20d430f88b7109e0a1c4464835908646ac1438834912b3dbc45c483d95422b8c15a8b088647173c9054025907a2bfc19186c100490c8e04e8acf013e2c2c53280ef01c63da46ae86c5163600941b086bf11223e2475c88950646214c1898b0e9ed3027456780a123a1009604e8acf013e2c2c0128031003a2c6c8a283611121357604f8b0b01422c8c59486010c5e173c45e4aff813603bc071801d013e00bc57f8fdb049a2bb47b4809b154e027c58582b322c620a413d8b0e95ff17b4077802f04c62bfc00e9237013e2c2c13892391aba09ba91cc09f161608ac04e8acf01362a9c1598289163520f691c860b0c2620f22b1c4fd0ac547462af91d1115948e642080ef003a00bc1328aff04e248de1268aec9d9719547654e5f9d9a397c2505235806e00d419a52338caa178a918c5c70c11403e2b983ed201e3b52917c375245e0a5461e522f807206448a2522d813e02842d750898cae0fcc844503d85320dd481e922b85ba48a608d80c4a44f1aa461d52258b261b1a911c90d09b224221e8ca0507a227e2910c19d1d29265e4ae8a110486265a710c0631c420fea90fc18d21a1370e6e191a6a43b121408e84bd09d1486e14c8f8aa433005c12c40839b86020a2dfc4ab0b7e469a90bc49117c93a5608491a708e23a528c5c1e520393b6609282de995b043c8c5447b88f6111c65686851db111ee223847aa42b14b42988fb2a4273dac8bf8e36a4230d9c7399120a41f173c3328646a41b1a741be8e6a8c1346f430443c38786154c2354c958c5a111c2348c94a41719943005205a40a243431488daa413195c68e52078cca38da902c539120a18ac46d52038cae1792900c11f04311e5e3cb83c4a2ef45dc01c517f899e45fa639c5990d95317e332860296f713f4892400b98e231cc62f800b16f5252e18a894a8413167410451ff80ce04341718dcea3fb14747d251fba39609e46c851f98d7a1b0416d517580a245d28f8c05b1dc5435e86b836e96b7194c14c836d06d21a340a190290c9523c634b88f094c347c45308b5aa3ef19542f5413b826e04ec2ae51f58b123daa8f9c5750a2d47c60d28b5aa3df0bc412e4d998be60bc46cc4f4989723d2238cc39d0e313f8602183b108e63f848f6c103010126be4d78670a3d70bfc1554c97992e09ec1388c5c992f312c13a8c388c6f1aa431b4c758d2e1ba2637cc9718de17bc63a4c978be617c464b4b6996d22d0a5cdc02301152da65d681a117352d6e5b4819f16b529860d18bf29313479c4c3ca61130e182c4c451e98486286a8f3c6290c36183c4c24a618c3e184c53051cb8082472a8f2c27f0109478e020807ea3c33a5c0aa518984e646228efcd1704c947760198154a3b700f405351d99c0205528ebc1330301199e333829d0c8d475611e82a2a3a7131c2ab8faaa3a32c9c2a38b22a39f150c2638faaa39b150c0ca4d919b220c5a8e5c27900f9472601e807ea38b039c07d84e8971b064c00f91c486cb0ca41b24ac1971a2b0455a51b180c600e41f191b0a38f025c04a8b58a38b00d41fc4ea9806e00d47544d23812e0b8c1578d22a3871df43814e678246399a8e0c055049a09248dfc6570bc546f611a82fd04c524ce0908932a37744cc0f681cca373014c0ad51b79d3a101c128c011002e09428dac3b70f8d467e327919e982f116460b4269860209a28d9c56720ad46c6031824e8ba317442098604a35f131c23151ad8afe060439187bca18711842ad506180c6450a772c4851dc93d362c98f628ff31fe47a649d18d2a274280ac6ad21851e4e172906085230a7c14880f6851b070c80a400b8c5e0ba425a847100160ac4004800708960a2c3a98792801711c4158862f05d2045425a800b01561be43a68775051a05ec2264dab80ce36aa8d5c09f01360b544144cbb807e04c40cf810b030232ec03f51a983ce40728d3c4b1076610128d2c13d2051468e0f381689f1f110409185ab1f1d468608e84bd090a) (ReplayFast.packedGroup 6 0x2d0c5a48b45082610442c385cf00523c622c3c41119e6161c66741db83b62cfa587cabf168d2c2e6958d88961305d40b78b2e960310942054aff886a2d1a57ec5fd0d212bee009825895ef01bc09080fe95eb108c2d58b4695d30d7c0ce819295cf076c173878a95cb025c1768d5895c72cf41a18b3687730ee47824ae1967a0d0c5974ad5880e3c042f685f316962cdc7c68acb8042335255acd2d041524ce20d8b4100ae1064046486f8cee2cea0e5c235045a0b545a384ab00da0ab455a8b33022624cc1bc82dd0d661af40e982351672025c11b822300662cfc1b483a703960bb40c98d7f10de2cc2499c235045a24cc16a4ac1873a2cf2027c3af156212ac202804f15812b2613e827b152e2ad459d4ac18f121bdc5588ab9152e2ad455fc67916752ae60878080956b2cf455982fb023e332a559c67316952ac6211841b152e2ab66698b408397076c0f281e116662cbc598834303952aae1a18b3c954f1d5c59a4aa388662082175c09705d5045608a82f304e6108c7a44aa189022d0254ec55719e5215e2f88a9d10ad2a7e597852b16912a76001800f1a51299613c8b3492d704f44b54a2b8cee2d2a4c9d14f12d72cc40f08b3e923b09c467b8b34922b17dc1d784b90819244e1648dfe91b70df405a81d291371aa444d48cb89ea485245dca61173122de28d86908a4b149468b48b382163582457c37506d1229e8138348913f238448e814b1325061e2b5818691371aac3568a2a91233c745e4488f911e2f342398b46911f11d42378b4491030d84147487d875e3c02437cd5b0511219602c815c90b701840ae485785e609dc382485386ba0d22428cd31093e20a600a84049017202c13b827115cd202e61c827d15f11fd64058851105209dc13f8bdf0fea2dda414c82904ea2afc3fa8a9e90532b044148aa3034a232a428cfcd1fa12126352824a908309c413b8af2905f21044174845983609dc569484384fa09c456a4841908208040fe8912908325ac0fd8914905f236c46a81ff117d202e4058fc8904f050c0c9480b901609d4558453f905e14fc413882f0a7e2b9241ec123230520be13d827d04e22bda413c27515c12096090882180ae022a40fc121011d0d8e1b9913486530ca41c0836280172d9400546198caa1862404c44717ed1d96437881f10ca220422380a1013602745d7876517ee06945af47658142026c04e8baf173918662b983ed22f518362238c7a82fb026c04f8dfa801722240058031005a0074017817d0a723ed20bec61901c605f400e80ed0c1a087c04d809d039200b4299815a82fb14cc00e802d02ae183407680e30c32087442080ef0136027c01788a7101205f435386b30d6e0c9441e876482fb183407180ef064a18341a98619003a00b40ab88a710122104071808b01da0874005809b005e02743b2824d0a46146c28f8e13067e20bc5e7880b155a2abc55a8843157205f454b480b84ee09fc5dc4765803a038c045809b013e0b54413880b10321d92404c0ed01c6087404f8849174a202441082011049209e04f809b05aa02745568aaf104e349c54b48418822002a40cc2b305622ed230cc5370c31203e1b988708dc7196465f46199ee6002c208889d0c56211218ec0a1013e3ec2163c4252005002e00580ef01c6222430682c7063a0c945fd431d905e206430680e301de0c7413e827f00ce028404d8091003a027c017809d049218646258c5117fa313c5b98c4304ca0d0c25883b3084a040c2f68bdb189a101c0ef82ed0dc90b1e417827d04fe206430680ef01c6007404f802f013a1adc35386e3058e0c741248bfd18860d8462642c784fe03b4071809b005a007404e837d02aa085c42082c710b6203c40f81fb174e2d9c0d18bf0908303b407182171082216a425cae91729210600e802d02aa09f404d809d101e207c0fd883596c62fb40d18ba08dc71afc371887d10ad1b8e13e827f00ce03bc07180a10136024400e809f005e027418e82490c322ff46278b7318863144132834309620ecc081803d1c622f6c8778c4d111e077c099884b05da0a143714823849a0b5240cccff0c1a0d4a30cc0ef01c60074017831d049214fa306cfdb10aa3d9229fc27704fe09f461b453d8d5a07fc887450d8dfa00966aa91a68017143401780ef04ca20d44118025245a03c404d802d003a02743388f730c1a206429f853d02b6210400585bb0392214c30c4841908218ac44d48198c1a3f6c07880ef245a19c4017826501da038c04d802d003a027c448889323f215dc2b9821d04920574413881910a1224e32a88b2912300bc077826501e2038c275800b1082224c457889f062a1364588400b8016224458348b39e9e0f948bd4895865621c2005c09f112a0284637809b013a17c42f7800b1805225644a85f10bde316244acc7f0be6316a448c5f3165120d62868835104521f604f809d065633ba429c09b013a2b247e98860906b03bc07183251fb63dca286c823004a03bc07185c70c0a14341928fdb11111436306922d013e089c2868835117a2114448885306220a1c584483599fe1b4419f86cb0a32384a286c5c70d3603b4071809b005a027c04e865723f20b5416d85e31d120df44448cff067e365442190351c2614344538ab9156a2a5c5598aaf106a2ab241ec2db0491206604d809f013a20f443e85f31616)))) (q (q (q (ReplayFast.packedGroup 6 0x2d0c2f98425236e2b2e1788b3e8c4b03cc59b82770c4a2d241e181d515962d1404c8b3f1e561d145e48523165d2f26178833b04ae004c6a24bb59e562cfa565c4351595215e13b82f310ad2b2e1de80f3166e09dc31280fb01f229a476685ed15962d04021842b01021bb469e826f16722ed46798f2f09fa063c5dcc23d05552ed62e786410c052b2e07d80e70e310f0e0798b3704ee03ec07380d30c4a2d242598b45078610642158b410e33120427443c397322d2c0698625169212dc5a183c30dda12cc5a283bd010200ec02184351682120477f85448c4b03cc59b81d503ea07bc5978625167d097606f80f3166e17cc25b825d169207d456543c39a7a1c8406f80f3166e0f0c2f6826f04b2097459c822300261c64565cb2f128f0cec59f471983aa03ec07c81f103ea2cc45a484b3168a0ef432082ab08d60d7c71c43c381a603cc59b81d5167e0f0c5a481f503de2cbc312d06316650f0e2598b45086a3b3211bc111021a059e599804f152d058608691ca81e703cc07c8a69176a2cf2079c0f30e3205845a580e70042022c2208b6c81e705845a58b2f152e07dc07983c282c32cbc0b080f9046e098c0b383370e322a5c0ba8b33167a07ac0f78b311e162d2459f862523451c660ed8b3b0e13399c5b2423781ce008466a823701e62cba11bc22d046a2ce411b816101ce2ccc0f58b3106e22cfc59e83610e321c22469c42d021e12b46d5470996722cd459d82d5055e251a312c7170e3e356c3c48625044608b411a8b3516720a2415682af1e6a2cea312c265231a17b45a184b716010f0e5998b3f03de2d240f58b3102c203e4312826302ce0cdc5a58d3f09760bd438e87090ed204341e1462596662cfc0f58b3102c208dc11a8b3906e20d8446940f3952e05d4079416182c22cbc07380f90c4a2a5c66a80211556098a312c161165e03e459e8bc906861d5a0b0c0f915960cdc0b08a970c4a07dc0ba807b16962ccc5e481eb03de08b479d8f0b169246342f68b43234612dc5dc4acb81ce03e41318021045a33545e48a9682c32b2c130816103b62cec13d8b3500aa09342e391c1198a2d92565c0e701f22b2c13248dd86422cea312ca9701ce03e413e827f166a2cf459d875706862cbc0798ccb1665059e07c8265231a2d0c13183370bda07540738625152e109446e8b49096e2aac5978167081523760fa81ef165e03cc599462599aa389402a910d0c4a23725e4c27d16692ee638f878908152e963e0878483ef2e940fb8b32974b03e45348175165e2cf45d28b37176b0d0c8fe4ba5973205d459785231686042c0ea8067167e0bd40f88b31012a35643a28d55174a3cc4206807b24312e962fb874c83ef07b40fb8b2e973312e425d8b431103147c5a4474d8a462d0a1e1cd8b167507de0ba8b33167a039c07c867519962cea079ca9702162cfc0ea80f901e603b453481f716962ed41e1827d166a2cf411687571e7e2e9419f83370bda17ec5a18691084a2e645a481f316623c2c6d68f430e3e338c5a087890de60ee403f850500121f842038b4709623c321e1cbb503ee2d2c54b810b167e075407d80f900ce29a45dc83370fbe2cd4020826904c646f403e85ed0bfe088c59c86ed0de2345c5a182ed15ca1d3474984b7168a2d241e181f30c5a22045984bb9952e042c0ea8bb9166a0104585807c977307dc5a58a9702162cfc5d28b43084a2e640428b490dda07cc38a8dad16612ed60fb8b4b152e2cfc0ea80f916760b9c3e1833707111f0e54b827f167e0e3c173810b0eae2cd402091fb055a0abc59c8235194e327c1528b430bda19047498b4483ef2da454b810b03ee2cc40f98b4909762e7459f81d501f203cc076806714d21f0c13e8b35167a08b43ab8b991e7e0cdc19f8b430bfa1a440a283b9168236347a1912f0dd91f0e5a484bb0f860cdc3ef8b351a822ebe8de809716711f0e59f810b03aa35343b48d8a8713042c1c7827f0f860e225d2c0f90bfe3cea5ccc10b03aa039c07c8425096e1e0c17382ed16762ce4292c2bd064107de5ce81d5152e02540fb8b430bde12e421286e10e1209f41168b3483ef07e40b0817903ee29a42928133173a03e454b8709095e12d45a38b4517320ef40ea80f901e6002c54b8a690eae0cdc7a18b4100c633248a190270bfa4272384c133012a075407c8708973b0bd459f4b99966a010413e8df7172b0cdc1314ad5821e36aa3e3c00b167e190e17382f516762d2c09484c31b79076e09082f904ca076c66a41678f0a338c0b341db965e013c59981db004600ec02a80570c4a2cfc7338b41168e109c0278b33022601a4090808f08722d0c25583af15aa1e043c28d550ef21f0457283d5167211b444786430f8e11a45a485431b4d2b2625483b10895013e0278dcd166a2b245bbce67168d2dce21b8b9b198d2db63398b4696d319d459d4b678e961e2482e4aad966e2ab45a58675167633dc59a8271009d2b0621b8b46955b2cdc5568ac116752d9633c8b46958309d4027c11f1cce023c6e68b4708722cd40278b42955b0bec08f8ac10649013e0278aac96c710642158417076a2d02594c3610305097e0f2806906762c6c6ac8d450e8a004c12f4b1b801a003c6d84b118bda10642088b4300da366a2c3c2e105f22cdc59f822b0676097c38d8d8e80532d2c07e80e9095e12e425d84b5168e) (ReplayFast.packedGroup 6 0xa2412b830f1be101ae5ce812d006a29a409e813f02822cc404a833912d601e45a582fb05fe0c0459d8b3f16722cdc11b836100d60a3c5a1852b169230dc5a28fa3096634e2147c33900f22d2c1808b37051e0bfc59c822b173a007c07482fb16760e2c2f98258871709cc66a8a96851f0ce403c8b4b06022cdc035813d16622cfc17f8b3906c208ac17d8b3b046e25ac07e8095173a04b401a87430e8a356c3918d59051e060c258862d089d01e619c838b16760bdc17c8b39166e16143a180790bda09bc48e8277152d01e62c2874306720e2c59d82f9166e01ac09e8b31167e0bdc59c8361045604fc1b8896b012a2e7463d8d7f0e9e2d0c2fb8fb7123a2a5c03c88fe8e9f04f409f865b19f21b3a2c2c13d16620ce41c58b3b167e0bdc59c836105f22cdc115896b01fa2e7409680351ab61c8c14781830c5a18bc227c54308d62d121c5c141027e00cc534838b166e113c5a18afd02d6099a227c38b166e08dc2278a9704fe2cf409e8b31027e05045ce80330686316c133444f867203a4723438b84ea08dc2908b49097625ac035813d166202545ce8d591aaa1c346928523168617dc7e28fb686730ce459f433d8a422d2219ccc4d166e01ac09e8b31012a04fc5ce812d006607842c2891515fe1c9c19c84a7099a133c264870f16862d245a287950a8e3e8c1d98361174a113a19ccaff0e4e161448a813d1662313459b8141027e00b40198a69067217b47378b43067a310c0f08b9d025a00d4115836105d609bc0c184b10e86150c5a28d5b08d618b4147433d81e609d413b8b3b15ee2a5a19ccaff0e4e161448a813d166207846268b37028204fc0968035006631fc6638339168a32fc6378cdd1672150c5944339806a161448a813d166207846268b37027e050463f8aff0ece1c9c096803314ce29a43a78c6f16720d841c5869103060cf419c85c120d91d3e0358a690c5a1a4431f874e998f161448a813d1662313459b8035027e050463f8aff0e4e04b40198a691692331c5a28fa306c2310e59c8c4318dd331e5988cbf08d611942b4855c997f01ac31686410e9f1d3c59c4c7f94d231fc5a484b3168a30de61b869098ff29a42958b43197e12c45a24aff8b0a245409e8b3103c2313459b806b012a050409f8b9d006a373c63f8b4915fe12ac2958b4295ff00d409f81410b0a04f459881e1012a2e746268b3700d624546e7802d004e03cc25380ff18fe2d243a3803314d22d1c6e4812316762a5c1398aff168612c45a28cbf0bda09bc59c864118dd32fe3388c9f8c7a1a4257fca6915fd31fe53484ad096e2d0c57fce6f15fe3eca48ac027005a03cc080816701fe130c5a34585827a2cc46268b37004e00b40798b4b122a04040b380ff168e12fc26084bd16862d245a285470b092e963168c6f167116167998ba50b0924565a5813d166207846268b3700d602545ce8c7b1ab235542918b43122a3cc45a0841922fa109454b4c7b827e04f425d84b9169233e45a14c6f85563ee41524c4d9556313262dca6918962d2c25c85ed012a10944c986e098b32d1c78a812902462ccc59d8a9702ea10948f24c51806609925cecc51167e0cbc5ce8a6905ea0bb45a58b390c7e4272628c85705c231360198262973b31345ce8b4a9267108c4998a96989b0b840198c4d05562ce41768b3e989b00b4170802710ae00d400f803314d244ec2808265189717ec3484c438c7e1a4261bc4c90c7a3cba601c1e9167d2ff619690fd22092fb625784b9096a2d1c5a18b4501421fca1c4cb3303b20cdc0718b3b01e601dc0ba812b167e190c1c44b0b83ca05d45f68b0b17f7059c5f8c42d00fd2fb60f2806902ce000c00480050082058c59a871f1a923cfc3c485ed0fc22d0c2ff8b4b17bf12bc17a8d5897b709cc8cd4bc989be11b455685b69737133407982fb00162bda556c5430afd1f0617d8d68893f2cec12ec6751695096e24f840483ef34947cd40f383ee03cc12d842d168d03ce12d8b4701e612b45a4825d0e0b147c5a140f381e607de54b825d168610e45e440f383ee2ccc12d8b4702ce03cc59b8705012a000c0068b3103e22cbc59f817520be39c2382c25b168e059c3e080f3166e075413b8acb0e0907de12d8b4702ce1f040798b3703aa2ab40f681eb152e2cbc5988f0b167e0254178833b0e0a351c1398b3d03ee2cec83c8b4a82cf043c08981668f8317b412e8b430f822a5c21c825d168603ec0738b9b082d1f062f6825d168603cc59b81d501f62f6c3e084171d9a0ed45a28b410132010c13b8daa97b703cc42bcacb166d1f062f6825d168603cc59b81d508622d0413b885700862d2c6d5809701322ce482c8b4484bb03cc59b825d165e2cfc17881d503e22cc404a825b168e07b4599811303ea2d2403584ab1b9e1f042c1c59d0b052f3e20d8e2e887b106421f8e0b1681097659f825b168e097459984ab022603cc59b82f10be6097a12ec25b168e12ac0798b37155a07ac54b8b31167e043c401425b84ba2cec12d8e69152d097612d8a97009e2ccc0798b3703aa09d41728111179e106421b843d16862d042f983af236e386c12e4bcf84b62a5c5e4c0e7011d18966718164878736a4599425b81e62cdc1e1862502162ccc0f68b2f167e096c5a180fb01ce365a12dc33b04ee17cc2128d99002e096a312c3c301e62cdc13b81d50c4a)) (q (ReplayFast.packedGroup 6 0x2ccc0948b4706872cf419b8343165e2c2c59f443d866e05ba1c5c5c90bd10e2604c8b44867305bc1a0904285fb2a5c135c10b166608dc59d8167168e03cc59e8225873a32d20fbc65305bd076e3bf91a682d31094780414783ba3cb207ac00b01e61fcc5b4406b80362d2425b8b4309662d145998a9702ea10d42728481168210ac46b402982521f0200dcb33152e05d4014806b16762cfc03a8b4309622d1406980df00e62cdc59e80f501ca129c534833b044a2cd4190801b05963f3c2d3848309d500a600580f300520bec6e4406b80e601aa014cb33152e2cec03c84a701e603fc0148b3707122a5c03c81750f8501e6180806b966e00a68038b3e804f29a401a8029168601e45988143028a009c25384b9096e12c45a58b49168a155c64f846a804f01e4598806b165e2e740968027005a03cc24f8b4902d207dc5a58147099e03fc0ed8b471e2a37440918b3316762a5c0ba902483b7076c1358b3283b700a45a18ab103ee2d2c24f8b4903b6013c54b806b165e2e7403481690b0e051c3a18e1c83b707dc5a581db166e127c5a48027005a09ac599804f22fe2a5c1398b3a84d705a40fb8b4b028e127c5a4858703b62cdc0148b4300d62cbc0348b9d003e076473e8d59152e35541c541f782d2127c5a4806b165e076c59b8587173a00a41358b4282d3076c59b8029168601ac5978b9d02d20bf41358b4a82d303f40ed8b3700522d0c0358b2f025a033c0b38237168e2cec2c282fb05ee05a45a58b390e3a17dc0fb42fd83b62cdc0358b2f173a04b417f8b3f1672079419d8dc484d717dc21e41db86722ccc0278a9704d617b40358b2f00d2076c17c8b3b046e2e7417e8b39012e2cfc0f28d591aaa00a45808b428673076c13582fd1672025c5ce82f9167608dc0358b2f00d22cfc0f28d591a9204b400f8165152e2c44046426b83b60be459d823700d62cbc59f81e505fa2ce404b833883b7127c5a48079166205140a1806b165e2e74096803314d2161c0ed8b4b1896051c13583371a8a1d0e0f28b3e83b71d0c0148b4300d62cbc096803303b62a5c2118c510bda102c3c28ce304c60cdc7cc8b3e83b701ac01981db10dd1d9e2cd84de8e87127c5a4858700d62cbc013802d01e62d1c6d084c1166603fc0ec8123152e05d424f8b4900f22cc40148b4300d62cbc5ce812d1a621e0c04c841f168a2d042ab8cc28b0f009c01680f30202059c07f84c1168d127e03580290af601e459881450a5910f612f8b3e828f01e459880350066025c04c8b39028e2d121c5c43d01190a3e32091ea84a317dc13a8140828f132432082ab032211aa0a0ce9d04a2103203cc079028e2d2c0358b2f012a00a45a18b9d004e00b407982fb122a050407f8af7024a04a454b8b33168e05d42558d328283051c5a5806b165e077c04a8029168601a45ce84a70992130c3878b45168e1e241d98933080901e659d8b3f00f208dc0a08b3700d62cbc4018029168601ac5978027005a03cc25384ab01fe2d1c0918f15152e401c5994079846e051c5a58141166e01ac59781df00522d0c5ce812d006a03f417f8b3f16720cec1b080790716060c2588543168a19ac235414796d2051c0148b4302822cdc2fb806b165e0bdc2c38b38828f00a45a18141166e17dc0358b2f051e251c0a3428f80d62cbc0a08b37128e00a424f8b42828f00a45a1806b165e04b4013802d01e604040b380ff168e130425e8b4910022d120a0c033028e050411b903b167505060bc8147028200cc147838a828300a45a1806b006612e45a58301028209aa24fc4b9071701ac597809503be04b45ce8d44828f05e40148b4300d62cbc013802d01e6051c18089150716129c25580ff168e3c5462c812902462ccc3768b3b152e1c546d68175066e1f0a1c5c06b005205e40a38301122a2cbc0ef809500d22e746e78ce30716363a0a3c5090c021a2c0a3444f897e2d1a014c44f166e01ac59789470051113e2278029066e00cc2ff8d6d093d1c6e2ff8b99169516160358b2f005a03cc0948b3f1b7a0cec59b444f80520cdc0358b2f089e00cc133444f928e2cda014c06b165e2e740968029094e132c26284bf16922d145a381e70132059c6a24029803e113c38d8b47005242dc54b402980522cec38d8b47006a113c280841700d62cbc096851f1692079c0b48ce30b0a05d45998f151b51161611b85ed00d62cbc5ce8a6923122cdc57e85ff02862d2c59884bb230d00a638d8b47006a113c20b8027005a03cc2c281290fe61f046e080288e3722040b38035089e105c2f6850100d62cbc5ce812d14d2079c2568d45012a2c6c5988b3702862bf2227c71b19c61bcc21c8a970e862cdc2278b3b08621d3e7438b40889f00cc079858505f2113a3a1c439152e1c6c67186f30e3a349420c8b9d0e521d0c59d80d30b091d0e20c8b9d04ee001e00380808e5309cc5ed8007800e095a38dc06b165e1c6c0f388808e3701ac597812d02d116160358b2f00d22e7409680350b0a0be417b8b37167e2ce40f280971b3a35640b38b47086a105c2f68f990e363e6a2c2c06b165e2e740968027005a03cc07f87f315ee04040928b47152e2ccc0ba81d902c6351c67180030de62fc2227cbed169617fc132438b80662e5219ccb9d025a00cc6a2828f866e099a0a0c32f212d01e639487690ea61c943a2822b0676) (ReplayFast.packedGroup 6 0xd3459f81e50202009c079880304be0d3c59885ed0d1e0cac0c98d19042215ac039851f1f0614e41ae4073809e2a5c0038125167609cc78a806f02022d0c296842304b2155c1c44071857a0c7a037c06f14d201c459b851d1a2e35b45718071809e2a5c13b800700de04945998129168e148c2908b43169212ac0ee8acb00e501be3a680750dda2cec0388b3705ca17cc290806f169101d601380f302de2cec0388b37066e0cf4172804f152e09cc00384b700e607745998f151562076c39480091cca1d2a039c00702020502038c02701e62aac0b7406f896e1dfc0038101009e2a5c033840b081a108c0088f150e5a1e2a003cb3f00de001c03c8b4280df01c459c809f022a2d1c0038b4300ea01bc079807301fe0bfc515407380de001c5a18115168e13345154071822a2d1c0388007168601bc0398b3705ca013c54b8273046e019c04b82eb1ab217b4378822b16820ed41288fb3145509460278a9700de01cc59b8273022a2d1c378822b1682001c2188b428457010c2148ab8822b01c40038b4300ea01bc0398b3705ca013c54b8273046e019c07984bf04d6002c07f82ff1672025c08a8d5905d61bc42f68e8719922d0208ac00716862cfc03cc1e503d22a7a038c071165e129c0038b4300ea01bc0278a9701e62e645a58115169212b42598b47168a10d46a5807907850456003870480e31d34003c07101ba001a038c04f152e01bc11b8073166e0b9413985f3080d001e08a8071045612c425b8b45000e2d22115c06f00e62cdc172804f152e09cc11b81418be60502003c007168e13040278a9701e6352c1158419083e2bd455084e6845701bc0398b3705ca013c54b8273046e3d245a582ff0be62ce4137874b1a7a1e24376840900122f6a08ac06f00e62cdc0278a97165e04542f68425167e09cc19d91ef0e8e34f467186ed1f3200145ed411580de01cc59b82e5046e04545a584b904a104565978007168e01bc0398b3705ca013c54b8273098617cc212887b0f2635ec6a78b451692006c2d89059167209bc69e86ed1d0e2d0421d848109cd001e200806f00e62cdc172804f152e09cc11b80f3022a001c21184ab169608ac59c809f05fe03fc0388b2f0e86201c12c422b84562cfa12cc0671c3908ae0398b370456025c255804f152e108c03782e504e608dc0338e1d0956013c54b842300de01cc59b82e504e6096412b874b1a7a1bb45ed80091cc909660f2825880e701cc180826b969619d4037407380e603cc1358b471a962d1417982d916850bce1358b4700e603cc25f82f285b309ac5a3807301e60b645a484c105e7002c07f42d984d62d1c039806f009e2a5c079800b01fe130c5a585ef05d2300c6bd426b80de0c0c55f406f80de2cea12cc33713262cba112c3431665076e2118ab882cf2c24599406f809e2a5c00581670bda01bc1128b370b0e3cfc12c8b35008209ac5a185ef084a2d2c04084c90dda076c5a2426b85f2013c54b849f089d08960b3800b01e617c42f98b4b1686072e17d82d882cf013c54b816700e62cdc13b883f02ce013c54b8073166e09dc03a8b4300e209ac597802701e62cfc8c882f103ca101c3a484ab16122cf45a382251665059e005804f152e009c0798a690396059c13b827d166e2cd459e8dbd05f21f7c11684a7067e09ac1dc8b4105e62d0c5e98585199a2cca179c4cb0d9d059e0e58b4b009e03cc1798167166e181c36d8dc116720bf404b826f167e1d1428f8b991e562d220b3c2f30396002c0798dbd094e10545a1850902ce2d1c25e84c10f8e2d145a4804f152e02642128c0304d61b820b3c04f152e1094005802714d2059c3848b35045a0ee45a0843d00861e2437b8ab885e7002c0278a9701e60bcc59b858705f23cfc59a82590e122d0c3f9849f168d1c260278a97084a01042538e8e85e7072c5a5804f152e03cc17986db1b822ce417e826f1a7a1bb43848b430972101a384c04f152e2d8c0278a970102010c5a083b50862105a36dc2f30016013c54b80f301fa129c12c840716861fcc5b64407884a1b6a12cc04f05f9072e005804f152e03cc01482fb168e03fc0b384a7099a13242678b43168a2d246d780991aaa19b40378e9300822cd479f8bb5166d01be0278a9704ee09f459b8f3f1669013e03785ed0eb61c240278b3a80df1d6c12c8b4303962cdc2f987c11696002c03780f3009e2cec33c8275168e130c66280ff16820bfc20e8b3916ce09ba027c25916861f045a5800b009e2ccc03780f300520bec3c38b4701fe2d140b384ab0842133c1d98b49080e16746aa87a109be3c743e1c05719a9072e12c8b430f822d2c005806f01e60c047c6875b01fe130c5a381cb0cf223723adc12102462c3a12cc7c116962e6c59d825902462d9212cc7c116962e6c59d84cd0016013c599806f01e603fc170830105fe2cdc59c8b3f04ea08ac3e185ed04b21d143ad8de7166a19e456086868f871f045a58b9b16762d940918b728f8319cc5bb452585ee14921c2c38503251e1e26482fb15ed10f6255841b1c11001e5a18b3705ca01b40b384a70cee2d2c26484cf168a2d2404c83b3126634ec01380f303ba079c5998b2f009e2a5c8d387870f12349437b843d000d1cb60ee8b32893f127c2668ab2893f127c079872c8b0f03cc24f8dbc870b0d7c1c2458582ea2b8224fd071024a))) (q (q (ReplayFast.packedGroup 6 0x408a403c80701ed210e2c990bc900f196465e48039006287c40389ea8eaf413c7df8fef06021d5a420c56f1bdd20fe2e38ed490631a6c7ec48078c56258a401c62912c520062b4865508aa0f8425147f3898613b23f6c34702dd1f7e2c8845f01fe061e2ca81868c9b1994742864d0ca632ba3e3c5150dc91f06092821e8f2b199475b479380c2145467e815a8ebb308c5f0817515f11d6e62b836118c10a6e223829b0c611d3e34b8ec68e9b194465e471b8e363daa1c5c64f07151d2e2c98f6a8e9301241e991c301510cf6036833c8e8f054c28a91268e8b12ac73e474383b2081a396c17719751cae2c6866d0d8d1ca61f291f68e371b541d383a522fe1b22384c193033207cc2ad4705964211c458f46f5969e2f9a372c0611dae0fea370c0e91c7d1b6e0198037218a3b2c1fd4675856a0ac46234643926228040a588f88c4b046406445ff894a15a4235849c81a71e04377840501a601fa2c3c4bd08c516162378dba89c712cc6bb449f83b612ac7ef444f80be016c0e8444981c603b410e44099d9e344a203c13703290fbe09b81eb03290f0e08c805901890e2632582dd070b13247d643438686182c3088970868725cc30e8984801b4144006433d90fa12e437242fd80aa0232179cec10bcd0bae329829906ea0b72172c841160e09f4620427785ca211413b859d15dd09de61f827715e10b96421827d04e22c142ce8b0285b343447c5813d1e8a0d3a139c3ef206109be2e3886a84d70df40e6425f9ffe0da212ec0350046055212cc14b1259095e05084c71e49094e5f18bc302e62c62128c1eb240108de0f98d18844b0cac5c741679f1a191a0b1c6d906f63b420a0c5d51eb904ae0f58218822b04a466740f58cae17a2079c6530532192a072c0390bae0a8422c8e4a81bf0ddc34e8e6a80f31aac34b915a80eb196475e4073895a07a43c5406f86f60ea2035c0531cb9013e256810908e2151c0c0872b0e4e1e5437f8449001202a2013c6b51099006e2428ee30046432a007c1131cb100365258a46800f01748a14005890e3cf2001c00310ae0014599800301be001c071804f152e03cc59f82e70c862cec5a38343004d00160018007024a2cec1738b3e8007001c00180731686003400280791e2900360728b3b009e2a5c139800d166d0016001804f01ca001c095800f168a2ccc0398b4300de2cbc0748a97022a2cdc00286ed0e2a34f400d84e301ea01ac5a5401b9d9a17b457d8164801f01bc597804f096a12cc00d40059666045459b806f165e013c54b817501ca001c0958b3b00ea000c0398b43020201f40078005168233242f686252311045603a800701d22a9c0378b2f009e2a5c0ba80e51676001c08091cb0dea1d7408a8b391bce2cfa08ac0e5167601d400180731686329c12e400d81ca2cec001804f152e003453240e58006001c09480e5168d01d6001833700ea2cdc072806f165e001c0278a97168e3c540948b330fda2cea03ac33701ba01bc59780070202013c54b8075166a03945a38f1502522ccc59d81751f76472a072c073168601e6256888080eb001c0748073168608b438d826480e701bc5978007009e12ac25c84b7168e3c5400dcb4b00362d22006c22d000e03a40278a9704ca003413f8b3a801b001c07480f302522fb45a38b4b095617fc5a1400380de2cbc0038101009e2a5c59f81e500062cec0928b3302ea003403a8b36801b000c59d800d167e009e0278a970fbe2cd4020800700de2cbc0928b3302ea04a45a381e50202019c8de8b3915ca1bc45fd4003801a013c54b800304f209cc08a8b35045a2cda001c0070202013c54b806700de2cbc59f81e5000635643a28d49004e2cdc19d814100263e62013c00d009e2a5c0138041166a08b400380e904c5009e006806f165e2cfc0f2804f152e019c003810100061e2c37680e9004e03cc6908b0916663c543ab82251669003e0278a97008601e2001c00d167e01bc597800701d2039401380970132000c0078b39168a01cc59a822f20c22d0408a80790dda34f40a08757166d050619d8256822b001c074804f152e09cc1318b3680f3001c080804f152e009c079822b00fa3c540b34073801a01bc5978b3f009e2a5c13c8073166e0cec4184073975e00360378b2f167e0794003810101ca013c54b8027066e01cc59b8115012e02640068b39168a08d40a08b4120c22cd403c8b471e2a04a45998b3b02ea058a03cc027012e2ce411a8099168a001c0729061166a0034001833700de2cbc03c8b3b044a1bb438a8f98844b013c54b8279000e0404711416382c634ac8e54141822a0034001833700de2cbc0f280070202013c54b8141167604a40928b47166610a40ba8f4100fd050608a80951662003419b806f165e0794003804f152e009c07986791e2a2ccc0ba838f02c635cc38e819d0ed20e1208ac33700de2cbc0f280070202013c54b80670f16356437687371a92050403c81150e9e2cea0a0c06f165e07940038101009e2a5c033802701e62d1c78a812916662cec6d6838f1d062cc457488b2822b01bc59781e5009e2a5c003810101ca038c0138a6900f22cec59e833f022a2cd40208279085a36aa08ac22d077101e6003804f152e0494112407380de2cbc59f81e5000e04040278a9700e601d613b874880e7013c54b800700de2cbc0ba8b3304a6) (ReplayFast.packedGroup 6 0x24c604e9084906b20d40d2819f16ad248e57d904b1492187c4ba485187f60fdc32a8fee84b717ec17e401190a2004412d42258aae089247ac09301322d7a12fc6910aa6131c8924225844a097c68c462f8c5e29a2055c4a908e2137c6af80aa91e73d748bb46f580da12e46ab45058a0a140c01c45fd969e1bd447a8b508bf7015466a80e91e7610fc11685fd0bf647022fec5fd00aa335407488f31e7523d623a8bea8bfb015466a80e91e7610fc11685fd238123ce116904f049923c626c867b0cb60f142bd8c3491d7414c42d85e891d3125c5f248c581e6132475a48c380b6093243cc51502b121ae0ba81771711217632985d7052e191a1b8c375053237ea12fc25f06e120662649194901b027c75047f181ce03ec27647cb8d3a38d23d5c37306d11cbe40c80028d771b248bf86ca80fb00fc085817700f9020e20f80828b13025c1718d588a7b04a427640839c5e010c041450b89923eaa1ddc58920a90e561e490e484b32ba449c837d06ea0de41dd853304b2274c4ea892713ae26f447581fd0a1509661ba837d077614cc574893906f21eac12c895b12a22564468882f0a15096618a839504b214f2310c6ab0d5a27121cac9c703fe14e431089be84b30c540fd83950eda1cbc0fd82590a721aea12cca0704b2344a35dc1fb0c421aec4f1453d91d223d429988f10a791eae1be891106fa2ba449688c304020eec29c86211251168e0cc81972156051401a80fb082e14b21ddcae912720df41dd837506f21eac4e68935141e05ec4ee8a1503fe1f2c3e485a309b627b4298807914091f2e4e68935141e05ec3d9854d0cfe3d4a3d5c57b0d6e1b2a3b2c1f3032d1aee4f289e111da07fc2854621862a136c8114617876a2ac420b440987ca25ca1ddc61715d224e41bc83bb0d260dd431088e911e623d447586ad03fe1022310c61715d20dd435b8621138e1aec3e58eb11a291aee1ba8621127227141dd87ab1132231429889c28c43185c574893906f20eec34986ad0c42275c50381fb0811188630b893906f20eec349862113aa405433c853c8c4307f435686930811185e1be8ae9125a0de449383bb0d46086c461835d0402452c5d4853102b118563328e848b43047c34343bb8016452c1dd837d101a18542d083bb1de218844ac46158b4218544688ef10c2e24dc47c46158296185212cc9fd04b223d2310c617126e280230ac37d122216847788617126e24c22d0c5a10c52253a1ddcae912720df43f885a102921a8c1ba83790d8214c43b283bb135618844da43bb8d820de41ba837d12722ba435181490b421fc43b2853109ea145c1dd83df0d7618544fd89e68d7721ac0cb90ab01f607cc50c893d082d185627a82730d82145c1ef853110ba1aec3108879204e3e1c30a8af52089202681380390bae3e1a1ddc6c106f20dd41be893915d21a8c0a485a10fe21d9410d84f50a2e14c449183bb07f2007c02e8199101226a431089f493531ab4349862111ee455c50848098d460df41bc892906ba29821ddc3790fe21ab457486a312720df436081490a620dd42d087651246086c27a8517006a0edc0cc83bb100626a44f289e31252277c0ff817b101126a6349862111ee28448ab89f49247273c31089d88777052436084f50a2e0dd449c837d06f22ba435185a10fe21d9429886bf076e0eec322866500191d9610d853110ba13d428b91671db60fcc49189c1245a1d92491c21b0a6226cc4d589b1135a0d5c49189a903fe13540bd8bf3185215140cb49c189ea409c7c38e131d822bd40cb80fb03e6105c50c49378d761afc8b78f810b8e3c6a492c10915dd23161ba8627137d1fc61ba87f10c3627223f8c93906ea2714355837d124a2ba44e38379137a1a4c83d84d909b6183c4e089bf215a272a2d0c37906ea0df462289bd15d21adc5818937118a328c10087f10f9a1682581c37906ea31144de8ae90d6e271c65187f10f9a3ac48844b018e2a407a57fc02d02a92bee30d8a4895eb1a3484d4875a2de21d2453c0ef114d2bc60818f6c95df11c425487e695d31adc7274ae391fa24d40a58a0486cb0e041b249fb8c3627ea570caaf04fe2e9a565c69712b124be508892f03fe276249ec6bb15fa0d3a49cc6b71d650bc617882ed18ad23264648939040224f2560cf83157f148473b8eba957313f42c992252366261473b852d1f0619948644ab38d121a3c5dc4ab18b2e3c5a435c1430331201e0eb886a8c9b173c326474d8e9a201a16cc32f05b11cb60eb872c95570dd45ad4aa786f6445a550c09723fd2a7e0f78e54926700cc4994a9789623fa247fc43511fd29a62378ac894cf04a43f94a6589562f3a3c3c0a10f0d292e0948e42948f07b465a46338ae618ca515c5cf18bd199e2e98666943f040c8e449eb807a47b24c9c4bd1dc91cae369872a930b159c75f43c383760f0a41ec44110790fbe0d583ee92e7193c72249718126471a0cdc1f1033525ae08e921692c7106c81c459189fa16424a3c3bd214508d611a8ff09267007c670491d8b96445248ac32d22090efe1da83bf0a2d23fe25f8ddc91bb400480e48b38c8a192c2668caa911b0dcc8a2488182322f9243ec119205d21be02f8d0e90d7041444648578562476a38cc4bd0e31213617f86411d5916062c087bb0e6d16167f28c8a8a9713cc3ff90e50f7216142a5484583fe)) (q (ReplayFast.packedGroup 6 0x3252665c0671e0d1cc607c8730998f078c8d647df89fa1f7a24fc423093d274635489d08db7008436d4ae782222b9a007c1dd001d160e0ee8582809f078c0274cbf8ca640f2104c1dd04112d2e32790b0907720ec5a54b3fa2822cfa496ceeb12592e3607d8b8c94db0f245364cbd9ee24584869432785920c9a65dc8030c5217ec4a786a1244d289e29a914a8313062401c46898d421a7c51345098d1214224dbc6a1136d2e4e2798b9299732f6c27e8a572141288e02f80388c4717ec3118a22982f0fb460b4bf397e60b5a655c96b05bd329e08c82da99470d644d94c9f8cb21f2a642c3730db20d8c8fa8f6b0d9220ae0f9882a98b3171c62c42c7858e3fb25d7cff31fee2c622cac4f50ace156c2b08baf0b2a209a63fc1590005084e10980f698f70df44184c5f87c248ca62dd19f0b5e310e334846285f33d1417c4b9d9c02055a2fdcef10bf62fec27a869b0016171c48a8ee9173917ee2fd8bfb8c52310a336c9af18b61b222fdd14b1de21a6c351800b0b8e42b420885351dd2413c7df83230cda098458d910d1f0217ec35986bd0d7e195c8f88c3509d62fec6b380e7024e11948b58c5106ba065445d86291221316e180834e986f164c2b38f82973b2e741f18c36973b171c88685e324122e7262cc3ed246531462c98e78982f15d432a8edb23ee054460b4c4d8a0a156a623c65719d531163808ea50bcd310e307896090eb195c43a4c418bbe23ca5fdc0350046347432b8bfa85f3099417c82d6987f03a407e84ea987b189c82645fb8bf6179a5cec69b0016178c35e8b9c986f171c1f984fa986b13ac0938f3707512fb65f68c17a2e61a6c00585e30d162e72601c69b0b923ba20b3cf4502cd2fee0058b1b168e178a5f9d0cf05b52fc65988f8697db002c2f585e517d70fcc5a346a58d1a1a925f3c2fd22fa17aa352c6a50bc92f6e27e8186979f00dc1514b8d93f62e348234bb58a420d3a2b1cf631cee158a5d7c69d09ee1a4227dc69d09f62d222fdc5fb08852e9612c82dc91870b5c46182da973b21bc28b4b9b84c218125ccc2e700e52e562088322971f0dd48c7468189fe1a025c4c37d170b03042bb81ce94db15dc5364b83847a0aa25bbc3731ed638dc9088f8a96e71a7468241a9835215424d7c9af0d912db629989229583164c5604b698cca1b3a5b3c0eb01f6085a0c2c18516792d962cb80fe95532d94554847108de2e0a554cc8508ea2e12382c7051ff611bc23a8aa896cb2e1c6478473190d2bbe57781d096c731cc68c4b5f9d520fe251fc37d147d2d6e8a791ba905739cc0ca83332241032608d80c8901b20ac4064931905624c2282c82b0a0926ce41589b291e720ac4794975905625d2404c82b101121be415886e8d7720ac35d488d90562232453c82b114d22ce41588b290eb20ac43a47df90561f7a3a3c82b0e8d0bce41582f284af20ac12b46db90561b6a340c82b0d012d5e4158d4a800f20ac00343b990560ee25a7c82b20c100a64158028969720ac9174b499056440a5a3c82b1d812d16415909e968720ac9094b41905646c259fc82b18792cf64159184967720ac8c04b39905645fa2c8c82b0b212cde415913c966b20ac8a14b339056457a598c82b204d2cbe415913a965320ac8a24b1f90563b2a58dc82b1ef12c464158dc0961f20ac7934b0790563a6207fc82b01fd00e6415803889f720ac27d4afb83fe23ba53cc65919d929ce8f586c894db0df40608df503a2111488849e793ce292e30f8954947f196406082dc8e3720ac38d464d864628ac2db864c930b0a6487d80f2919320ac8c08a4b14f11e568ac8d7c81cb0394421879486af0ddc7e540e586ae03942a0435787761e5214fc82b0a0a430c01c40e58a661e5427b8567053e145c0728b0900ba2bec51f852f0fb2164c10d8985160e0d5c5398a6d14fa06944644b07a1f218f436740e5961220ac3ca84f70ace0a7c5c5869d15f603942e49167160d039657d879509ee2e2c2b3829f0a2e03941db85931309039641583f9182e06440724b0b90fe1a42583d13b0d212906199815490ff20ac6f4429f8f2a159c27b869d15f6164c8d98985031e290402f8059160e2c24175887f0b9e0a7c4de4b098d52200a583c5931f0634bc36586cf0d6e416477b4a418ace164c86687d902a925be33291968f2b1aac3ca8a430c5225ba2c6c58d1c9128fe355874b0f2a290c3548a410daa1b24332860f147d1e5635586a914821e5451f861312dd2c1633286c69573159c55c4b038b26489455f86651f052bee35689be95eb194c361487f8b9e199443f864695df45b40e94ae98d5632e2552c1eb0356085a530c12521011c163828aa490573f744154885875e0f4a415c82b0c522212524cce31f7928463298646940f1b543614a01883e30c24fecde31ed527ee2b38edc93eb12ac20249e18a86118a4ebc657241927560e68f390391274e32e880293970df4060865905bd2726067807e938f1aac61d49c583ba081a4e1c5151d490dbe150836e937301844dc49c185320db24dec69106ce47524d9c37322821c6a423c61d14891426346868f0c0a211c28449b18c8a192c17f91d4935b19943cb49ab87ca48ca4d4c93d04cd25d634d910b213d24f62e6822d0bc9212e23887da906b20d442549399272068c0d08bb09273000c0cf8b70926f39ec3a0856f0935) (ReplayFast.packedGroup 6 0x406a742c311062a238a741c1ef217939f614982dc85970b2c18f4c2b9856109456d4db381fa36ca737c1d31cde074273cc7c101f235c21fdc01f07f539ce7d790a89ce3290c0ca836a9c7703a471d4bf984d23ada5ebcbb115be05cc5eb4b1780ce01b458b4b9f94ce3ada49ccc65096e31aa46acf3f05b5233e467831311a909961f583dd04ca2c6a1d3c93917f224e47a58b9e874b0e941d34dcd8b96229a58fd16f0072091c58f48a79662373401c426582d60d2c4538264994f195c12383f30bd52fce6538bf29cb3337c72c4e6f83d61f02735c6990da21b8a734c32f213137b62e28ce087db0fb48fb4c7980c600e2159c2b318f122ce26288b297d72fac4c64167845a059a479c5e30bca018c4794d4f8aee37b21f8c3e107e22cc25dfc08b10150e966df83a493b7353c272472f80061cbc15a8bbe91c3276c4704e6582f6283a1a5c32f069539760b681ef223a14b272ac57502a626e48f9445788ae37d215dc32b1caa0dd415d89ae9cb308f46a54e5586563aba727c09f01360b6a724c68f11e5391e14b8a3e9c8b115c01c429f8ad6295c14f4e3fa182346271cc4bf21510dc671a886e830b06141b84e35806e424a718d14f02de0ccc8a64e23a41e46f45154e1d86ea0a6417580bf1c372f6c59f4e0b8cca180a304c665241e10443044e09806a06525caccbb1b32186c313860f13ce2e5450b437f84b20dfa6f4c5cf169136862bd8b6888b700c422d4bdb8baa2f6a65fc3790e35143e0a8850e867b107419e4c9588da325214fcde9053d2aae6cc8902930b160410449038daa1a8c65d8ffd1311231655586ca915f0a6465f8da11206008c4fd884f0d1a22ba427c0f3118a118a0c2c299130a213c5c784c9030937de8a888029be348d47cf4de9813a02842af4de786f63f2a6efc32b223a384a44bc585112d37461bb8ef6989b2cd46264dcd82d60d22055c1090155300e916838b18062fc26e4c16d1b112636345898d23e536e66dc8d171c6d2fc61f983e317e12ff62ba801f02a62bba209c68100721a3c209852c8a53340c1548cb1170608ec5fe8529069d2dde5bb90d09b8b195c34d8cec9b830a8459b4dbd86fa1a6c5054db187ce44325b9c6d516e536be32b8fee9b5b048416f4da789ae45244f24da38cae0b7a6d0ccbf00ba0baa6cecf4506d1366e89683689b33419465d48dd83ce23726cbd19f1da60a8c07e8faa9b2b3e7c6fa4a39858e110c4f34027804e28e429391209b1f396c2ac807487130a5c1c44d8b8d921b2c28c8c4a8a4f149c1a74a63a45a362252dcf67069d29464858447121128e601386c8946b294452d844714c528c65188a39088e28d26c4c66b0cd203fa037d07100dd32e67a68593197135f630f8976864f016c193476f847a29ca337c6d50cdd1a7e34f876e9af717140bd829a9353193c4d44d7792e632ea6a3d11b1e411dbe18a876e9a132bbc6a38d089ae719746704d6d8fa627da52cc0ff156229626b4c02101853586071808a9abf2ebc4f343f98d1617541fc85169abb192c322866b1e41310e621864a9973432465c4ac79faa2b1a516c6ad0d5228b26a6ccb10d91192632386490baa118a293c5270d95241e0cb81f30d95240e65f805905d5076e4838902808301040ed4bb38e5e2eca490c201124111567aa84549a8f01746a64a4d8b262da249dc5670a622b02490c1fb124124066a389010402250a480c9011a8e24ea500d0091fea10a45004a4381f20a941b44a3b949a28ec2238a428e0b029415c46038b9e3c3c65786028bfb223c38281730bf9355e7668e0d0c89243648688cc9a9f431c2514b8da1fe46d45c690749a9b2bbc06380e71a31352e91582d6920b326c4824d4783fa07ec51b490d921a07fc4804a298d561ab45144bdb88ae392a22dcbdb08b616426a2c2d505be194c5dc48978142026c55488969a83104c284454f8a9e00d42344bc7916e1812340d09d0d0200e2448cecd1f663b4a447c88f11222f1a69fc5cf1f0d30662148c1887f700d41fd4a45897e13b2482ca3b09b22912481c90309b22412483c4db09ae241a22dc45b01fd108e2118af89a7b018c1fc4d398ae6128a646cd390be217cc6464d3998ca17bc63646078986181a211cc65084631a2699c2ff054521fe3238649014221fa696cd6d0751120e24191709a5730e45bc82b318ad34a607480f90431349e15e915c9a27368c10c4c83807e00f40014bf58216082a58acd13085a109c58a45858b0a320c5fa8b18930325dc22389809a4b196481a4c839906106c58a4d21824e13aa68bc2fb0ce1345664685f318d9306620f8c1899d333a48544d13963210ac6434bf1968e2fc2687c9cb147e0bdc5dc445598a2415c22a818b007129b604f809b1ec1226644c902d029229b2682c09f01360b7267ecf9715f10e061c08d6a99f303a46374cef848220fa4cec1fd133933ae2e38f8698bf272c5308a3e96cb0b7485c82de931b054c0a88b468c33403c76a815302a218645a3424392a6090c4c64ab18b322d92370c6e1160d24b686a892c87832ac41e048578206215a36dc02f0db5160e25685828413044c104474582161d1258fc8f5163d26161ba8984953f049c54f4933806a24ca47ac5cb18bd18ce04a88f489f313e43194747837e144c0ac450f8a1e1d1a670c6a91eb10e261c48646999b019c6904c958a86))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47c62e8c2305d20b8c6368c57103219042368cf3200a404c2b48c39177604ec1178a228f772a74633812718d212b45c28c5d024a1eea5c2c3bd0bf20ba4171885118da315c3d088190de211b44f583050fb51eee54e8c6701b6049c63484ad0bf2040440086ed0dee1eec3d28bc8900301dc2fc8800953b049c63484ad0bf22a743d086f115e2317408d812502422de457c88019002287a578c2e718c12b9e13f89ea953b17e40938c690202137c2388a9c953f049c63480e1153b2de408d84ba90a317e40938c690202137c23685b7024e31a4541867718da3e443f440e1824e31a463584ad0bf20404049852317c201a40f380e08eb32be40338093024e31a425685f9020211c426f879d07cb01cc63040e18f1603843ce854309be11b423883e48e9b19dc63645f9824e31a421684e195f2048425dc67918b90f962db8c66861f069469b901e824f04a408e812318ba2de457c83e5024e09fc578412787ca0c3c636812315f2049c611811d16f204a462e84d10202038c54184bb08321d342708bbb10ae17e42158c628bf3145466483b500c217e4428851b0eb1215e57c842518c917de4268c56897704a40938c2302460f943a684bb086a284c46b44e18de61cf437786fb0dda019c5408a85034a40647458207040a215c61c82ad060e315c4268dbb028e319a25dcc650de61cf4376871507ca0c3c636812315f2019c0938c23023a2de40948c5d020212ec258893918ce14845f08e031ac630040969029033a371c63044bb8dda1dfc3788e8f18ae101471791a7075a318c633848110310f960918af900ce04745bc803d0126049c611812918ba2a0c3ae8177177604d429185210a3a319449c8c6b03ba12ec1f284e10dd912ee0918af9024e308c3ae81771776148c09a84b593863dda1f2c067024604a408080e301022c3443783ad061634ea187c12315f204745bc803d024e04041f2830f18d612ec7bb84b500fe12e6290875c896b12ec63284b9061e31ac0948c5d05d2048c57c8067023a2de404981271846040437684b50f16075c60044bb861e0c5e28f8c6a861f0f940948c5d05d2196c0918af900ce04745bc803d0126049c6118101097607747d38d7f0f16355437886fb0e6e17dc7bb8a9d199a0c5c5dd81a51d160c3c1024317824e308c0ee811d16f2024c0918af9097604040948c5d05d20f9463180671f4e1bc432d8d550bee3ddc54e831701c62a0c02f852317c2146c8128cdf025a00e41de8c671d020ab468e4a9d8246049c400c5230eb917de57c8a1f0eba148c2fb8c64896b1bb40948c5d02462be4033811d16f2024c0938c23096a13865738c60896b12e425a8c6518ce3e7454e84e114563b323acce0110dd0c5e0498af900ce1e2c3ac8d7f0df600f462e8b0d18720c5c66643e5824e308c1f2874d83ba0764282cc6b08af14845f043e587ca319425c812918ba0ba40918af900ce04745bc803d0126049c611810101ce3e9c3788457199a01f43ae83e1177605ac4e1445782462be4094827f18b90f960948c5d05d2048c57c811d16f200f40498127184604040718a83076a147c291851b18d62f843ae84bb03ba33348128b0d025a337c63c43e198462be43ae81771a5e2eea1a3c6990da21d3214ac69b1a9d062e1728d170a7d061e2e28d72828b2cc41a3407580ea3bd41be8b85026e02740a28a3f11ea3aa20a2c0751dea0df45c28137030e0274060869b028a3aa41f088011bea3e7c1b390af1e11051603a8ef506fa2e1409b8187013a2ecc4e5818b228e2d1c07a83e100720a540a2418b93960bdc1be8075170a3bd409b818717661a6c0c68d8f177105166c38d1880eb01d40a281870d3617247004187830e1724845922d1d52391c01c418787c2115a0a2c8f506fa15dc06081d100ea48b434d85c91912051468640758cae36f45d980c10aee0df44498faf00ea23d423583e5210645bc58f85050316061c0e887c1043e04e467c8f7a87cb2ecc2bb8893153e295c62f407580ea049c1f24c899766317e7548c5e87cb01d46fa83e509d92ece2bb869b14f11ec636586c90af6196c3d8838f0cf5236e35a86b306fa02d476c88da96ef1b5446249ff807a040c4ff4add876211cc4ffc4e313fe02a2397c72f1765281e01091dc901f203c212842115bd203e618842d15b917de717840b191217dc63146b98a8e331a013d2071fb6009c34d89888c731ae44b240279f16009c35986390d91009e1b98027140d1ae68f4899a804f1ae490d8027243e2dda013c80f2436481c86881b506e606bc0dc86b906563674013480f86e6434490d86b51d721ae4195880f032a329400f80351bd20b6275ccda5212135060188d410d011d5e28f87569a2f36cc68b4eb580562312427ce35109d358600e8d609d671a3c2c283410a593aa612382450071320e641807e96672ccc0b74ea18d22337c0a18b4e9d3b042c0424e998232433a625c30123be312c19f85089baf01b404c84b11ab10c5e08882b51bae07ec18b4e938c3e24ba654c1d3039e04dc8dc4243932e080412189d89857018c02e8b648b8703dc15345a7985610742158adc830b1b540c288c48537170c654829b0f6e1e6433984768a7b436415b440f84b214f416f42d39d0e103c820405b80b63ce48f882d30b4d3a3e08385889d0f12a4237880490531c543bf84b71052) (ReplayFast.packedGroup 6 0x1bec6ac80a705ce0ab41908c5c801f1a3403b81f9097231ac0ee817717761d7409a810b00ce00045418059001e07c46008523002e031467a8b9d1daa14542988f7713cd005e49c8c65012a318402c809b00020674009823b00720eb400b84051aaa356417382f518ba31b415f8f6b1c85005e20c84231eee12448e2401398ca025462b82f10f222b943868015002635543a98289080a0ab42118dff1eed003e02c809b0d1a12e43ae813507c20cac19681450a463184776815502b60eb463289391802145428780951eee10146aa8ae51ab2315c17a828f18d90006000822b16f1000609d8c6b05c6308c0938c690b3a12b42fc8101012602ac26f879f0f3a1e8c37d873d002e08240548001008e00f40078c3915f233dc62e83070159005e05c8bbb05c6308c00b80e7033a068420340ab824e31a423a80ab18c502e60938c69027631ac1718c230b3a12b42fc8101008a06944c28c630156177405440ab802e049c63480eb08da11c47d58c66802f04ec055868f024e31a42a18017017230042ae86bd0d8215a40708b790342068c6118bbb023e049462e811700be01845868c3905be318c15a84751291045e0558543002e02e460080e116f2068c5dd81390276411c70840e1827602ac2a180b9208e300400b819d0232308c0cf8bbb0272219205cc017033a049c634813b18d612b405580e70286064c6308367065607a462b80b916f2045c08d811915f231746118aa10b3a0e3c39e83e117e902e60558017033a31840a180e703260d9c1788c57027631ac0f4812718d212b408080b918ba04940908c2315f2167403380e115ca288c63240b98156005c0ce814301ce064c1b38c57012e3184178813b18d607a418182b101722be408f8c23034a2eec0298a408173049c634813b18d612b4055868d0d1e17e40808a8300ee019c01e8ad5124a1f9c5868c6708ea3a846314017824e31a409d8c6b095a17e4080875116f2024c2c08c23023e049457c8c5d00ce00f400b80b918ca1d642918be1060a475c600849f014e31845cc86f8860b00f403380930e4a1c9c37886ff1b9e27ac18280a68eb304ec05c8c6518d6079c2bfc52317c1005e2c08c23023e1d445bc813b18d615fc06d80e10eb2319400b8c668aff04040938c690bf204ec63584ad0ea22de42c08c23023e2be40928c5d0afe00f43df87bd0de21bec4f58311014d16062c08c60930b11d42ee8e268b0304ec63581dd024e31a42ce81f90ea22de40808581040e08241c78c5d02422be43ae8523153a31922c0c13b18d607740938c690b3a12b42c04751824e31a409d8c6b095a046c08c8c5d184616740ee8c61071e2612387c43f1f09127e055868d0d1e03a454182ad05621d4209dc12718d21c3c631849f02762be465686ed0efe2994425449f827614843878c63024e31a457c851f18ca29943c086fb00860ebc24f80eb01ce03a43ae8b0716f211d454f470f824e31a438784ab1097147c6324751937a315a387cc6101c603ac074884b18462c3c62e82e70ea22de408f8af9007a019c04980ab0bf2040428f852118ca2f840f280110e1e36ac0b98789161a2eec8d3823102722d3c633484b90962ab67128af89097049c2fb8c688ea3049c634811702322be461185f78a3e17dc63244a98952319a203c4071801138642584de815702ac09dc121027502ae2708c65015603ac07480e30ea2308c587813a8f771eec37e4a9f81c603ac0748b0f18ba0c443ed484b8f421eee6aa8a648ea32be409385f718d11d3660091d318cd17de290874517c114363bf8a6489c3147c055c12718d231ac055859d18460b8e092813a8173049c6348c6b09b202e463380e701d203ac0938c690b3a308c5838b79024a317417182ad056a0ac461c8c57109a1d32171c0e701d203ac0938c690b3a308c5838b79023e2be40928c5d0bf21f6c37e828b8de22b9a05cc12718d21674611812518ba039c07480eb160e2de408f8af9095a17e41d980b90a1a212a05cc12718d211c42fc80e9055a0ad41588c3918ae3ab4316844b0f1e1bc418889ea8157049c6348c6b095a17e405c8c6504562de42708c23023e049457c8c5d007a005c63384710eb202ac1828e0e802f047c57c803d024a31743dd812718d212b42fc8101002e137c707879f161a1bec3ed82ad056217da00bc12518ba047c049806d024e31a425685f9020203ac07380e3150611b423a8a9f1f22318c62b83b71f560b8c232862d002e1d446ad87530de235fc7d0804103c62f840318c01027a2cca00bc2b105c601b41458f030446005c61c8b4f206e3a3c0f181e7180204f45f044e1812601b40938c69095a04040ee8aad1ab2288c2704aad953a2be40908af118b92a7e236847510320edc6314a9d83ba049c63484ad0bf204040758a230f421efc26f846d08e211d46338c63155a3eaa511c07703f217e40938c691aaa1bc450f875d02ee2eec09a8a6510a3270c63148018a863eaa3ddcc6d024e19cc634404195f22c340208c388457046c09dcc5d024e19e463440b9824e31a463584ad153e2a7463383bd02762de408b811b15f2317417482e310a231b462b87a110321bc405c8487109a318c586822a827731ac54f8a9d18ce049c63484ad02761bf438186f10f4a214462e81250242200457c413b98d62a7c54e8c67077a038c3dd8af90242)) (q (ReplayFast.packedGroup 6 0xb9c5098ad482bf01740008df9093230e479e8efd058a056e62e8b0d1a46315a063c017001e308c0768af9021e06b460081c10386013c63284ab00da000454185ad0b7a31ac36181e302b6318c02e8df909323bf4063804118ba0b14378858918ad056e00b800f184606b460080ed15f216b463585bd0b36056c633854705a5056e0078c23002e070c54181c10d8603b457c810f03762eec0d68c01026206740278c65095601b42458c570f223182076cde5002d029e63291a70816319c1c28c8c809f005c6f2801709a2003c611800115062be402780a717760f0c0dd80591a3e19640ad8de301da0ef47668489098a40d40f58f2f0b9e47620adc017001e308c0538bbb00b206ec000815b03da088429d821882b7005c0078c23014e2eec1e18d1f0cb206ec57c804f18c6010c268800115062f846f18c6b03ce03b4244903503d63004630809509761fac15f880b02770bc446940ed9a3e01640dd83c31bc2126a053c0a715f1013e00b800f1846013c5dd80a782e615fa027c1bb10f1005e5bc800f1846013c0f58c010276029c5f0801718c62be40b98bbb0a2a04cc63084bb01da004c034810902b20674106879114c2315a09dc01718c600043e1404f802e318c25d80a717c201a45bc8109001e308c0008a831c4a2be40b98bbb00c2318409d82170f822a940ce81bd037e16b42de8c010d8631ac09984ad009e1e446338c57076e18ec17b82c116520a9a09dc01718c6029c5f08e2515f205cc5dd851500c204ec0b1815e827712ec0078c230746029c5f08a830002005c6318e2515f205cc5dd8c6103ca01a45bc8109043206740d58efb180204cc09d8c6b095a013c3c88c6718ae18ec17b82c10b8504ee08480930002147c63284ab0f22315c17b880d04ae31b463382f51a863a6a053c52316f2003c61181ed027634bc5dd8045229e30040d184bb02de00b4009801f021213440008c6500da029c6338e950832022c21140a7801e308c0f68d2f177601148a78c01034605bc0968035003e00cc0008c6103c21e4462b82f7014e38c4446821682772de400b8c63097604ec0ad819d177601141a5800f184607b43f6832d0a46002c0008c6508423a546338b35169e015c4058af91e26323417d84c90e15056e5dd800f184607b46df85370a5e17ec571414595f200f403084d1076e0ed46338c6508464884678413b802e045c63141279eb60dc208dc5230845045e09a89c2802f000400b84190852023c57c401796f211d41e484d1001e308c00b8117024e03bc08d8d70824f003c611801315f2019c23a810901262a0c6308127055a38a438186fb0f4a20142cd8e7907460e6c09d8dbf03aa07b46bf8be105e205cc1608bbb0e8e1b0a09dc319001e308c1cd83a3055a38a437c8c6100262a0c1068b3d02760bc417a82c118da1b0c77d8b39099206bc5dd8c6b18ce3764600413b98c20424049800f184600043c5807303ca07846358be11802131c09e914f0b221fb4195916c824f003c6118c6100262be4033810901260004093819d1c4e1be43ba83211b4a0b8417b82fb0f1601cc62b8c6d03ca0784635862f17c23004633813d044a453a093c00f184631840098af900ce11d408480930002049c3cf879d0f1a0c8417082f705f61e2c0398c5718da07940f08c6b0c5e2f8460091a518cd049e402859b1a25046e630809d013e028442a8c0118ae12741b0888a822f005c57c8c5d16f20a2c23a86fd0f1e1f6c8028677055a0ac461c8c6d18ae08bc42682ff054a319c3168ac88203148c632401796f202ac02a8c390bb6005c080843918c9040623a8049075e0f542868776802712bc2568c6d167231aa007c001001e2be40098be102e2372c5dd40ab80023352009c013001e2be405580ad9cce31a2055c11303e2148c712852118ca318c6358939083a29942ce8d550f4219e426f8c5d0ce611bc636878718cd004e0078af9002638946318c011776067c2908c6b002e1064220843918d224e4089859d130a02066f28b78802f00040474013801e2be40008086801f07e403b875d0a46003c03b81f9097231ac0bb8bbb0eba04d40858c65015a3004040801302b2141c28a904718c63ddc02183af02aa097402c8b7903422b743a4847518ce11b42c38c688027067407c80ed18d6077409a810b138601dc7bb8c6318c2300449c8c65026a019c541851d002e2de402c8013161608f46374081815a01dc0fc84b912723194007817717761d7409a810b00022a0c28e904301562de404d8059168e26444e1853118c63ddc0218e2f0f121bdc0408371177d02ae600893918ca31ac0ee810b034200f409a809500ce00044e180b918c638bc56e87811aaa02ac63340ad80ee07e4007817717761d7409a81f10fd902ae37d8d591c4e0b845ab8c68801f01dc0fc84b918d607740bb8bbb0eba04d4085806700022a0c347800f16f2024c01e80ad06560cb463089c318c602e42918c65127204040558c01013a066c73b81f11ec6067422d8b57014e21bc6348d2b12c502ae63581dd02160684055410185c23564070cd551c5d029e04982a3051e0ab463680a705ea350a05cc135138601dc2918f76815b003c5bc807703f212e463581dd02ee2eec3ae813502160f848a7852301f230046328939034212d4055c851002f318401e809300ce000471787811aaa) (ReplayFast.packedGroup 6 0x2f840ef88290302473c63540ed81da375457c40ed802e0564007819d0376060a063c00f0002056c631918315f203b461180c718d232b4376877f0e2a2994632852317c2380c60081ab0255031e0b180ed1846056c631800123062be40218a4518ca031c376877f1c5e334449c40c7801e031a0b1c0012306058a076c0ed02d3005c0ac40ed8002460c57c815b18c6003c0ce816918d203b40c1ce4d16f103b6076819d000201640d88c01012a075c0458113001e000457c8067008632b46b286ed0de60e3439e820709a61e2c170830d064a31720b4c001107a2be40858183180205a40c986ed0eea333c27284ed132631ac25f8c6718ca11b48bc419382b6318c41e8af90086003c0b1807e82d3056c631883d15f2010c0ce800f02d1060e0ad8c63107a2be4021819d001e06c40b4cb7902d202a437e86f102c6287a0b4c00108da11cc2a28e3b16ae319a0b2c9391c5d058e0ad8c63000203b47bb8a4518d1056e00b815b1d4905760ed8c6882b7005c1fd815b18ca003c0008a832306380457c85df1016109446b415b80c2005c5418dfd076a0fdc236815b1802057442d8033025a04e409a8be102c6171c84e416383be0ed40078ecd082e448c706889118ce03f42538c6b1c06151c38b87230f1a060c226835f05563dd20aec01700c20ed41fb8dfd0aee224c00b80611bfa0ed41fb807502ba3a5c00091830066005c0308dfd076a0fdc03a800f02c617242e3880b01ee0aa47668e0d1eea237a0b1ca831c01057600b80611bfa0ed401c8b47002e2a0c36d8231116d056e00b80611bfa0ed41fb8655001e0004541809d026e00e45a3815b1846147c0358c6b15f207740ae819d0aee06c40d98b791cbe1b0c01e851b082a1ac44378d2b09da38ac2ce8c6882b704dc0d588ea802f14c400b40e19b962be200bc01718d2038400b8c690a2a318c0768507001e00048c18af9008632b4377877914960f62076c001083610a4632806b15f1038628a8c63001e11d45bc8f9715f210a44764017802e14c427240dba34e3192067c001097a13aa056ce031801005e2368507001e20f428a8af918c6010c00b80ad18ca3ddc442877d0dee031e50f807f16f204341668c5c815b10d471c401798c620f457c8001002e308a020c3b309623f7c50f40178216005c0208a451eed01060858043001e01fc37686ef0e2a1de444283d318ca0054291816517c1005e021800f083210d403f8c650dde1de4442400f80822de40568af90206019c049801718d2003c61180010b76031c10c8de303aa31840678419086a10ec632893918c60ebc2028d550f12356437b82e705e227ac62e85251015033e0078c230002005c63485bb018e1fc410c40c7801e308c00b8c690b7601045bc80ad15f200f40818001033a031c27684e5097e12f4261846d18ca319c63680a907661bf46aa8168818f005c634843b18c610d463283af001610640ce800f184616ec0208b79015a2be408180930002033c57389eb18ba202c73c80c70a4a08346308c0105e200a40d58c6d17760cf40b981e90a09033e0208b79015a2be401e8103002e31a400086ed0dde1dfc37d8f01015231b423684c309d5031e0058c6500822de40568af90206024c00b8c69001e308c73c820d18c200a40f08c6d191a0bd437a40ad802e02b205ed00b0a81013e6ea8c228083005c634800f1846010402780bd018e336c57c40c7802e31a4027848518ce1254236800f184601040d68c0103762eec09881c3033a2a0c0b98be1148e058c2908e6118d6318462e84b30a8e0b9c08686de809f013c00b8c6909ca003c611804103762eec0638af902e62f8400b8c69148e14840f6809b019e00a41d186cc819f005c634800f184601040dd8bbb018e2be447f8c650876318c1d7841902e62f842908939035a30040b181ed007e0254098809b18ba284c0868ccb1b563a441708b3b1919031e00b904918d1013e0078c23002e16ec6344041802e31a40078c23000201042dd82188083379457c8067002e31a44b58c63001e308c0ea81eb03de07b46008c6b18c22f8404a817317760b341e18c5d08da121408682e718ce0ec4259870709c5005e00b80411bca2be2020c041018e003c6118001009e16d410c404f8082031c00b800f184607b40c98be1043605cc6ed8e6d17750106063804f18ca12ac00b84d1001e308c0008a8301da166c0c9821702be056c21180cf01c20004063800f184603b40c9821702b6033c06d86d9071a2a0c00b815f009e3194156903505a20b3c62e8b0d1b2201020c9c0171bca003c61181ed17c2031c57c8173177605be297815882b703b42cd80c7009e3194255801709a2003c61180011506083c0af8af90846043c0ad80e18c4a437c236805d09be318c07087a082b72a0c000800f1846005c06380ed041e057c57c810f0db20e340278c65095601b4168903518720b14167815a82bf39ec692874081db005c6f2800f18460004063821903da2f8410d801715062be40b98bbb078629e468f40c7809e3194255806d002e13440078c23000206740dd81ad03862eec600813101da2be4211810f02e600fc5f081ed018e087c0b1815f18c60ebc2908c6b18c2101404a87811aaa1c8c6ac8bdf03020b846368547160e1324633416383c61484635415f871a2be408780951506057c7308c6118ba))) (q (q (ReplayFast.packedGroup 6 0x1ac611811b0e15005600b8bbb001e0054042851f0a4631ac5f081e7203a338c3798a1f1559005600a8c69097a12040288ddd1845005600a80e115f1005608480c718ca12ac00b8bbb008a003c7de807f0e261c9c37686ef0efe1bec202801502222f842908c6b00e630040f181a320223ea405487fb02fe141c2a1846d055a0d7c87f90c507ea142c6cb406b802e2eec0d2859d00d501ce63280c70212003c00b8bbb008a01fc376811117c207c42908c6b00da024c050800100e6132407f811b85c20f92039cc65001e005c5dd8045021201fc376806d012631b463082f500e504460078fbd19c6005c5dd80eda3163182070c0011041031e2688e250845021628f8419000231ac06388210109031e20c84c50002031c2db854301c21c6463440e1802e2eec0078001095a148c5f088dd09ba167426a80c518462de40d68be4818f1064262800108da12042438c6916f2042425680c517c2208408d40c58126005c5dd800f000204bc0f38d31203a0b8438b89310df6404c611408595f2147c20c8017177600fc0078c01018a11b4240848718d2046c5bc810917c2068c04280a8818b3b341db85b7208e3aec1fb83f50d7a018c7f740b997c202ae00b8bbb025e0694022800f203e1c5c388814c80a312f4000805115f21104274405180a2319400b8bbb00ee042c05586ed0de61dfc39e80b9033a06945bc91a112d6155c6318f7702c902e625e800109d6003c2cd85ab040e077463540ab8216005c5dd803f097a003c000807f083213a2028cc6503f2005c5dd800f180204c40cf81d700a22be401f810b01561cec39c86f10e4601fc0c080c71eed02ae0fc8c6500a22be40858017177600fc60081d7033e12f40078001040e166c2738419087601fc63186ed0de21dfc38a80b91c0638bc5f081f51271014660084bd002e00042208f8f09ce31ac2d980ab16f201444ea80c4819f005c5dd846d090a404c5bc40b9800212f400b8bbb0e4a37ac05c8c5d16221d6a05cc1d7001e02e463040c78a86330a05cc1111b8d02ae00b8bbb008a024c25b806d0b36003c09881e3034616ec6118105100e38ac70b8739055a0b8439181811bd6150c1af82830b0e2f3c62b405ba3522f82027c5471f51012600580010cf219cc62e81cb18d9010e21c808e807b32b46cf8e86802f005c0b780170b36003c0ce803d16f201640dd81b1184630040eb804918c6010c6348113040e1cec3788cad01562be2021c04918c600f45bc81bb184606c460081d7038a005c0ce859b001e0004541883d15f2010c08582070e761bc403f84191eee12fc27484950b71012601e8b790376308c0d88c0103ae071402c819d002e00040248491009e016c043ccc515f1016e2cd800f1506042c103873b0e7a1bc402d8c3902c231746c985b880b737fc2488a8312260b0c02d8c5d18ae24e45504049807a2de40dd8c23036230040eb8095033a005c2cd800f18d2044c103873b0e7e1bc43d2804918ca01b42558e170e1e2be42118e9d23c6020c1858c39064e3172024c00100922a8c57c4049807a2de40dd8c23036230040eb80170b36003c0ce8c690226081c39f87a50e761bc403b80491d3a478c61c8083064e284a041c46d090e12a426f4049885a31a201ec04918c600f46008137138501ae081800f143e03b43798c6b0e7a2712027c42f1e4500f60358c23009e2be401e81030092318c00b819d0b36003c403873b0e721bc437d8a1f01521064236879280d7013c57c803d0092318c030819d002e003c0d58c0100d62f842dd8c69028a046c056846d1dfd01ae00781df00d616c46358e030e2e1c8c8eb85430a8e330c633406b8266077c0078df318d22be401e81030df23a6c0548c6708da0edc77f404f80921c3c63140498092040c082804f15f101260ce80170b3600040248be1010620f4035918318d2319420c84ab1309020e0ce859b001e2be47268c690b76308c3a1873b0de23632024c017033a166c00780010a4231ac0438af91c9a31a42dd8c2303ba081c39d86f10172287a00bc0c701c2003c20c8169033a020c2368017090a2de40958c63009202b441e8af8815b287c0818d788107038406780178256318c0638419002e00046338083026a021c57c812d02ae016402f80ad16f104b60958c630002020c0438af90086319c0638419001e06740968b79143e040c2398d78825b020c2908c6b18ce0384063843518ca12c4000808715f204ac631800f038e06ec0d88c231802157c085854717a6184c46c408397c2020c63340ad9872202c2ed8fe0810704ac63180e1018e1064007883d086a2be463284b10082469c0418b790f0a284c4058ce3015a1faa095c0e10876031a056c1b10159045e26780fe81db044c007803d143e1bbc37986fb0e7a02a474d880708da1d32042ce8d1c0500262008af9001e35543788a1f00fe02145bc80091426202c3f08c8d05f635ba070cc69000203b40708169001e045c6318cad0de61cf46118113033a39345bc81b11802075c103859d0bee31aa08bcc230256045c5f0412b818e10c4632843f0e8a2be2076cc69018e106400b800f000203b46318061087e10c457c8c650256378c0ab822118d604b45f08a49203504ae6348af9021e3194007819d037606ac5bc8c01007a287c37686ef0e421bec0548e9b08da319c4e18117025a) (ReplayFast.packedGroup 6 0x4400b8bbb001e000439d8207041606740cf830d018623a46008c5d057e0b2409e90ab189a08fc2ad406985c2009400a8c690b3a044c0ee800f000201a462e806b1a921cec55a406b802e407c5dd4069802e2eec0978015004a31a42ce811303ba003c186820b0e76352480d4051801200940538b79002a31a42ce801118ce003c01e8cfc801300540128c690b3a0044633800f001231940288c63007a10e457c4051801210c46324009883201440048c6280a3004463383b3002a0094634859d022612cc23784df0f4235544fa4009883200940538b79002a31a42ce811303ba003c000843f00121cec3d08051040d009600a81dd0022319c00b8bbb001e020c631804d00d6009420c8441086a2be4632810b00fe1bc46eb40258106318c00a801118ce005c5dd802516f211cc80986fd0df6352403e805b18c90096041806918ca00948248f7680d301ac0088c67002a12cc0ee80990a46016c5f08ce300d201dc6e7402580d600540ee801118ce02040128dd680fb01ac0088c67002a12cc0ee809900da02046bf4077821633f2035c0d1002e2eec0418c63009a0044633800f00d62f8403b8af90a4631947bb808480ef11040358be1002e2eec03b8131180207c4067407780ee0bc4630407780d62f845788c5d013e031c0088c67002a12cc00b8bbb0052299c0f8859b1802067c35c406b8106318c00b8bbb002a407c03b8af901562de47cb8017177604bc0088c670966003c20c843700d6319203bcce30de6352439d80d105c2005c5dd808318c6013400a81dd001e000403b807f00fa3ddc20c84bf09da166c056820a810700540ee80171776003c04180b917c2407c6a48ce30e761bcc04382e101a208141c68cc515f2022403e4087802a02e45f08017177604bc04384190022319c25981dd0132003c6989025021631744128af88173021c66280b915f1033e04e800105c203fc26180c798da0bd463040b9884a0402056c38d01130c2472d8c5c810f02b4600809d011207c4043801118ce005400b8bbb001e0004033803f021601fc376877f028e0b8407f84bf01b5022600b8bbb001e2f840448af9007e042c03f8b010dd9022621d800100ae02e45bc849101121392056c0150022319c00b8bbb0a8e1cb40434083802e2eec0ce81a512d62de2028c19d01062f9200acc6b0a3e014400a80c7014e02b421140c798d6014400084c11c2902b67cb8b78802b005463540a7802e2eec0d28072810304140858cfd16f1005628f8c650022319c00b80151775014628f8c650022319c00b8bbb0832005629091a702222f82008c011014e0c5a008c01116f20204611801717760694039801518c60134007805108da399c57c8f770159029e0408c2303ba00445bc80171776069403984bd020a003c00084350a46016c5f08717061e1bec2cd80cf09cd0046053848518d2020461180c718d60044632805b0e3e1dac2c140c7909600460408c23014e1214634846d002e2eec00a8c630022300404a81d7018e038400082e118c20bd417882e718da317432082bf1ad20a92070c0171776020461180111802075c04a80a7090a31a4244846d002a318c7f581cd06ee031c63082f505e231b43208cb0818f106c25583af00da044c026878b1ab21ddc6aa83d50c1610f2008c0e1018e029c2428c69002a318c20d84ab0102308c08980a1001e00040f980ff05c214845f081d900210386053848518d20054631841b09560204611811308da31ac2ce84e0818f029c2428c69002a318c20d84ab0102308c089846d002e2eec00784c708a231ac07081dd0b3a081c26f819d033e1e74600882921562f82053c0c718d20204611801518c6005c5dd80a70a3e14846328be10956106c717811199ca407a053c0811846031c6348113002a318c0078c6b03ba16740708207033a39ec57c8cad014e1bb2070c0a70e6d031e0408c2300a210d490e40818002031c5bc8081097a12142dd84ea8103020463440dd8a8611aa009c0f918d22be40878067000231840f280dd00262c445728c5681bb12ec6344081802a318c00780a70dda32b40408af8814f0054631877f0e2a29940538c6481030204063c01518c6005c5dd80c701ba31947338c6900e6042423a8a650956106c0ce81a31aaa30043d0876704a1037606380438002010a063c0a3002a318c0078af90206031c28f8c6b00b6338c3798d8c818f2be400a8c63002e2eec0078c651eee320c376877f0e2a38bc06e8939203a115a035d01b0e3e1e24717401580d600545bc40859b8601fa039cc690212005c5dd8045001e021457c807318ce11c474d80ad0dfa108c6a480a78a3e016c6354073802a01ca042ce2500e731a4631800f1c9a2be4042807318c902163dd8e2680e7042400b8bbb008a003c21c851f0a4631ac5f0805b025e1c5c37d87111c4e02a40a78c6308da141c02b8e1e80b7005c5dd800f0a46016a035c0a10002121c79e8be500ba01ac2188ecd0a3e16dc8648653053e199c3ef406b890e01741db800f1dfe01ac90e815c80d7319402e848700022f9479e83b7002e2eec0078419087e10ec2988af918d20ff401f810f095645bc03f80070dda1dfc08880a717c2148452b40158142003c0008093002a1064218843f0876319457c8b1718d2043c50f84ab0dda1dfc2058c8d022213245f0852118d6)) (q (ReplayFast.packedGroup 6 0x14e43948d9900164194004916f04b23f0c901865707920fac1f38b1b0b82171c50e82f90026028c00b82d71a9624cc012880b0032202c172818b05f6003a012c98b12ee260432e83ff0c61005e0518281057e14fc4c589771a021f5c3cd847d08fe11144c084d90aca260a009c65722de096490185c705f236642e0906500260b7414082f7002e25fc34b898b1ae6287200bc80b002e006632d86c90daa0d7200bc80b0316003e1cf89ae8013002c21f800f0a720d7400485eb0d7a14c43948fc322ea14e46cc86bf0d66179c2e6868d001e419400c8cd51b96007c012839d002e0da4014874b15dd00a65718028802f007c1549073002d00a6397899a804b0ea472b8320803317342e58d9901d203ac0918121023e0a94232917519520564571888f0e5e268200bca43042639c42b29200802b0994133400f8012003c21f85e70bd644342e686b31f1a1b22009c2591b45003e6f280090e52366483285391ee2003c3e185eb1f861afc0098c9712c9004e38d831e801f287407480eb024604843388c97001e25dc21990c915510026004825b1ee2015434d8cd501c603a40758b4710ea10fc4b985e30ce21acc36390bb0491002621f8008801f003c00c401198ee17cc64c400f8be23452004c25b00120d2c4b980351ee2015429c8de519aa03ac0918e970cae17fc2328de51976287400c8aa912ee095451040098a7200240b583588013015401a802d04b614e41ac8b31069d00060008419002e2eec00c8af9007e00540088c670132003c21a843118d2318c0878cad007a11bc1d88fe30dda176c3ba8c3914d2410433c862d0c3e3174693851f18d631842be813a80030094635801318c6006457c80150012308c007800100b6338c3798cad18d212fc6d440258a3e0052009c01915f200540048c230022319c00b8bbb0002004c63484bf004a2f840148b790206147c47f8c6b08da12cc0f3805b018a1c5c6008723009d00a62488f22804b005425f800b002e2eec00c8af9007e0024611801118ce0264007800103da14ac3858c6b05c212cc63081e90d9e00a462e8a13021a3332009c0150012308c0098be103da0122009c00f00322be42168017177600fc087807f0dda1c5437884d1001600540048c230002407470181e7180231ac2658013126100660218015802a399c6328af9084a005c5dd803f003206740088c6718ca0ecc0048c23001e01040698b790e2206b460081310299005600a80190012308c0ce807316f207040e181ad0832108c3738ce6802b00640048c23033a01cc5bc8c69002a01140878024808b00446338c65234e1e2437b80190012308c0ce807316f2005400b8bbb001e3f1c012cd1b15f1006600a8c650012308c0088c67002e2eec007802518d2006466c8af9084600fc0878084803300946348009184600540f68c650022319c0008a830b3600640228b79021211c421085be808b39ec0af8497126d00660128c690022319c63284b115f2108c00c40258012308c2dd8009184600540f68001043100660048c230022319c00b8bbb001e00fc087803d00fe318c37b87a509be11b4238888116f100560128015002e2eec5f0812f0022319c63283b3096201b40048c23013201348d380510e2e1e3437d8a970896150c316804b18d6151c6008067033a06b45bc80450152041c057801918ba0ab41118285225a315a033c009184607ac20c8195003e339a025cc650022319c5f0801500a21c5c3c68a970a861c743b486fb0e460024611800103de012c4068c5700ce01a4630806b180206543b2801f006a0dcc59f406b85da0e340ef8e4080cf06740358067180101ae0ce80091846005c5dd809d035a2ce45bc8c5d008a041c05440678012308c0f78001101a315c00b8bbb025e38cc630404b98ca004463383b309622f8400a804d081a014438b878d0896171454b871d0ed2469c20c8025002e2eec097806d013200045408a8518da198c2fa86871872012c00c822900ce152460040698012308c0f7800100d5019e0088c67002e2eec0978009184607bc3c68a970a8610640008c6103ca019c034806b8b5a0872034c0171776012c388800f033a0532033c38d070e0d7c8b6801f011501465f080171776003c076404d802e2eec007878519c603b2012cbe118ca004463380171776003c57c803f10ae019c8d34015802e2eec5f0801118ce3194258800f002a31a40128c6308e62de40288af91eee013471780678f0a1e2467186f713924072028c0091c32308a012cbe1002a31a42368009184610ec731401588da0044633800918460004238846f16f2318c02e88811e7a21f40ce8c01002a043c6698af8802b077c00b8bbb025e31940048c230022319c00a87171a921c8c6eb818105c2151c63581ef160e133c63682e905de317415f8c56802b077c00b8bbb001e4072004c025014e2de4004801500ce33f200ac015004a31a42ce81130022319c25981dd0132005c5dd800f00d2356470b819d033e300403b802500a2318c63481130022319c00a84b303ba026400b8bbb001e0ed40358fd717c101ae0008025014e2de40288c6300ba030c855883b1ced01a60348be100d6148c03bc009004a029c5bc8c6500ee3e5c21140778022319c1d98d55004a27d4634406b804a029c5bc805118c6017404d801518d2167408981dd0af6) (ReplayFast.packedGroup 6 0x194c0a2868d065a0cbc003801500ae045c0508b35007214bc1de845d02aa14c42ba8533024e1f946db8ced06ba15d42c28bed13cd049e0a2868d0ca6053c27a8117002a0cb419780a100720ef4230815b000e055412c8575039e0b0c32380b51b9205143468653029e13d408b8015065a0cbc0508039077a11840ad800702aa09642ba81cf0586191c90686c50a59045e0038515002a0514196832f0ca61a34325809f00720f1c297800700ae096427a869d02aa15d429984e519da049c4f3811701160d7458a41278d1a194c2f14117865e1a7409340578ca60154325809f007209741ef8df480ab02847224015800e194c030805f00b214bc00a85310ae634e42528453081d00562998531028a0cac003806100be194c3468f9502a600545ca8053004627b402a85b7029901563298615130d00562b38531149a2b02003c145065e0cb4195868d0ca613d400a802304e6036c02a80570b2a27ec87a80070a3e2e9440c86ce80af015432981450d1a13d400a82730b6e1914266832b004614c4326841680ab051400a868d211213d4139852f00ae018c02a853113ce139416340578ca605143468015004613d4139815f00ca0a4c299832b01b600742978259172a015c0588e7b00ba145c29886b513da0afc0a68645206616141a0852d022e28041d48134829b46bc2c38eb280cb310c3234057802a194c12c82df00ae1444298881f00c9015e27a801504e6051419580db172a14cc29782590d3a14c428b89ed00ae058410d814c82c3194c16f8e5309ca2eba0a6c01509ea145c02b852f04e6051419580db172a14cc0af853113da1a34011865304b204d40b08645029a203a0b0d1af0b0e35441a08c2682bf0514195801501b6159c55f919281b700743298259241a02ec5fe90f511b6036c3ef415d9cea2864899415b865e0cac11b8a191a31005600a814f8a62300c5b6414d94ce32aa045cf971b5a022a00ac1450d1a05349168014829b05143468653029a178c0a74157958600a20a7c32d049905360a2832d065e2fc412641479a7e05047c341459f0e34fc298853302831724006413d807244fc0aa413b810a00a449681fd124d04de0b5832f10a504d6480890c82671a6c1f88c408263164c2b19192801f2acc16d40098016003c29880090b92171c346853902621b547b585210cd904c684385c9026200a40428b090dd21db42fd89dd13de266a098c5cd048e0d746e640098a6200247b5874b0af614e4843869b0a321a4419580850c4217ec0989119143a42b44fc41318c262592097c6b50d6e113a004c53906ba0022096c3590e3504ae7b58e370cd62ac208bc1ef022d048e4cb804903fa40fa090c0e91b09046e09f909c822741bc3804111891e1392087c69512bd043648b860b1231042e17d8eb6820f3a0c65a4105820a041a084c10904e209ec6104109983a09d460d41079182238c0ff88e4820b24844ce891e82072f5456d8173175501a603481ad16cd04061be8af481ff25640a5891081db15c463d40e18daa3ad2034c1eb00d1036e3298e7c81a7174c5cd40d190561d92067c09f1b81031e1cb8d9a818b194c1c440c38b920fe205ec7650b4502e62b48454815f171c34d865722de01345a2868106563502056c81f154e023a055d0b31689029e4f9919e813b0ddc438818906d502263d487b3002d021e36882ba810b021450a895d0c5614e44f240858c522572041c69d1196020691a814080ff02f410d407d9d0a233a03bc8f5163d01ce6d98e3c80db19744d24069835a1b8201ec37915e900a601488f70c3600f447e402980d223f429c802880d71b44878832b0a4d01a66bb8d990bc2177c3138cbb0c1e17ec476860911f1019e0b88ac480b725144a08447127d0146528890e809f017c8f0404da2aa1792025cd1d1b0241a2024c8e111ed011610a820f0cde1cac07f404395c631fa020c69b188d00fe02c81370362055201ec5390c3a23b2014c8ed0c562342012c6e90fba1f2447840198d16177c28b401789e6226200ac02f013e0074050824f0ca6192a009c015002625e200aca530c5225e2009c62b0a7228f2004c5390bf6259400a800f0d36002411982312085002600580130696003c00482471b9a21d2004c0131ee2002c13289730012005c5094015869a004e005869b0026171c007822d197a002477490ad21a6104429c8b1b10ea25cc7c085350886005468e8d670a621acc35e86bf09a2130c8f890cb1bbe421c61a8d2118a22b0c8b5889b03321ba490288bb0eda1f7445f88c1118e1ec41c84013801e14e483580130bf6259200ac3452085004e007906b0a7217ec3098a1c801f14e40078d9912c9003e005869b0026434c886826f0b8e3dc418083dd002a13f40098f711fde09bc34d85c70a721ca46cc800b21a60c0488683dd002a1a3c34082610a0241940078d030d7e1af43598db1001243fc29a8019004a04a4092831f0f5614744e183591a122b0c571890f1212488c48584471799009628089c306b2009457180f71a1100965db8bc104f22ada00ccab10d9500565a48fa48027003c009865b002a38dc18f40158026196c004853f0d9214e400586b30daa17ac49e835d0029004e8328009003214fc00983011f1a19c449e84cf10e50066832800f002f36e418f4013802609fc13d8af280272c4c13e8c52801f)))) (q (q (q (ReplayFast.packedGroup 6 0x5f402d80070d3a00bc04085330a5e14c41ad821b02823e1c8ec808b007204fc046815681171a74003803100a2020412c84f5001e02c4806402d800e0144018869d005e14cc329853104b213d4045809b127602c41ad85110d8605047c38335005a00c4329852f0a623e1c8ac8d57027e35442cc85970d8a045457b86471abe0af483240b199be175c062409b80b600bc34e80070062014404085330ca614bc29882590cca483c18e85cf10ba0af401c811b1c020d6c10d80b08117016c003805100621a7401780810a66194c297853104b2026c7c380b90cca483c18e885d057a0afc01c808b0236050c700835b04362b0c45d8b95119902e600385310a5e00c429980510d3a0204017809b1f0e016c329825909ea24ec1ad821b23b2403472c8065066a0af409f80b18116055a04dc5c90b9e003202dc5310a6600c400380510042007c19a8146805f00c412c869d0ca633b40178533000e04b2017c01d005d0146018829904b213d402885731c3a2f6c8798b3e80a300c402885310a6625bc015800c80a300c44578eaf0d3a13d466f80310d1a0ccc67a80f3169e145c35a88c4806314cc00accbb000e13d434e8015006232e43ec8ec31a1e337c05c4031802a15d40ce852f0a62001c12c84f500b60d6c0188faf1ce6026c482854f00a2323c51d80b123e6321c1f783c30fca0ec46098b8715522c642c289ff0a3e3242058c5150aea2d6c6698252813719640608ef91fd60f7c23540318062005429785310136139405f80750161026e00a800700b60d6c2ba852f0a6213d405d89050a9e026c0288c8f1462080452f8a55088e293a05fc52f0a6213d434e87f109ca3bd45c48f7b139605444378d1907be0d9c6ca40b1802a15d4297853101621394094865901823bd428a89da8163005402d852f0a62001c27a80bb120a0d6c0588c2881773bd428a8fea816300a41ad854f191e28c451a8201108d016e00a85750a6237144914031802a15d4297853104b21a7401880f11716227489b8e07115a22f489c90a91b8a29e487b8c9b1172228c1e68c94802b14bc298825901761b5464f84e5000e13d412c80bb0daa327c29880bf1572153c00a801f16c614bc1ac89051826323c058805a817f02ec0038ca2802b001c1ac8014817b2cfc704836c802b096405d86d5193e14bc298800709ea1a744d9876f1572241c2a784e5002a31cc6df82192402046405e91f90cae279c5af851723b20f042c24015920a13941d592291826323c04d8015170d02f612c8c731b7e2fca05dc00706b614c4297821b026a29f453d89ed214a0212058ce651399026e27289051851015e6c182de806f00dc007402f805e48b402b400f8ca6175c00740198ca60934119800f852e0192003c53116da001c32b82591a0a003c0b58bf10bd5003e12c8657001e3e1c00385cd09ea384c17c834e800f003c7c385df00fe00642e584f51c2614cc003825906ba02c404d851713f61ad405d8ea901de26ba05dc2d9017a39a2058c5df0cae1a742ba898d2056393a04dc0190a660d742898dc480ff14ec00440198a62003c7c385cb0b9a09641a4816b003215b42b9807f194e229a03fc657003a038c0788d611a0a247427385df112d006600784f5069205ac7c3865704b201fc28b80191a0a2fc203fc259001e3e1c2e685cb0cae329c03f88a7008229b203fc00f069205ac7c385cd0b96195c12c8ca7114e3a2409e405198a2014464740698da21b0a007c68d001e46fc030c53300bb14c449140158342016a007c32f065a0054007809b00722fc41ed8b6c801f14bc196832f002a2cd4007832b0d1a001c12c84f50a6214cc28a851103a61654384805d00c23b6c27c8f5b16610186196832f002a2cd4195868d001e096428a851103a6165434e85310a66001c27a870900ba018436183c900d22fc436a8a6c80d3139419590bf0bf601fa030c32d17b1017644d83c916ca196432b8111172a42fc03440158792003c197832d06561a34003825909ea4224297801500c2018c1f4805d18561af4299811103a642fc5c68b950b2a1c2403fca2d00d324141d3893f1286016c6da400f865a0cac0038259001e0074034806300ba30ac3598a730d760b52034c00f0a6614c4297806900b202c405d89fd00fd01a6195800f0a5e007412c84f50d3a01a402f8153043634a45a18d4480d3003c29985310a5e1a34844801d09ea01fc28b86d516861af4034401584b213d432c80bf04e6017c5b2400f8a5e003c84780150d96045c32b832d0656001c559800f00163ebc0f78b07161e208a08bc00f002a483410d400f801632fc299800f217e0cb4197800b0072096400a8c9f03f20cac003833f073a335c71a8aab145a14fc4c188ef12ed01a6196832b000e096427a869d241a230c6948bb8801f002c12c8015193e0cbc195868d000e195c4eb8bf10bd23a64034839d1a52003a034c00b197d015e35e824d1a09005629786b304b200545988e4f0746015a00ac69d0d6a1acc676832d00620054359832f06561a3400382590d3a086c03481270376045c07c816d03de2acc1a6841311a9049e35a821b002a1acc195800704b213d427c83bf02ba397443e8117843e1f04074800e80d31ad4196821b0d660cac003825909ea1a745b28d0f078601a41df815c80af44fc2244015874214cc1ae40078d3a) (ReplayFast.packedGroup 6 0x172432780cd0daa287448290650bc6059c30b80110cd2012c017854080971724327804d20ca1a6c35287e90095010e06d821101ce036436a804306f20e9429c800906b1016e3a5857880871724327869b008642f4352825f1695010e06d8211019a287402d85310085036e916812a81b348b410a812a819b17ec48180cd1b8a1a8c06c83591bb50366066831b06321b54365800b1561033665d80cd1206172490380d6819b1d2c06689031b32351c68e8c5b197503466f88c5a819b1b544818d991ca2034407b85c90c9e03343a5804d009503464818d991ca21b543648f6b10aa1a6c1b9874b01a241dc1b18cfb0666193c7c48579168225ca06bc9ab187903560e78f9303a5033636584cf0d91031e2d08e351f6634f451c40c59366009c19580c6817f02fc59e40c39c16193205fc58f1ed502f67a68f470262209c1e087e880cf00a40338954802300442f885ef18e102e605c80bd0a7225a43158a2e817b17ec51940bb8a6e004a05cc8e7146618a44b44067805a203c216842100ce2aea05bc04d1b0102d617e917d0bd102c61238d98814f19548b440518daa0dcc7b583630e9603dc3988599032a43840284003800635fa052c4d91eae1ff4832865b0eaa0904053409b86e621241b4409983e642f201ac03516ed025604a8097941e18a44ad40958a72278a049cdf108c502460ff899881030ac415a8c4880fb148c64540698a4630c2032c95521520b1a02dc6131235015e89885071dbe3b9c02b8fc10f321f4202bc6d322623b7c77390e50d0a1f4c52e858b20f9010e0ce89f90c4a266c052804280a3065c0ca801f017900d61bd86d5030a0a643658b8f016a0db40f98d88806727e449a80a51335000e00186291059006e0ac869d23b1000e44385330066006c0018057012a0264049886d10b22074042886909e607fc0d440338a6e221a00dc843110d006634a86ae8007221c02b8537003221b400186d108f2037c35580950132016c434401980060ddc0284003a17a3adc0198003003200d44b891070da21a640488095012e210c639853308f20a345f7801b00ca429c91a8cdc80cb362404080b708c5006e04b809512e2441c4218fad18163adc34c8de5159a006c31e87951dd2301c4c8807d02ee2e5a00dc097012a30244b880cd01b2035406b90a7003633cc66e8341181a306476b886b0f0500d63688d4d0c823ada019c019220e1a6485e855703e615547848e3f0d2218f475b4019800600643688699012a026404b8eb70066303c60a8caf1a9a34cc6598d07180a08bc146879517fe2fdc608826d071e20da019c00300321b4434c81b70372026a00cc6d10d320264049809716fe18cc6a690bd1d6e15546598d071361000e85e80b100ca0df404a80930006039c0f981ef03ea18cc5c481c9039e2d545a685b716ba14e48c1848315321d145b040038162000c03280950126025c7358019235e00d411b8b590cfa3ada00cc6990132024c04b8b7f0c663464784855500661a4429986d1017629cc2e4887680070d1c0588065000644ac175802b171e3e44427400380ca024c00c80030162026404b8b7f053218cc1be8699012a026404980970da242f475b857b0cb611e436181af16de01a4409881108f62052034c099012605c42908b50803300640328633036a0df434c847900d100660588065017e03ec26380b905d600ac22e805f003102fe23382eb006e00ac5e840b186fa014634c86d100a101961be86990da2014436880b101820df434c80950132025c03280bb0aea483457a82c52256303a05dc86910da025404c86ab14123a7a032c87701761b4405880b501821a6432b916f051a02fc03282c320c901968b780bf0b92195c34c80910b5e01945088f9f220e19ac52c9234817f1b4404a8099012e44ac5398c0e81771b4405880c106fa1a6404a8099012e270405f912b181e29d453b82c3017636bc43d818711423aac45840bb8d3202c436880bf06fa270404a8099012e02ec4548637116902fe1be8357058a0db205dc37d13821b4406080950132025c8958c0f058a483434a80950132025c8958a770fee41fc68588a51d3e22aa058c6d1016102e64a38468816306e41be8699013711e4361408b877644aa041c14b0051016e8748e9e80af1d2c443886d00ae11e43da8029029620741bd805b10c615dc777405b813202543d383cb0a72217a02bc53310d1014623c8fca807f34a440d401d803a2bfa018c56914f100b65638bd6801f14c400382590d3a14bc018865300a20204016857516e6015c007914f007e39bc06d80c1057e030c9078c3700c900fe0078259005a14bc2ba80310ca62dcc89b869d000e014404084f502a6054401f813d10de0a5c5d2400f84b200b429785750062194c5b991370d3a001c028808109ea39548d9805b02a204f44378e47001d016e2ba852f0105015e12c802d0a5e15d4018865316e644dc34e800700a2020427a805b00ae39548d9803700720544041cb5b1cea2da404186ce80af00c4329802d16e61a740038051010214bc12c84f500ae022c8f9405782a6054401f80570279022e02d8259005a14bc2ba80310ca62dcc89b869d000e0144040853101b6030c5af8f8702860cd475482971c09016e016869d09ea272c03a8ec3092500b6018802d0646147c5b4402d80a224ec12c8031005a)) (q (ReplayFast.packedGroup 6 0x6600182ad1c15000e0d0865b1c6e0684401865d030a198432f82ad02fe058c356808508da05ac0b283130032421c35782b705721dcc0238cc10122405c1c18203000500660b28313055a05fc0b186ad003232840b08115033a0244064814e80331d843b1875500323274677818883430ab40bf880302c61ab40d2816513a2068c0c490870caa06820d2c6ad010a1b544e881890346421c3ff8ded0f9a061436590ad0af6344400241a393a20624298800518b2454a0d0c31319c2170429e419f89b2059a0cec31f150d066e309814c819314c40028c172095009669a814f006605940ff80c9004a167c5b84183806629ba040c18301022df41578b808103020415941998b4e00120cbc0c3066906560b0816302ae0ca40b241938b26022a0c1cc4916ea0ac462741278496060c1ae8c5481e7196407940df84b2037a000c001024d062e0008d7c8313000450d402f800200ba019c0010065015e000805680db00040364135800204d20c3c001142906160008a1c8307000431c41818002447a0bfc001225105f600083d082ef0004482417380022b8a0b7c001141905b6000888882d700044414169800228da0b3c00113f1059600089dc82c700044e64161800226ea0afc00114090576000898282b700044d141578002266a0a7c001126905360008964829700044bf41478e96022a051c7ff0f360df40bc81d104d6028c0fc8ea70a8e46720a2c4f7011502a619580b68007000c054414386220c544cf4001a29614c400041418ae64402088c111011504fe222813d8ab6022a098d047011504b60a991f282570f2c0024127945a266c894893513f21fbc38241258af6446207fc0ff11a1047e1dd808a805700ac8894035805600d2018c02b006100f6015803c823700ac62541198056477a08bc02b11e504560158528822300ac6f3410180561dba07ec02b141503e60158b8281e700ac42040ef805629e2073c02b15f90396015833881c700ac1dc40e180562d2206fc02b1bdd036e01586e281b300ac77440d78056380206ac02b1eb903460158914819b00ac11a40c780563e92061c02b19bd02f601586c2816f00ac34840b1867e419a055c02b0d163922027c00f009d02762b4808a8137001431580050c22258204bd1530009025630e80048117022c7a840938c220012045c539012d000e37d800280cb135c002405b879e001202ac539009718ac0024043931a172c2e683f3013900de2f6898880571a6c34c8ef2804b049410e400593ce00ac4f48005004a171c34c86d1006e362c5e3403799fe0cfc85e851f1f7d0096012802b13d1009600289e70da200943ab86ca8057184c4aa402580861afc35e86b3000a279c4188655004a196c32e879713d1009602a89cf131e0c4c3168025006e03dc0158085125219ec0ff87e2804b012c4f380050caa193c02a86b31a9a273c4df898f1006277c1438313004a022c1dd8095063e183202ac0550087010c401405580aa0d7c31686bd0d6600144f38dc51a9a19544aa89df131e0a1c1888537004b001407284e5010a369c545802480ab18b435f86bd0d66001434c89e7106201544df8c8500a1015635f86b30d7a20c4316803701ee26fa025c65713cd010e32789e6806f14dc002402ba2920212002c9550c5227b2000ccbb144e033400280010056186c4af892f13b21a7c50b40018bf61a8c066802b006e0d544d48001134e1ab401589b7187500de01b82a1233e19a42d7910b00562dec2e480d6806f1724327922d0d3600dc2d7804d015500de14c864f0b9202dc832402b8bf632ec015864f1c4500ae65d85fb019a001430d8a27010a24bc4da86a11b4213ba00bc33106dd0016002801719761a8c779864f0b921a6c1bb897320ca01343528b4b1d2e360443f90d70cd2386c7d54017997600ac4b791e6800b3bc40028cbb0b92193c00b803708b235748324037800a17ec65d85c90c9e005c6cc8d5d08be1a6c01b8b7b19bd00de74b8249066a1a442a98559025e1b2a00bccbb016236641228593053d001600b85fb1976010c03a8037000a098c5158bfa802f010c2fd861b19761a4c51487f70ffe30ec68587af0d421a243118a25002e1932021ccbb01862fea002c5fb197603a407e866b0086012c778869b0b92467c769829d01261b242bb90830d6e015470085010d22050c0e880051b020e2a025c0fd0ca621741498f7f0c923fac84a8a3e808732ec33580fd01f203a451380cd187e13b42bb80430d6e012c060908f01a9012e20c80950aee32ec51386030096467c7698d99045e264c3ea8e9715dd012e2fd861b0d12271a021ccbb0cd61b2201ac571020100be4cd880313a6171467082810f564372008c6d51ffa00bc0088988805f004436a8e83005e3f6c42a8bf90d922d0c6c48035023e092c29f8539068500be36a802f06a21a9a017ceb70cd63a0c3348011106609a45a18d891676085408f90bd005e14fc29c851f00ca14cc1fa402f8a72031a008c0111d6e48b40088b431d06010c06c85c90c9e19a43358a63160e0844017804b20ca01346c0809a8097036402180111d0648b45a1866b0cd22c1c5318211005e193c34d86d500961b0c1cc90bd0b92193c34d8b030a3214848ef91d513620d34068404b8a66016a017c69b0daa0de46e280e11bf6416429980bd0af1004606c804309ca) (ReplayFast.packedGroup 6 0x2b4c37e900480db30946178b6b0cea01b2040cc33010201b2032c4e503061abc3b9806480d301fc03083f30a5e13d42988edb23e6086c09a806902ee0d747338c2880d3018403f83f309ea14bc8f9813504363b6c298802909ca05dc6168adf005a06dc034407f80c213d403f852f018a47cc65b813717e10316030807f1db614bc01f8007043604d406584e502ee29fc0c1816711de021203fc13700c2055460b8061000e01fc9168c031a3a202203fc155000e1b742978007005200fc27a816709ca05dc40186a902ca02140bf820101f22a2c477403f80fe0182013cf8b004e031401f82a481ab06ac78840659e2201940ad40cf82ee13945c340c98bb23bca001c15706be3944001408b8082057c843838d0326006403c808b02c243b40048188808301040af40a3819205840af9087006e058c356838d00f20df432980fd010a13cc0678149014642d42228615030a182c0c480090139033e3a7815e8193421c01b81630d5a1abc3b980b28117421c3fb875f011605e4079836502c500de01b8ef281670e040a640a58346059204fc011001e421a03cc57101821aac2ba90870d5e1dcc3fe86eb0d6a02cc03c80b90026052c3d88d6a80f315c42ba80c10d56029484387f71a16027c35e8d5317261114401861500f21aac2a540b38ae203043558575210e1fdc685809f014a02cc6a9846f21c902fe0cf80848167136400940a58aee059a04fc6b51d61027609590e480cb405c0b4404d983e2bac0ba8bdc8087005432886dc806f193c0064017814a0622006c09d002e00344c480150d49005e1bb836b06ee005400b908701fa0034021803701ee0a8435587ff0f7205e42a6857b0d9e262431f837710e203540268b36806f01942228015001a06141bb80fd01ee16bc01b406580ca005c02186ab06ee421c3ff87b921c61542032c01506ee03f407b80650baa3bcc68e85e480cb005c843801500860ddc07e8ae90af61aac3ff87b90aa205e40328f6b013e03dc0598b2f0d9604bc35a89b90716049a059c377002e010c35590870ffe1ee42a8817906d5019600690590d9d010e279815e801b3bcc00a837701fa03dc9078291001a205c5154017801a00541bb80fd01ee2dcc00b8043241e173c30a866500ba48c403283bd019e45944f04079830a184c0ae401786ee44fc2ba80f3028a063c00b8e5502d62cda021c1850a62024a006c01506ee03f407b832b00f234fc03c8377112a0cac2988f870086003203cc37701fa005444a80f71ba20a8419580790d9e18fc08b837701fa005403c80f716d2262203cc3771ff203cc0bc857b00f2057a04ec0f30182022a044c4c9034901162c5804480cb03ec07580f11165011636c86ca808304ac76f403d80ca059a01cc4c7034900967f381b310c1006682a8085029e009400881ff007a058c00c80390122055a01cc38d02ae05b435586a9013a200c022818d0ca204540b9813d06261a2c0648e4b0c8a0bfc1508d89119200e405984a08033053c04281ff0022055c0b38ea30e661dc400c4025810a0e34008815702f2010435586a910060c4c0228167006613640128a8f20b629aa022c09d031a0642020c01102ae053c04281ff0dd21db400c403d829e00440ab86ad1ea61abc3b687350d5a0d7c04281ff0006059c1c983130e0a0d847514011829e00540b1801102ca3d4c3b6804120aa00f2020c0df02ce053c00a81630d5a00440b2857b0336162c042403d81120212008c1470daa037c0b3801502c6053c0bd80ef007a15b40af8045100616340b6801106f21b54020404586f21b540b6844722a21edc3e98f7d030a1cac0228041817e0ea201ec01502c605ec36a803d0082200c0c4800f02ce057c0be84f3053503be00a8163029e05ec36a80df02ce1ab43fb8d0b001e06a40af803d1bed037e00a81630d5a053c32c87f71a16037c36a837901de1f2c04e815f02f63ac478f40df802a058c06f814f1ea61db40428165011307fc044408b80ae064c04540df8cb215bc06f4005880600120dcc421000906de20f8004836b10b400241b3884a001203dc07b000906c62138004835f107400241ad885600120d5c4db000906a62a18578834b150c23341a18a8611a20cec5431a31022e2ae808a8323157c045418f8ac2022a0c6c459011505ce0c7808a82d7118404541158322022a079c18d01150326281808a818315ac04540a78ace022a02bc4fd011501467288050808f15cc05340318a6e0d1a00ac37501922c2400a80f3010a011c018800f02ca057c02b814f03fe31d43b680899cfe053202bc7d9008f022c08a815f09e60324584804702e61d3a023c08b022a057c1ba801501e60214064857701de059402383951be9011e045880300ea062404487c9018215dc32c8445008e3b14014404789a212941e4902d0f5a19cc6b640158192011c0c4816b002a059c401808b088e057c0be805682d7068432d8e3702ca05ac0428047217e059c0648b090339068e57d814e8343059c0b580850192200c0238189034227dc3eb879b0fa200540be41a182ce05ac0428047217e03245848803088e022c3a58165033b2bec3ec814e833707fc8ce416b82ce032440183bb0116111c02387c50311011e0a6816d008d045600a80c992de02be0cd8184808f184c0578184803335d40a640038032025c00184091311))) (q (q (ReplayFast.packedGroup 6 0x147c01f4011802201a2036c33f01cd01a659081b31925012603480488013002449340038216000a035c009028501a6004824280cb0264001406180123d7a02fc009020e000a02ec0090275016e043800280b30024082405580d6000a029c9ad000500c6018800280a3002473c404f8012374a026c0090595011e004837e808b00244174043a20e000a020c3c5000500fe85e8002807b00242d4403b9d6e000a01cc6d1000500de00480b8806b002410d40338012254a017c009063d00b60048352805700244b6402780123a4c4174021801201c2009c92b000e000c013802112f620e44b38acb005203fc29b8009000614e40ac80b903f6004c10d81ab14e2069c5d88845012205e4272894b1cd201da013c029001202e40fd83371ca2086c0ac835301fe2ea2010c0030176002400180b903fe1a543fc80030da21aac35488030c3e064c582860b12f9005630f8866801f33fc0014005801e06e4002400f964e2c8c2a38ace8013000c29b8539010a06ac0018fdb0012148c28e853901361424709802a8013000c00785390012012c0104009800614dc042800903f2003c29c85a50f921ea43e6804b000614dc00085390dae2b2c4ac902d005604440608c7b0c9e03dc63e89508013000c00780290a7200040138033005a002404d85c701ae3112004c0031fb61b5c007837b0052009c019802d005e34b429b80850a7200043e38113002a002428f8277004100ce001837b0dae00cc09483a88067000c7ed837b0a7214dc36b8033006a34b403782390fe6180201ac003006614e429b809b0c0e13b2019c0030a7214dc522402f80023b22013c0030a721b5c0564021800600044ac837b0dae016c095895f052a255a007c0030a72012c0018537005e14e401089951a520d44000815901fe253c6748bc5001e2e4419d851b018e2ef2010c003005214dc042802f0002056429c8021005a009c01a81fd0066012c07f4033955e06b40814027800614e429b84e5091e1234013402180060d4429b8085005214e440f82fd1cce0234047802101d2098c01981fd006b012c48840338002056408480ff176100be5a9800280570254025895e804f001c00180011dde0e64011815901fe2444014808500061b5c0fe8aaf03662eb428f86ca804714e4001401d80c600aa00dcb9f00050066355804b021e006409180d5132d006641a8095122d005e02681ad035e2bb200ac00d001200460d681af164900360da81b103722c72004cb2117d230b40ba8028800b0014568400780aa000e000800d0012421c0088003000e058a006c009001a058c00180751de50036021800c8013000484381670036005435681251ed6000400b817d03120054356801b0b36421c0b2801d0d5e1dcc00480b302c1005e00a86ad0036166c843801902ca02fc0b387fd0f3236d4222802308ee200c05181570192005a011c0150d5a006c2cd9087003201e40b281670326022c278813c803b0054356801b210e059c00c815f008201e404e812b09e2064c09f8db48037006c02280848037007400d8803010a047c011818913e2062a011c1670da603b408f8803088e008c0c2872b034a0044843816f23322a3401e80731529008e08f8447002a1ab432e8f7d0fa61ff40a7867f1af5007600d8187023e200c0b38447002a0d7c0bf86d31a9a18d4544808900721b1a00dc0850da6006c01a809e803700541af80850192062432785c9023e1b4c83289731aba16344004019814a059a00ac0150032058a00ac01502c5006600380370db9001e0038051240e02ba003c001029e055c84381650032162c0c980850d560242000c53300ba14cc0008359000d003e55e81b31795001e29980290a62001c2978edb02ee13940078253163206cc03e400f8a62265429885330052001c2978edb02ee13945e18a9115260004614817117c6453c2908523182604c46488c8b010a059c2a381af1b69001e299801b0a62003c00e81510a2a14bc005897317d603dc0038096803b013c00dc3ed0a5e007400d85310a660004272817706b6086c09a8c28803b14bc298853309ea13940bb8023152214541c5801d1c260614007802e803b14cc29880230a2a006c503801d04ba000427a868d02720cd44ba80f500b200cc06740238a6600041ac401b803614541c5401b8c3214cc298800f0002200c00d852f00460d6c272861902ee2a440ca402382a2054c00d800110661454179401b801e280a003c00109ea33ac06b8196800b2cac2a38b2c800314cc03084f5000200141f183e7012e171c068816d09f50016002800100c213d400386bd0a62145c00d85c70135001e03084f5000e000401585ea800b001c27a80010056018427a91f302a2002c179400180c213d41f9812d0a5e0184004806107e600144b98000800b14bc03083f30042001400384f5004e1acc35a90f30bd5000603083f30046017c8fb852f000e0164272817703060002011c0070a5e01841f98023005213d476d851709ca1af405381a10136171c67585e902ce1f3c5548341016a17f2002c061000e01fc297802900d2014c02f805902a6086c09a803f000a1344023835d030201ec56c4005826a086c1f9838b10061aa401d80230bb2141c032846d0ae619540a0883f1cbe128c4ed8185097a03a4094908d0ce20204002806d07ae06dc3bd8ad71536) (ReplayFast.packedGroup 4 0x4c06c89c3004e03942f0800300460bf401c819d00160014061801d020201ac12c852d10620b6c01e804b00cd0016011809300160bf427f851b0a3202ac7548005006e034c0d9802b190100860c9803e8027028402183b701ba015c07040118046014c04d4003800e008c000802f00c2000c010804d048e45bc0558013006600444b985c90c9604cc77040338ba2171c0704011800600e44d74007a0ca001c0178003009e09646d7865722de016c5b24007a0ca00e400382591b5e195c8b782d700b629ca003d0651ca20004011803f0a3e1464004800700220212003c53f000e26540198be6804f00e463940159ca200d40ac8015004e2abc13e8ba0807739440288003009e0722019cde50d7a1afc6544007806a05640038059113e2e9c019827b174100ce5708ba704b609d45d140279ca2009a009c00f023201b40044011959600a4584868300650026007811b0075001e72880070012056418982ad005e00d402e8ba6800f001c0194009801200a4037806511f61aa407f80131ca20042037c6430c2603fa032c0ff00ca419400a4065855a014c1254011a1b60212006c00d002100c6032819d00624732020c59709860102035c001076a018c716813321cd00de0da8004801300240418036805701ac4a683130055004e34b801280d3)) (q (ReplayFast.packedGroup 3 0x664002804109da047400d8337016e002419680b100162f4412581c9055a1fd4022400d80d21a2c3468009176a00fa005c069004600e40038e6700be06640028e510036139429f8029008a005c06d8048800f01a401c80070d161a340048a5a800f003c0118069001a0bf4003808d003e023c074881f1f0a26546f280271ca200e4010803f0a3202a405b819d016207244d7804703ee0062002c0030022008c728803909ca048491985c7135d000e00380270046394401c85df0bc203644e18021000a0674001805f09ca124424681c9008e02f2002c0d9004e089c1958055019a038a001c00f000e177c010801100c6) (q (ReplayFast.packedGroup 2 0x1b947128e510c0a004401a801500161244033401180d2181400080050046000c1fa83fb032600c471086e51c4a00ec29f8342801b1474810400b8002008c00280031c421b9471280691ca200d400a80250219001600280078a3200fa002c00f0046394400384e5001a008406c8031004e03940348e6700be) (ReplayFast.packedGroup 1 0x3c01680690006000400380088007148401f4001807200043468a5a80030004002802300060fd41fd8069001a14b40c980311c42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28941 : (runProg 6 (evenMask 217) (s28941,get4 s28941 0) p28941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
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
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h46 h52 h54 h56 h64 h76 h84 h90 h95 h107 h108 h120 h127
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28941 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z777,(R (R Z5377 u26 26) u90 90),Z777,Z777⟩,⟨Z1765,(R Z7322 u28 28),Z1765,Z1765⟩,(R (R Z2660 u116 116) u123 123)⟩,⟨⟨Z164,(R (R Z4300 u26 26) u90 90),Z164,Z164⟩,⟨Z1023,(R Z6409 u28 28),Z1023,Z1023⟩,⟨Z1951,Z7713,Z1951,Z1951⟩,(R u57 Z2939 57)⟩,⟨⟨Z334,(R Z4836 u76 76),Z334,Z334⟩,⟨(R u71 Z1174 71),Z6812,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 (R u107 Z2125 107) 121),Z3378⟩,⟨⟨Z621,(R Z5170 u84 84),Z621,Z621⟩,⟨Z1554,Z6985,Z1554,Z1554⟩,(R Z2425 u63 63),Z3644⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4072,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z810 u76 76),Z5462,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u52 Z1824 52),Z7412,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u52 Z2680 52)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4539,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1067,Z6719,Z1067,Z1067⟩,Z1974,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z366 71),Z4930,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6858,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u108 (R u107 Z2222 107) 108),Z3441⟩,⟨⟨Z654,Z5266,Z654,Z654⟩,⟨Z1651,Z7068,Z1651,Z1651⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3691⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4172 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,Z5683,Z864,Z864⟩,⟨(R u108 Z1862 108),Z7500,(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2761⟩,⟨⟨Z293,(R Z4734 u76 76),Z293,Z293⟩,⟨Z1106,Z6753,Z1106,Z1106⟩,(R u71 Z2012 71),(R u126 Z3209 126)⟩,⟨⟨(R u65 Z428 65),Z5034,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1370,Z6893,Z1370,Z1370⟩,(R u108 (R Z2294 u76 76) 108),Z3498⟩,⟨⟨Z692,(R (R Z5329 u26 26) u90 90),Z692,Z692⟩,⟨(R u65 Z1701 65),(R Z7118 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2507,Z3754⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4268 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,Z5855,Z958,Z958⟩,⟨Z1914,(R (R Z7588 u28 28) u95 95),Z1914,Z1914⟩,(R u56 Z2829 56)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,Z6793,Z1129,Z1129⟩,Z2069,Z3322⟩,⟨⟨Z493,(R (R (R Z5083 u26 26) u84 84) u90 90),Z493,Z493⟩,⟨Z1461,Z6927,Z1461,Z1461⟩,(R Z2346 u125 125),Z3594⟩,⟨⟨(R u7 Z719 7),(R (R Z5353 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,(R Z7217 u28 28),Z1744,Z1744⟩,Z2605,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3976 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z782,(R (R Z5391 u26 26) u90 90),Z782,Z782⟩,⟨(R Z1789 u43 43),(R Z7333 u28 28),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R Z2665 u123 123)⟩,⟨⟨(R Z189 u76 76),(R (R Z4308 u26 26) u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1044,Z6469,Z1044,Z1044⟩,⟨Z1959,(R Z7747 u28 28),Z1959,Z1959⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z338 7),(R Z4857 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1187,Z6818,Z1187,Z1187⟩,(R (R Z2157 u44 44) u46 46),Z3385⟩,⟨⟨Z631,(R Z5185 u84 84),Z631,Z631⟩,⟨(R Z1578 u63 63),Z7037,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u127 Z2430 127),Z3651⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4124 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z819 1),Z5560,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1831,(R Z7448 u28 28),Z1831,Z1831⟩,(R u56 (R u52 Z2684 52) 56)⟩,⟨⟨Z269,Z4627,Z269,Z269⟩,⟨Z1074,Z6725,Z1074,Z1074⟩,(R u7 Z1981 7),(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z370 71),(R (R Z4940 u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),Z6868,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u107 Z2230 107),Z3447⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5314 u26 26) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1656 u95 95),(R Z7072 u28 28),(R Z1656 u95 95),(R Z1656 u95 95)⟩,Z2484,Z3708⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4192 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5696,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1893,Z7505,Z1893,Z1893⟩,(R Z2769 u125 125)⟩,⟨⟨Z297,(R Z4739 u76 76),Z297,Z297⟩,⟨Z1114,Z6764,Z1114,Z1114⟩,(R u71 Z2019 71),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z440,(R Z5062 u84 84),Z440,Z440⟩,⟨(R (R Z1390 u95 95) u123 123),Z6898,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,Z2313,Z3505⟩,⟨⟨Z699,(R (R Z5334 u26 26) u90 90),Z699,Z699⟩,⟨Z1712,Z7147,Z1712,Z1712⟩,(R u121 Z2538 121),Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4275 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),Z6030,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1922,(R Z7592 u28 28),Z1922,Z1922⟩,(R u127 Z2865 127)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R Z6797 u95 95),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2079 u120 120),Z3331⟩,⟨⟨(R Z519 u43 43),(R Z5117 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z6936 u28 28),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u126 Z2382 126),Z3611⟩,⟨⟨(R u7 Z725 7),(R (R Z5358 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1753,Z7267,Z1753,Z1753⟩,Z2611,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4007 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z798,(R (R Z5397 u26 26) u90 90),Z798,Z798⟩,⟨(R u107 Z1799 107),Z7347,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u56 (R u52 Z2672 52) 56)⟩,⟨⟨Z194,Z4416,Z194,Z194⟩,⟨Z1051,(R Z6549 u28 28),Z1051,Z1051⟩,⟨Z1963,(R Z7760 u28 28),Z1963,Z1963⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u56 Z1195 56),Z6834,(R u56 Z1195 56),(R u56 Z1195 56)⟩,(R u108 Z2173 108),Z3413⟩,⟨⟨Z644,(R (R Z5197 u26 26) u90 90),Z644,Z644⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7048,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u107 Z2438 107),Z3666⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4131 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),Z5606,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z1846 108),Z7469,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R Z2740 u54 54)⟩,⟨⟨Z285,Z4659,Z285,Z285⟩,⟨Z1079,Z6735,Z1079,Z1079⟩,(R u7 Z1990 7),(R u126 Z3200 126)⟩,⟨⟨(R u1 Z392 1),(R (R Z4947 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z6885,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u108 (R u107 Z2270 107) 108),Z3454⟩,⟨⟨Z683,(R (R Z5319 u26 26) u90 90),Z683,Z683⟩,⟨(R u1 Z1666 1),Z7077,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2489,Z3733⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4236,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5741,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1899,Z7516,Z1899,Z1899⟩,(R u126 Z2806 126)⟩,⟨⟨(R u7 Z305 7),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1119,Z6774,Z1119,Z1119⟩,Z2030,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z473,(R (R (R Z5074 u26 26) u84 84) u90 90),Z473,Z473⟩,⟨Z1427,Z6911,Z1427,Z1427⟩,(R Z2320 u46 46),Z3521⟩,⟨⟨Z703,(R (R Z5341 u26 26) u90 90),Z703,Z703⟩,⟨Z1729,Z7185,Z1729,Z1729⟩,(R u121 Z2547 121),Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4286 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u52 Z974 52),Z6111,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1928,Z7613,Z1928,Z1928⟩,(R Z2874 u120 120)⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),Z6803,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2083,Z3353⟩,⟨⟨Z547,(R Z5132 u84 84),Z547,Z547⟩,⟨(R (R Z1499 u95 95) u125 125),Z6941,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R u126 Z2390 126),Z3618⟩,⟨⟨(R u71 Z742 71),(R (R Z5365 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1757,Z7296,Z1757,Z1757⟩,(R u52 Z2620 52),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4056,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z806 u76 76),(R (R Z5404 u26 26) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1818,Z7378,Z1818,Z1818⟩,(R u52 Z2676 52)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4484,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1058,Z6715,Z1058,Z1058⟩,⟨Z1969,Z7826,Z1969,Z1969⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z362 71),(R Z4916 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1210,(R Z6843 u28 28),Z1210,Z1210⟩,(R u108 (R u107 Z2216 107) 108),Z3425⟩,⟨⟨Z650,(R (R Z5204 u26 26) u90 90),Z650,Z650⟩,⟨Z1644,(R Z7058 u28 28),Z1644,Z1644⟩,(R u127 (R u107 Z2446 107) 127),Z3675⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4152 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z853 65),Z5648,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 Z1853 108),(R Z7491 u28 28),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2749⟩,⟨⟨Z289,Z4688,Z289,Z289⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z6739 u95 95),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u7 Z1996 7),(R u126 Z3205 126)⟩,⟨⟨(R u65 Z421 65),Z4979,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1352,Z6889,Z1352,Z1352⟩,(R u108 (R u107 Z2276 107) 108),Z3470⟩,⟨⟨Z687,(R (R Z5323 u26 26) u90 90),Z687,Z687⟩,⟨(R u65 Z1694 65),Z7096,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u108 Z2497 108),Z3739⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4263 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z940,Z5824,Z940,Z940⟩,⟨Z1905,Z7571,Z1905,Z1905⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z310 7),(R (R Z4760 u76 76) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1125,(R Z6783 u28 28),Z1125,Z1125⟩,(R u56 Z2044 56),(R u126 Z3306 126)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z5078 u26 26) u84 84) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6920,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2339,Z3545⟩,⟨⟨(R u7 Z710 7),(R (R Z5346 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1738,Z7203,Z1738,Z1738⟩,Z2560,Z3809⟩⟩,⟨⟨⟨Z158,(R (R Z4292 u26 26) u90 90),Z158,Z158⟩,⟨Z982,Z6307,Z982,Z982⟩,⟨(R Z1947 u54 54),Z7636,(R Z1947 u54 54),(R Z1947 u54 54)⟩,(R u56 (R u52 Z2897 52) 56)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R Z6808 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2117 121),Z3372⟩,⟨⟨Z599,(R Z5150 u84 84),Z599,Z599⟩,⟨(R u126 Z1541 126),(R Z6961 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2396,Z3633⟩,⟨⟨Z758,(R (R Z5371 u26 26) u90 90),Z758,Z758⟩,⟨Z1761,Z7302,Z1761,Z1761⟩,Z2651,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z778,(R (R Z5378 u26 26) u90 90),Z778,Z778⟩,⟨Z1768,Z7325,Z1768,Z1768⟩,(R (R Z2661 u116 116) u123 123)⟩,⟨⟨Z165,(R (R Z4305 u26 26) u90 90),Z165,Z165⟩,⟨Z1025,(R Z6410 u28 28),Z1025,Z1025⟩,⟨Z1952,(R Z7741 u28 28),Z1952,Z1952⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z335 7),(R Z4838 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,Z6813,Z1182,Z1182⟩,(R u121 Z2126 121),Z3380⟩,⟨⟨Z625,(R Z5176 u84 84),Z625,Z625⟩,⟨Z1556,(R Z6993 u28 28),Z1556,Z1556⟩,(R (R Z2426 u43 43) u63 63),Z3645⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4076,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,Z5467,Z811,Z811⟩,⟨Z1825,(R Z7413 u28 28),Z1825,Z1825⟩,(R u52 Z2681 52)⟩,⟨⟨Z247,Z4548,Z247,Z247⟩,⟨Z1070,Z6720,Z1070,Z1070⟩,Z1975,Z3071⟩,⟨⟨(R u71 Z367 71),(R (R Z4937 u26 26) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1232 u120 120),Z6863,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u108 (R u107 Z2224 107) 108),Z3443⟩,⟨⟨Z657,Z5296,Z657,Z657⟩,⟨Z1652,Z7069,Z1652,Z1652⟩,(R (R Z2478 u46 46) u64 64),Z3692⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4176 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z877,Z5685,Z877,Z877⟩,⟨(R Z1867 u116 116),Z7501,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z2764⟩,⟨⟨Z294,(R (R (R Z4735 u26 26) u76 76) u90 90),Z294,Z294⟩,⟨Z1108,(R Z6754 u28 28),Z1108,Z1108⟩,(R u71 Z2013 71),(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R u65 Z430 65),Z5040,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,Z6894,Z1375,Z1375⟩,Z2295,Z3500⟩,⟨⟨Z693,(R (R Z5330 u26 26) u90 90),Z693,Z693⟩,⟨(R u65 Z1703 65),(R Z7132 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2512 57),Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4271 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z964 u84 84),Z5858,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1919,(R Z7589 u28 28),Z1919,Z1919⟩,Z2838⟩,⟨⟨(R u71 Z318 71),(R Z4771 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),Z6794,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2074,Z3324⟩,⟨⟨Z514,(R (R (R Z5084 u26 26) u84 84) u90 90),Z514,Z514⟩,⟨(R Z1469 u30 30),Z6932,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R Z2347 u125 125),Z3596⟩,⟨⟨(R u7 Z720 7),(R (R Z5355 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,(R Z7252 u28 28),Z1746,Z1746⟩,(R Z2607 u116 116),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3984 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z783,(R (R Z5392 u26 26) u90 90),Z783,Z783⟩,⟨(R Z1790 u43 43),Z7335,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u56 (R u52 Z2667 52) 56)⟩,⟨⟨(R Z190 u84 84),Z4380,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1046,Z6473,Z1046,Z1046⟩,⟨Z1960,(R Z7749 u28 28),Z1960,Z1960⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z339 7),(R Z4881 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u56 Z1189 56),Z6822,(R u56 Z1189 56),(R u56 Z1189 56)⟩,(R (R Z2159 u44 44) u46 46),Z3386⟩,⟨⟨Z632,(R Z5188 u84 84),Z632,Z632⟩,⟨(R Z1579 u63 63),Z7038,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u127 (R u107 Z2433 107) 127),Z3661⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),Z5562,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1834 52),Z7461,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u56 (R u52 Z2685 52) 56)⟩,⟨⟨Z270,Z4635,Z270,Z270⟩,⟨Z1075,Z6726,Z1075,Z1075⟩,(R u7 Z1984 7),(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z386,(R (R Z4942 u26 26) u90 90),Z386,Z386⟩,⟨(R u121 Z1274 121),Z6869,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u107 Z2233 107),Z3449⟩,⟨⟨Z679,(R (R Z5315 u26 26) u90 90),Z679,Z679⟩,⟨Z1658,Z7074,Z1658,Z1658⟩,(R u108 Z2485 108),Z3710⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4200,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5700,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1894,(R Z7512 u28 28),Z1894,Z1894⟩,(R Z2770 u125 125)⟩,⟨⟨Z298,(R Z4746 u76 76),Z298,Z298⟩,⟨Z1115,Z6766,Z1115,Z1115⟩,(R u71 Z2021 71),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z453,(R Z5063 u84 84),Z453,Z453⟩,⟨(R Z1391 u123 123),Z6900,(R Z1391 u123 123),(R Z1391 u123 123)⟩,(R Z2316 u46 46),Z3506⟩,⟨⟨Z700,(R (R Z5335 u26 26) u90 90),Z700,Z700⟩,⟨Z1723,Z7153,Z1723,Z1723⟩,(R u121 Z2541 121),Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4276 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,Z6059,Z969,Z969⟩,⟨Z1923,(R Z7594 u28 28),Z1923,Z1923⟩,(R u127 Z2866 127)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),Z6798,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2080 u120 120),Z3335⟩,⟨⟨(R u107 Z535 107),(R Z5120 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1496 u95 95) u125 125),Z6938,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R u126 Z2384 126),Z3613⟩,⟨⟨(R u71 Z733 71),(R (R Z5359 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1754,Z7278,Z1754,Z1754⟩,(R Z2612 u116 116),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4019 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z800,(R (R Z5399 u26 26) u90 90),Z800,Z800⟩,⟨(R u107 Z1805 107),(R Z7357 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u56 (R u52 Z2673 52) 56)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4452,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1053,(R Z6551 u28 28),Z1053,Z1053⟩,⟨Z1965,Z7798,Z1965,Z1965⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z343 7),(R Z4908 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u56 Z1197 56),Z6838,(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R u108 Z2175 108),Z3417⟩,⟨⟨Z646,(R (R Z5198 u26 26) u90 90),Z646,Z646⟩,⟨(R (R Z1630 u30 30) u64 64),Z7053,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u127 (R u107 Z2439 107) 127),Z3668⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4132 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),Z5615,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1848,Z7473,Z1848,Z1848⟩,(R Z2741 u54 54)⟩,⟨⟨Z286,Z4676,Z286,Z286⟩,⟨Z1082,Z6736,Z1082,Z1082⟩,(R u7 Z1992 7),(R u126 Z3201 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z4948 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z6886,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u108 (R u107 Z2271 107) 108),Z3456⟩,⟨⟨Z684,(R (R Z5320 u26 26) u90 90),Z684,Z684⟩,⟨(R u1 Z1672 1),Z7083,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u108 Z2491 108),Z3735⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4248,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,Z5772,Z917,Z917⟩,⟨Z1900,Z7521,Z1900,Z1900⟩,(R u126 Z2807 126)⟩,⟨⟨(R u7 Z306 7),(R (R Z4754 u76 76) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1121,Z6779,Z1121,Z1121⟩,(R u56 Z2038 56),(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z484,(R (R (R Z5075 u26 26) u84 84) u90 90),Z484,Z484⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6912,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2332,Z3524⟩,⟨⟨Z704,(R (R Z5342 u26 26) u90 90),Z704,Z704⟩,⟨Z1734,(R Z7192 u28 28),Z1734,Z1734⟩,(R u121 Z2548 121),Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4287 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,(R Z6131 u28 28),Z976,Z976⟩,⟨Z1931,Z7617,Z1931,Z1931⟩,(R u56 (R u52 Z2884 52) 56)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4791 u26 26) u76 76) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),Z6805,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u57 Z2089 57),Z3355⟩,⟨⟨Z548,(R Z5133 u84 84),Z548,Z548⟩,⟨(R u126 Z1530 126),Z6948,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u126 Z2391 126),Z3619⟩,⟨⟨(R u71 Z746 71),(R (R Z5366 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,(R Z7297 u28 28),Z1758,Z1758⟩,(R u52 Z2623 52),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4058 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z807 u76 76),(R (R Z5406 u26 26) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1819,Z7398,Z1819,Z1819⟩,(R u56 (R u52 Z2677 52) 56)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4496,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1060,Z6716,Z1060,Z1060⟩,Z1971,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z363 71),(R Z4919 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,(R Z6849 u95 95),Z1222,Z1222⟩,(R u108 (R u107 Z2217 107) 108),Z3427⟩,⟨⟨Z651,(R (R Z5206 u26 26) u90 90),Z651,Z651⟩,⟨Z1646,Z7061,Z1646,Z1646⟩,Z2454,Z3677⟩⟩,⟨⟨⟨Z35,(R Z4160 u84 84),Z35,Z35⟩,⟨(R u65 Z854 65),Z5661,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z1855 108),(R Z7492 u95 95),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2755⟩,⟨⟨Z290,Z4704,Z290,Z290⟩,⟨(R (R Z1102 u30 30) u54 54),Z6741,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u7 Z1997 7),(R u126 Z3206 126)⟩,⟨⟨(R u65 Z422 65),Z4989,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z6890,Z1358,Z1358⟩,(R u108 Z2279 108),Z3471⟩,⟨⟨Z689,(R (R Z5325 u26 26) u90 90),Z689,Z689⟩,⟨(R u65 Z1695 65),(R Z7097 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u108 Z2498 108),Z3750⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4264 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z941,Z5826,Z941,Z941⟩,⟨Z1908,Z7577,Z1908,Z1908⟩,Z2825⟩,⟨⟨(R u7 Z314 7),(R (R Z4761 u76 76) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1126,Z6785,Z1126,Z1126⟩,(R u56 Z2047 56),Z3318⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5080 u26 26) u84 84) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6922 u28 28),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R Z2342 u125 125),Z3547⟩,⟨⟨(R u7 Z713 7),(R (R Z5348 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1740,Z7204,Z1740,Z1740⟩,(R u52 Z2576 52),Z3823⟩⟩,⟨⟨⟨Z161,(R (R Z4295 u26 26) u90 90),Z161,Z161⟩,⟨(R u52 Z983 52),(R Z6309 u28 28),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7637,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4795 u26 26) u76 76) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R Z6809 u95 95),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2119 121),Z3373⟩,⟨⟨Z609,(R Z5151 u84 84),Z609,Z609⟩,⟨(R u126 Z1542 126),Z6964,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2401,Z3635⟩,⟨⟨Z770,(R (R Z5374 u26 26) u90 90),Z770,Z770⟩,⟨Z1762,Z7308,Z1762,Z1762⟩,Z2652,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z779,(R (R Z5380 u26 26) u90 90),Z779,Z779⟩,⟨(R Z1787 u43 43),Z7326,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R Z2663 u116 116) u123 123)⟩,⟨⟨Z166,(R (R Z4306 u26 26) u90 90),Z166,Z166⟩,⟨Z1030,(R Z6411 u28 28),Z1030,Z1030⟩,⟨Z1954,(R Z7742 u28 28),Z1954,Z1954⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z336 7),(R Z4842 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1183,Z6815,Z1183,Z1183⟩,(R u121 Z2128 121),Z3382⟩,⟨⟨Z628,(R Z5178 u84 84),Z628,Z628⟩,⟨Z1574,(R Z6995 u28 28),Z1574,Z1574⟩,(R (R Z2427 u43 43) u63 63),Z3647⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4096,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),Z5482,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 Z1828 52),Z7436,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u52 Z2682 52)⟩,⟨⟨Z267,Z4575,Z267,Z267⟩,⟨Z1072,Z6723,Z1072,Z1072⟩,Z1976,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u71 Z368 71),(R (R Z4938 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6864,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u107 Z2226 107),Z3445⟩,⟨⟨Z663,Z5308,Z663,Z663⟩,⟨(R Z1654 u95 95),Z7070,(R Z1654 u95 95),(R Z1654 u95 95)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3696⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4184 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z897,Z5691,Z897,Z897⟩,⟨Z1871,(R Z7503 u95 95),Z1871,Z1871⟩,(R Z2766 u125 125)⟩,⟨⟨Z295,(R Z4737 u76 76),Z295,Z295⟩,⟨Z1112,Z6757,Z1112,Z1112⟩,(R u71 Z2016 71),(R u127 Z3245 127)⟩,⟨⟨(R u65 Z431 65),Z5052,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1381,Z6895,Z1381,Z1381⟩,Z2308,Z3501⟩,⟨⟨Z695,(R (R Z5332 u26 26) u90 90),Z695,Z695⟩,⟨(R u65 Z1704 65),(R Z7140 u95 95),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2518 57),Z3757⟩⟩,⟨⟨⟨Z87,(R (R Z4272 u26 26) u90 90),Z87,Z87⟩,⟨(R Z966 u84 84),Z6002,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1920,(R Z7590 u28 28),Z1920,Z1920⟩,(R u127 Z2862 127)⟩,⟨⟨(R u71 Z319 71),(R Z4777 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),Z6795,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2077 u120 120),Z3326⟩,⟨⟨(R Z515 u43 43),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1470 u30 30),Z6934,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u126 Z2377 126),Z3608⟩,⟨⟨(R u7 Z722 7),(R (R Z5356 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1750,(R Z7262 u95 95),Z1750,Z1750⟩,(R Z2608 u116 116),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z787,(R (R Z5393 u26 26) u90 90),Z787,Z787⟩,⟨(R Z1791 u43 43),Z7336,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u52 Z2669 52)⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4400,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1047,Z6509,Z1047,Z1047⟩,⟨Z1961,(R Z7753 u28 28),Z1961,Z1961⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z340 7),(R Z4887 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 Z1191 56),(R Z6829 u28 28),(R u56 Z1191 56),(R u56 Z1191 56)⟩,(R u108 Z2164 108),Z3388⟩,⟨⟨Z635,(R (R Z5195 u26 26) u90 90),Z635,Z635⟩,⟨Z1606,Z7042,Z1606,Z1606⟩,(R u127 Z2435 127),Z3663⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),Z5582,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 Z1837 52),Z7463,(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z2719⟩,⟨⟨Z271,Z4644,Z271,Z271⟩,⟨Z1076,Z6732,Z1076,Z1076⟩,(R u7 Z1986 7),(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z387,(R (R Z4945 u26 26) u90 90),Z387,Z387⟩,⟨(R u121 Z1276 121),Z6875,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R u107 Z2241 107) u123 123),Z3451⟩,⟨⟨Z680,(R (R Z5316 u26 26) u90 90),Z680,Z680⟩,⟨Z1659,Z7075,Z1659,Z1659⟩,(R u108 Z2487 108),Z3712⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4208,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5703,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1895,(R Z7513 u95 95),Z1895,Z1895⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 Z302 7),(R Z4749 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1116,Z6767,Z1116,Z1116⟩,(R u71 Z2022 71),(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩,⟨⟨(R Z461 u26 26),(R Z5068 u84 84),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R Z1392 u95 95) u123 123),Z6901,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R Z2318 u46 46),Z3517⟩,⟨⟨Z701,(R (R Z5338 u26 26) u90 90),Z701,Z701⟩,⟨Z1724,Z7158,Z1724,Z1724⟩,(R u121 Z2542 121),Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4283 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,(R Z6063 u28 28),Z971,Z971⟩,⟨Z1924,(R Z7596 u28 28),Z1924,Z1924⟩,(R u127 Z2868 127)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4787 u26 26) u76 76) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),Z6799,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2081 u120 120),Z3351⟩,⟨⟨(R u107 Z538 107),(R Z5122 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1497 u95 95) u125 125),Z6939,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R u126 Z2386 126),Z3615⟩,⟨⟨(R u71 Z736 71),(R (R Z5361 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1755,Z7293,Z1755,Z1755⟩,Z2613,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4035 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z804,(R (R Z5401 u26 26) u90 90),Z804,Z804⟩,⟨(R u107 Z1808 107),(R Z7364 u95 95),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u52 Z2674 52)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4464,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,Z6653,Z1054,Z1054⟩,⟨Z1966,Z7803,Z1966,Z1966⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z344 7),(R Z4914 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u56 Z1200 56),(R Z6840 u28 28),(R u56 Z1200 56),(R u56 Z1200 56)⟩,(R u108 Z2177 108),Z3422⟩,⟨⟨Z647,(R (R Z5200 u26 26) u90 90),Z647,Z647⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7054,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u107 Z2440 107),Z3670⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4136 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z5630,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 Z1849 108),Z7489,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R Z2743 u54 54)⟩,⟨⟨Z287,Z4679,Z287,Z287⟩,⟨Z1088,Z6737,Z1088,Z1088⟩,(R u7 Z1993 7),(R u126 Z3202 126)⟩,⟨⟨(R u65 Z415 65),(R (R Z4950 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1282 u90 90),Z6887,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u108 (R u107 Z2273 107) 108),Z3458⟩,⟨⟨Z685,(R (R Z5321 u26 26) u90 90),Z685,Z685⟩,⟨(R u65 Z1689 65),Z7084,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u108 Z2493 108),Z3737⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4256 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,Z5821,Z926,Z926⟩,⟨Z1902,(R Z7525 u28 28),Z1902,Z1902⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z308 7),(R (R Z4755 u76 76) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1123,Z6780,Z1123,Z1123⟩,Z2041,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5076 u26 26) u84 84) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6917,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2334,Z3531⟩,⟨⟨Z705,(R (R Z5344 u26 26) u90 90),Z705,Z705⟩,⟨Z1735,Z7194,Z1735,Z1735⟩,(R u121 Z2550 121),Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4288 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u52 Z977 52),Z6269,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1937,Z7622,Z1937,Z1937⟩,(R u56 (R u52 Z2885 52) 56)⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),Z6806,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 (R u107 Z2112 107) 121),Z3357⟩,⟨⟨Z551,(R Z5136 u84 84),Z551,Z551⟩,⟨(R u126 Z1535 126),Z6952,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u126 Z2393 126),Z3620⟩,⟨⟨(R u71 Z749 71),(R (R Z5367 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1759,Z7300,Z1759,Z1759⟩,Z2630,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4059 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z808,(R (R Z5410 u26 26) u90 90),Z808,Z808⟩,⟨(R u52 Z1821 52),Z7400,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u56 (R u52 Z2678 52) 56)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4508,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1062,Z6717,Z1062,Z1062⟩,Z1972,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z364 71),(R (R Z4921 u26 26) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1229 u84 84),Z6856,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u108 (R u107 Z2219 107) 108),Z3428⟩,⟨⟨Z652,Z5240,Z652,Z652⟩,⟨Z1649,Z7062,Z1649,Z1649⟩,Z2463,Z3689⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4168 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),Z5665,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1857,Z7496,Z1857,Z1857⟩,Z2757⟩,⟨⟨Z291,Z4716,Z291,Z291⟩,⟨Z1103,Z6743,Z1103,Z1103⟩,(R u71 Z2007 71),(R u126 Z3207 126)⟩,⟨⟨(R u65 Z424 65),Z4995,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1359,(R Z6891 u28 28),Z1359,Z1359⟩,(R u108 Z2280 108),Z3472⟩,⟨⟨Z690,(R (R Z5327 u26 26) u90 90),Z690,Z690⟩,⟨(R u65 Z1698 65),Z7102,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u108 Z2499 108),Z3752⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4266 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z942,Z5833,Z942,Z942⟩,⟨Z1909,(R Z7578 u28 28),Z1909,Z1909⟩,(R u56 Z2826 56)⟩,⟨⟨(R u7 Z315 7),(R (R Z4762 u76 76) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1127,Z6786,Z1127,Z1127⟩,Z2048,Z3319⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6925,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R Z2344 u125 125),Z3550⟩,⟨⟨(R u7 Z714 7),(R (R Z5350 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1741,Z7207,Z1741,Z1741⟩,(R Z2585 u54 54),Z3827⟩⟩,⟨⟨⟨Z162,(R (R Z4296 u26 26) u90 90),Z162,Z162⟩,⟨(R u52 Z986 52),(R Z6311 u28 28),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7638,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),Z6810,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 (R u107 Z2121 107) 121),Z3375⟩,⟨⟨Z615,(R Z5152 u84 84),Z615,Z615⟩,⟨(R u126 Z1546 126),Z6975,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2405,Z3641⟩,⟨⟨Z771,(R (R Z5375 u26 26) u90 90),Z771,Z771⟩,⟨Z1763,Z7309,Z1763,Z1763⟩,Z2655,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3903 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z780,(R (R Z5390 u26 26) u90 90),Z780,Z780⟩,⟨Z1788,Z7332,Z1788,Z1788⟩,(R (R Z2664 u116 116) u123 123)⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4307 u26 26) u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1032,Z6449,Z1032,Z1032⟩,⟨Z1957,(R Z7743 u28 28),Z1957,Z1957⟩,(R u57 Z2948 57)⟩,⟨⟨(R u7 Z337 7),(R Z4852 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1184,Z6817,Z1184,Z1184⟩,Z2136,Z3384⟩,⟨⟨Z629,(R Z5181 u84 84),Z629,Z629⟩,⟨(R Z1577 u63 63),(R Z6996 u28 28),(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u107 Z2428 107),Z3649⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4104,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z5494,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 Z1830 52),(R Z7446 u28 28),(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u56 (R u52 Z2683 52) 56)⟩,⟨⟨Z268,Z4624,Z268,Z268⟩,⟨Z1073,Z6724,Z1073,Z1073⟩,Z1977,(R (R Z3119 u116 116) u123 123)⟩,⟨⟨(R u71 Z369 71),(R (R Z4939 u26 26) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6866,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u107 Z2228 107),Z3446⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5313 u26 26) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1655 u95 95),Z7071,(R Z1655 u95 95),(R Z1655 u95 95)⟩,Z2482,Z3707⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4191 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z909,Z5693,Z909,Z909⟩,⟨Z1879,Z7504,Z1879,Z1879⟩,(R Z2767 u125 125)⟩,⟨⟨Z296,(R Z4738 u76 76),Z296,Z296⟩,⟨Z1113,Z6759,Z1113,Z1113⟩,(R u71 Z2018 71),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨Z436,(R Z5059 u84 84),Z436,Z436⟩,⟨(R (R Z1389 u95 95) u123 123),Z6896,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,Z2310,Z3503⟩,⟨⟨Z696,(R (R Z5333 u26 26) u90 90),Z696,Z696⟩,⟨Z1706,Z7146,Z1706,Z1706⟩,(R u121 Z2535 121),Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4274 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),Z6029,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1921,(R Z7591 u28 28),Z1921,Z1921⟩,Z2864⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R Z6796 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2078,Z3328⟩,⟨⟨(R Z518 u43 43),(R Z5092 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1490,Z6935,Z1490,Z1490⟩,(R u126 Z2380 126),Z3610⟩,⟨⟨(R u7 Z723 7),(R (R Z5357 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1752,Z7266,Z1752,Z1752⟩,(R Z2610 u116 116),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z794,(R (R Z5395 u26 26) u90 90),Z794,Z794⟩,⟨(R u107 Z1793 107),Z7337,(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u56 (R u52 Z2671 52) 56)⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4408,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1049,Z6515,Z1049,Z1049⟩,⟨Z1962,(R Z7754 u28 28),Z1962,Z1962⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z341 7),(R Z4899 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1193,Z6832,Z1193,Z1193⟩,(R u108 Z2166 108),Z3390⟩,⟨⟨Z641,(R (R Z5196 u26 26) u90 90),Z641,Z641⟩,⟨Z1614,(R Z7043 u28 28),Z1614,Z1614⟩,(R u127 Z2437 127),Z3665⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),Z5588,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1845,Z7467,Z1845,Z1845⟩,Z2735⟩,⟨⟨Z272,Z4656,Z272,Z272⟩,⟨Z1077,Z6733,Z1077,Z1077⟩,(R u7 Z1987 7),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u1 Z389 1),(R (R Z4946 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),Z6884,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u108 (R u107 Z2269 107) 108),Z3452⟩,⟨⟨Z682,(R (R Z5317 u26 26) u90 90),Z682,Z682⟩,⟨(R u1 Z1663 1),Z7076,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2488,Z3713⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4232,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z915 u90 90),Z5736,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1897,Z7515,Z1897,Z1897⟩,(R u126 Z2803 126)⟩,⟨⟨(R u7 Z304 7),(R (R Z4751 u76 76) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1118,Z6772,Z1118,Z1118⟩,(R u71 Z2023 71),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z462,(R (R (R Z5073 u26 26) u84 84) u90 90),Z462,Z462⟩,⟨(R (R Z1393 u95 95) u123 123),Z6909,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,(R Z2319 u46 46),Z3519⟩,⟨⟨Z702,(R (R Z5340 u26 26) u90 90),Z702,Z702⟩,⟨Z1726,(R Z7179 u95 95),Z1726,Z1726⟩,(R u121 Z2544 121),Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4284 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,Z6081,Z973,Z973⟩,⟨Z1925,Z7612,Z1925,Z1925⟩,(R u127 Z2869 127)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4788 u26 26) u76 76) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),Z6801,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2082 u120 120),Z3352⟩,⟨⟨(R Z540 u76 76),(R Z5130 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1498 u125 125),Z6940,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u126 Z2388 126),Z3616⟩,⟨⟨(R u71 Z740 71),(R (R Z5363 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1756,Z7295,Z1756,Z1756⟩,(R u52 Z2619 52),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4052 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z805 u76 76),(R (R Z5403 u26 26) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1814,(R Z7367 u95 95),Z1814,Z1814⟩,(R u52 Z2675 52)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4472,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1056,Z6713,Z1056,Z1056⟩,⟨Z1968,Z7822,Z1968,Z1968⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z361 71),(R Z4915 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1203,(R Z6841 u28 28),Z1203,Z1203⟩,Z2187,Z3424⟩,⟨⟨Z649,(R (R Z5201 u26 26) u90 90),Z649,Z649⟩,⟨Z1643,Z7056,Z1643,Z1643⟩,(R u127 (R u107 Z2444 107) 127),Z3671⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4139 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),Z5636,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1851,Z7490,Z1851,Z1851⟩,(R Z2744 u54 54)⟩,⟨⟨Z288,Z4680,Z288,Z288⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6738 u28 28),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u7 Z1995 7),(R u126 Z3203 126)⟩,⟨⟨(R u65 Z418 65),Z4972,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,Z6888,Z1341,Z1341⟩,(R u108 (R u107 Z2274 107) 108),Z3469⟩,⟨⟨Z686,(R (R Z5322 u26 26) u90 90),Z686,Z686⟩,⟨(R u65 Z1692 65),(R Z7085 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2495,Z3738⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4260 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z938,Z5823,Z938,Z938⟩,⟨Z1903,(R Z7568 u28 28),Z1903,Z1903⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z309 7),(R (R Z4756 u76 76) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1124,Z6782,Z1124,Z1124⟩,(R u56 Z2042 56),(R u126 Z3303 126)⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5077 u26 26) u84 84) u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6918,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,Z2336,Z3534⟩,⟨⟨(R u7 Z707 7),(R (R Z5345 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1737,Z7197,Z1737,Z1737⟩,(R u121 Z2551 121),Z3808⟩⟩,⟨⟨⟨Z141,(R (R Z4291 u26 26) u90 90),Z141,Z141⟩,⟨(R u52 Z980 52),Z6271,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7626,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u56 Z2888 56)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),Z6807,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2115 121),Z3359⟩,⟨⟨Z557,(R Z5146 u84 84),Z557,Z557⟩,⟨(R u126 Z1536 126),Z6960,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u126 Z2394 126),Z3632⟩,⟨⟨(R Z754 u95 95),(R (R Z5369 u26 26) u90 90),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1760,Z7301,Z1760,Z1760⟩,Z2632,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4060 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z809 u76 76),(R (R Z5413 u26 26) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1822,Z7403,Z1822,Z1822⟩,(R u56 (R u52 Z2679 52) 56)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4536,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1064,Z6718,Z1064,Z1064⟩,Z1973,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z365 71),Z4924,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6857,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u108 (R u107 Z2220 107) 108),Z3430⟩,⟨⟨Z653,Z5242,Z653,Z653⟩,⟨Z1650,Z7063,Z1650,Z1650⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3690⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4170 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z859,Z5682,Z859,Z859⟩,⟨(R u108 Z1859 108),Z7498,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2758⟩,⟨⟨Z292,(R (R Z4733 u76 76) u84 84),Z292,Z292⟩,⟨Z1105,Z6751,Z1105,Z1105⟩,(R u71 Z2010 71),(R u126 Z3208 126)⟩,⟨⟨(R u65 Z427 65),Z5010,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1369,(R Z6892 u95 95),Z1369,Z1369⟩,(R u108 Z2285 108),Z3475⟩,⟨⟨Z691,(R (R Z5328 u26 26) u90 90),Z691,Z691⟩,⟨(R u65 Z1700 65),Z7107,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2500,Z3753⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4267 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,Z5848,Z943,Z943⟩,⟨Z1911,Z7581,Z1911,Z1911⟩,(R u56 Z2828 56)⟩,⟨⟨(R u7 Z316 7),(R (R Z4764 u76 76) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1128,Z6788,Z1128,Z1128⟩,Z2052,Z3320⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z5082 u26 26) u84 84) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1447,Z6926,Z1447,Z1447⟩,(R Z2345 u125 125),Z3589⟩,⟨⟨(R u7 Z716 7),(R (R Z5352 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,Z7216,Z1743,Z1743⟩,Z2596,Z3829⟩⟩,⟨⟨⟨Z163,(R (R Z4299 u26 26) u90 90),Z163,Z163⟩,⟨(R u52 Z989 52),Z6331,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7672,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u71 Z333 71),(R Z4821 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),Z6811,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 (R u107 Z2123 107) 121),Z3376⟩,⟨⟨Z620,(R Z5155 u84 84),Z620,Z620⟩,⟨(R Z1547 u90 90),Z6976,(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R Z2423 u43 43),Z3642⟩,⟨⟨Z774,(R (R Z5376 u26 26) u90 90),Z774,Z774⟩,⟨Z1764,Z7314,Z1764,Z1764⟩,Z2658,Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28941 ok28941)
