import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s24737 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15704342568) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 1144050653250650164) (lf 1466531) (lf 1466531)) (node (lf 15101321423) (lf 138001997414448) (lf 15101321423) (lf 15101321423)) (lf 3391835)) (node (node (lf 9887797105876965343236) (lf 139651667968076) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 106115490054304) (lf 1026930672914874440) (lf 106115490054304) (lf 106115490054304)) (node (lf 61030076604459) (lf 7010510420318724866056) (lf 61030076604459) (lf 61030076604459)) (lf 11543085063)) (node (node (lf 2214846491) (lf 1053952271081603112) (lf 2214846491) (lf 2214846491)) (node (lf 1646729) (lf 1144037459110920282) (lf 1646729) (lf 1646729)) (node (lf 1007723) (lf 7453232287984164061210) (lf 1007723) (lf 1007723)) (lf 1053944574500093959)) (node (node (lf 1333091880732508196) (lf 1026915279752085548) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 51132995624981) (lf 1130525562193559572) (lf 51132995624981) (lf 51132995624981)) (node (lf 3227941) (lf 12348932184) (lf 3227941) (lf 3227941)) (lf 900814488306286616))) (node (node (node (lf 1597579) (lf 12482723892) (lf 1597579) (lf 1597579)) (node (lf 104465954128038) (lf 8412634134196832010298) (lf 104465954128038) (lf 104465954128038)) (node (lf 1859683) (lf 1130514569895690302) (lf 1859683) (lf 1859683)) (lf 3457381)) (node (node (lf 647215) (lf 128657893703776) (lf 647215) (lf 647215)) (node (lf 46734143692867) (lf 9371999941716876279880) (lf 46734143692867) (lf 46734143692867)) (node (lf 13429720636300764741676) (lf 891787498916200456) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 737287)) (node (node (lf 123708011454609) (lf 1053967664244621352) (lf 123708011454609) (lf 123708011454609)) (node (lf 1053955576127045770) (lf 9371981942711529554020) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 69826975227967) (lf 855771896036704288) (lf 69826975227967) (lf 69826975227967)) (lf 112159514902604)) (node (node (lf 8633859947400709554314) (lf 102260621656116) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728711) (lf 1130496975696117792) (lf 1728711) (lf 1728711)) (lf 3178801) (lf 128649974415384))) (node (node (node (lf 11074117765) (lf 12482986042) (lf 11074117765) (lf 11074117765)) (node (lf 12953559227) (lf 9150639005135377612858) (lf 12953559227) (lf 12953559227)) (node (lf 13134604257418382426180) (lf 1103503967784779846) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3309935)) (node (node (lf 9731940489) (lf 918828887084204072) (lf 9731940489) (lf 9731940489)) (node (lf 117111478853765) (lf 8634085144969901506636) (lf 117111478853765) (lf 117111478853765)) (node (lf 811059) (lf 6272586616372495335436) (lf 811059) (lf 811059)) (lf 17046683659)) (node (node (lf 12013887651) (lf 7379535393577343860780) (lf 12013887651) (lf 12013887651)) (node (lf 5302214727) (lf 1130496974085505032) (lf 5302214727) (lf 5302214727)) (node (lf 3514795) (lf 828755801064947750) (lf 3514795) (lf 3514795)) (lf 1053965465221333003)) (node (node (lf 103365704237220) (lf 1035937872303685684) (lf 103365704237220) (lf 103365704237220)) (node (lf 52233044189211) (lf 1130507971080994852) (lf 52233044189211) (lf 52233044189211)) (lf 3277119) (lf 954875276826345496))) (node (node (node (lf 79791760605864921497911300) (lf 112163608428616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819325103) (lf 7822338331533634011208) (lf 12819325103) (lf 12819325103)) (node (lf 127008761233574) (lf 828743704423596040) (lf 127008761233574) (lf 127008761233574)) (lf 3391869)) (node (node (lf 14228299908) (lf 900822184887795752) (lf 14228299908) (lf 14228299908)) (node (lf 12027736546106338197510) (lf 8412724220483030745172) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 958549) (lf 720657310145576980) (lf 958549) (lf 958549)) (lf 1026915279751708683)) (node (node (lf 125355399856260) (lf 9371846803936382615596) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679561) (lf 1130493675819008012) (lf 1679561) (lf 1679561)) (node (lf 3293455) (lf 101166478983210) (lf 3293455) (lf 3293455)) (lf 737304)) (node (node (lf 11745452199) (lf 1117009263874179124) (lf 11745452199) (lf 11745452199)) (node (lf 6510321741) (lf 1130525563401519142) (lf 6510321741) (lf 6510321741)) (lf 3260743) (lf 1053965465221333016)))) (node (node (node (node (lf 548869) (lf 102266124582956) (lf 548869) (lf 548869)) (node (lf 1387172460461703188) (lf 8633941019886220738618) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 139653010940110) (lf 134705073340464) (lf 139653010940110) (lf 139653010940110)) (lf 3539291)) (node (node (lf 918813498284261508) (lf 126458065109076) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 5033746499) (lf 8412724213885960978504) (lf 5033746499) (lf 5033746499)) (node (lf 109412288176132714901618730) (lf 828755799051681800) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 12482723847)) (node (node (lf 6375596059) (lf 1117004865827602472) (lf 6375596059) (lf 6375596059)) (node (lf 58829979639883) (lf 1053968763756265562) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056427) (lf 891797394520850458) (lf 2056427) (lf 2056427)) (lf 1144016569262653498)) (node (node (lf 58827831877675) (lf 8412724198492798189612) (lf 58827831877675) (lf 58827831877675)) (node (lf 102762974726248130400632852) (lf 1130494776270176282) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3309863) (lf 999906876798517316) (lf 3309863) (lf 3309863)) (lf 1008900880973791256))) (node (node (node (lf 1409359877) (lf 14227767348) (lf 1409359877) (lf 1409359877)) (node (lf 34638576115755) (lf 8265096210403906191418) (lf 34638576115755) (lf 34638576115755)) (node (lf 15504023779) (lf 138001460871230) (lf 15504023779) (lf 15504023779)) (lf 3457383)) (node (node (lf 1695889) (lf 128658162139236) (lf 1695889) (lf 1695889)) (node (lf 55531042054213) (lf 8412670172889455689804) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826438291503) (lf 5682263784414951669772) (lf 69826438291503) (lf 69826438291503)) (lf 15033171979)) (node (node (lf 123158188531856) (lf 1144050653250650152) (lf 123158188531856) (lf 123158188531856)) (node (lf 12249124504285601153092) (lf 138000118751274) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 14093884496544902398014) (lf 7305658340891777351716) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 1117004867103031372)) (node (node (lf 1417261) (lf 918839882200645684) (lf 1417261) (lf 1417261)) (node (lf 66526963769429) (lf 1130507970812559392) (lf 66526963769429) (lf 66526963769429)) (lf 3375413) (lf 954865381221548056))) (node (node (node (lf 13221798021) (lf 136351925076026) (lf 13221798021) (lf 13221798021)) (node (lf 1564735) (lf 7822320312737077985344) (lf 1564735) (lf 1564735)) (node (lf 13134604257418382180388) (lf 1130525565817438282) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3424627)) (node (node (lf 1187977) (lf 1026915279751708712) (lf 1187977) (lf 1187977)) (node (lf 8412670172896167502018) (lf 8634103159368411021388) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2007267) (lf 738667310608580620) (lf 2007267) (lf 2007267)) (lf 6040125451)) (node (node (lf 29140078370853) (lf 9150422824656682041388) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449731143) (lf 138001058430984) (lf 7449731143) (lf 7449731143)) (node (lf 3227913) (lf 855785095410728998) (lf 3227913) (lf 3227913)) (lf 1117019160754192486)) (node (node (lf 103365704188044) (lf 112156226453556) (lf 103365704188044) (lf 103365704188044)) (node (lf 52232909840411) (lf 1130525563267301412) (lf 52232909840411) (lf 52232909840411)) (lf 3440961) (lf 1008922871206674456))) (node (node (node (lf 13422895236) (lf 125357748158536) (lf 13422895236) (lf 13422895236)) (node (lf 1144019871287689390) (lf 8486421118188385828936) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1892553) (lf 6051252706886319079432) (lf 1892553) (lf 1892553)) (lf 3506557)) (node (node (lf 48929945329673) (lf 1035930175722176552) (lf 48929945329673) (lf 48929945329673)) (node (lf 1646665) (lf 8634103163766457532500) (lf 1646665) (lf 1646665)) (node (lf 2007253) (lf 828753600833699860) (lf 2007253) (lf 2007253)) (lf 1116987274916986924)) (node (node (lf 56627600613411) (lf 8412634126500250615852) (lf 56627600613411) (lf 56627600613411)) (node (lf 15101141137) (lf 134702523580428) (lf 15101141137) (lf 15101141137)) (node (lf 3277077) (lf 12348932144) (lf 3277077) (lf 3277077)) (lf 15704342552)) (node (node (lf 35737416622121) (lf 126450683035700) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832804045) (lf 1130507971483648042) (lf 14832804045) (lf 14832804045)) (lf 3195211) (lf 1117021358502264856)))) (node (node (node (node (lf 286739) (lf 116559775957036) (lf 286739) (lf 286739)) (node (lf 1515699) (lf 900822186095870010) (lf 1515699) (lf 1515699)) (node (lf 53332690018337) (lf 134703463465030) (lf 53332690018337) (lf 53332690018337)) (lf 3375457)) (node (node (lf 139275) (lf 15033172058) (lf 139275) (lf 139275)) (node (lf 15235326147) (lf 9371954905720602493000) (lf 15235326147) (lf 15235326147)) (node (lf 137454725709994) (lf 882806691161735176) (lf 137454725709994) (lf 137454725709994)) (lf 12885426187)) (node (node (lf 53330676293663) (lf 1144030862041055272) (lf 53330676293663) (lf 53330676293663)) (node (lf 99740291233317385855918090) (lf 1144050653250650202) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1711434936395595868) (lf 738678305724858400) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 1144019866924613639)) (node (node (lf 102816082665643) (lf 8634103141776224976940) (lf 102816082665643) (lf 102816082665643)) (node (lf 117112149942421) (lf 138001058578458) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195179) (lf 999907975236354118) (lf 3195179) (lf 3195179)) (lf 102258474123288))) (node (node (node (lf 2483134469) (lf 15435874356) (lf 2483134469) (lf 2483134469)) (node (lf 11585104751532957909018) (lf 1026922976333479994) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15772475619) (lf 134703328460868) (lf 15772475619) (lf 15772475619)) (lf 3457387)) (node (node (lf 113261375783050) (lf 136354877866086) (lf 113261375783050) (lf 113261375783050)) (node (lf 97926090784102505085681668) (lf 9371900864724097204300) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1007735) (lf 666609713886167052) (lf 1007735) (lf 1007735)) (lf 15435874315)) (node (node (lf 6644080675) (lf 954857684640104492) (lf 6644080675) (lf 6644080675)) (node (lf 112713566560397) (lf 1103463281693196296) (lf 112713566560397) (lf 112713566560397)) (node (lf 140204511576254) (lf 882795691481890852) (lf 140204511576254) (lf 140204511576254)) (lf 1144030862041055243)) (node (node (lf 26941055082509) (lf 1035933474257109044) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426865689) (lf 137999447605280) (lf 66526426865689) (lf 66526426865689)) (lf 3506485) (lf 918844280247222296))) (node (node (node (lf 581639) (lf 116561118134336) (lf 581639) (lf 581639)) (node (lf 69823216705567) (lf 954868680159297600) (lf 69823216705567) (lf 69823216705567)) (node (lf 1099004218327990436) (lf 16442572888) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424633)) (node (node (lf 1220629) (lf 102258474123304) (lf 1220629) (lf 1220629)) (node (lf 8412670172896167501956) (lf 9150639015030982262860) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2056403) (lf 101164465717260) (lf 2056403) (lf 2056403)) (lf 837764092583575559)) (node (node (lf 55528894275589) (lf 8633941012189639344172) (lf 55528894275589) (lf 55528894275589)) (node (lf 1827023) (lf 1130514566271811592) (lf 1827023) (lf 1827023)) (node (lf 3178765) (lf 101166210547750) (lf 3178765) (lf 3178765)) (lf 327704)) (node (node (lf 4228259887) (lf 1053954470104891444) (lf 4228259887) (lf 4228259887)) (node (lf 104576584825608357357895706) (lf 137999849750566) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3178821) (lf 1117009263874179096))) (node (node (node (lf 221195) (lf 139651399532616) (lf 221195) (lf 221195)) (node (lf 175926223028256) (lf 954873078205808712) (lf 175926223028256) (lf 175926223028256)) (node (lf 2040009) (lf 720650713075810312) (lf 2040009) (lf 2040009)) (lf 3408255)) (node (node (lf 10330573015638421438472) (lf 105559156588584) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 48933166948361) (lf 9371981933915436531796) (lf 48933166948361) (lf 48933166948361)) (node (lf 2039929) (lf 81369766428692) (lf 2039929) (lf 2039929)) (lf 136348770959412)) (node (node (lf 10847144907794660253702) (lf 954857685043019820) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1728595) (lf 1103503963892465676) (lf 1728595) (lf 1728595)) (node (lf 3195163) (lf 909835981346619440) (lf 3195163) (lf 3195163)) (lf 3489988632)) (node (node (lf 11215841098488869093392) (lf 1035951066443415604) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 69825498701915) (lf 138000118513706) (lf 69825498701915) (lf 69825498701915)) (lf 3375445) (lf 12482723880)))) (node (node (node (node (lf 1138821) (lf 126455380754476) (lf 1138821) (lf 1138821)) (node (lf 12819259559) (lf 9150485882748046737466) (lf 12819259559) (lf 12819259559)) (node (lf 15101321437) (lf 16443179118) (lf 15101321437) (lf 15101321437)) (lf 3514795)) (node (node (lf 385035) (lf 16643981402) (lf 385035) (lf 385035)) (node (lf 14161633475) (lf 8634112164368642523208) (lf 14161633475) (lf 14161633475)) (node (lf 7315742765) (lf 7305766411889671651336) (lf 7315742765) (lf 7315742765)) (lf 13690830859)) (node (node (lf 10625612834976808763408) (lf 136347495645224) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 927853687049044106) (lf 9150621011627589025888) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007229) (lf 882806692772347936) (lf 2007229) (lf 2007229)) (lf 1008916274136809483)) (node (node (lf 129205167038635) (lf 9150638997438796218412) (lf 129205167038635) (lf 129205167038635)) (node (lf 1098995421161226388) (lf 1130514567479771162) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3391789) (lf 6040223768))) (node (node (node (lf 10000343173) (lf 105565599039546) (lf 10000343173) (lf 10000343173)) (node (lf 9224227824150620029098) (lf 1144016568389943354) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15772442787) (lf 138001863524420) (lf 15772442787) (lf 15772442787)) (lf 3342701)) (node (node (lf 3288473613) (lf 139654620758136) (lf 3288473613) (lf 3288473613)) (node (lf 117111747289283) (lf 1053954470105006156) (lf 117111747289283) (lf 117111747289283)) (node (lf 1007715) (lf 7453151215494289850380) (lf 1007715) (lf 1007715)) (lf 15704612970)) (node (node (lf 11476967587) (lf 1053936877918650412) (lf 11476967587) (lf 11476967587)) (node (lf 14832738445) (lf 1103472077786349576) (lf 14832738445) (lf 14832738445)) (node (lf 3293443) (lf 855774095059959844) (lf 3293443) (lf 3293443)) (lf 128652189450330)) (node (node (lf 11068532859376786243596) (lf 954873077803057204) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 66526426767385) (lf 134701180649508) (lf 66526426767385) (lf 66526426767385)) (lf 3440955) (lf 1026930672914726936))) (node (node (node (lf 40134926016521) (lf 126456722931776) (lf 40134926016521) (lf 40134926016521)) (node (lf 106115691405487) (lf 1035933474257322048) (lf 106115691405487) (lf 106115691405487)) (node (lf 13208400242012121219110) (lf 6051162634893771505672) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539321)) (node (node (lf 10182981044251920580612) (lf 6040223784) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12027628456416746422278) (lf 1026937269984641108) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1728691) (lf 693635712381304852) (lf 1728691) (lf 1728691)) (lf 918828891312324652)) (node (node (lf 125905692565637) (lf 8265042159511796252716) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695949) (lf 137997836992520) (lf 1695949) (lf 1695949)) (node (lf 3162383) (lf 7305793449980110340134) (lf 3162383) (lf 3162383)) (lf 12885426200)) (node (node (lf 7449468971) (lf 1008922871206674484) (lf 7449468971) (lf 7449468971)) (node (lf 6510321755) (lf 1130511269750145062) (lf 6510321755) (lf 6510321755)) (lf 3342661) (lf 136347495645208))) (node (node (node (lf 1269899) (lf 125358016593996) (lf 1269899) (lf 1269899)) (node (lf 106115557171361) (lf 8634031099575349706824) (lf 106115557171361) (lf 106115557171361)) (node (lf 61030211084363) (lf 828752500516749320) (lf 61030211084363) (lf 61030211084363)) (lf 1138712)) (node (node (lf 10404368998033136959498) (lf 954873077803057192) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1646791) (lf 1026943867054456922) (lf 1646791) (lf 1646791)) (node (lf 206716307144792) (lf 882786896731209748) (lf 206716307144792) (lf 206716307144792)) (lf 954865381221548043)) (node (node (lf 26940786663461) (lf 8634031084182186917932) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728707) (lf 1103472078591655956) (lf 1728707) (lf 1728707)) (node (lf 3178785) (lf 107764488454212) (lf 3178785) (lf 3178785)) (lf 123151745089560)) (node (node (lf 3959857203) (lf 1144039658134208564) (lf 3959857203) (lf 3959857203)) (node (lf 12913153249393756454942) (lf 138001460478000) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3490133) (lf 14227767336))))) (node (node (node (node (node (lf 90117) (lf 16643981352) (lf 90117) (lf 90117)) (node (lf 12550824099) (lf 864793389076840506) (lf 12550824099) (lf 12550824099)) (node (lf 17114603743) (lf 138002265882672) (lf 17114603743) (lf 17114603743)) (lf 3440987)) (node (node (lf 81000834017446539126980612) (lf 14227816532) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1597507) (lf 1053952271081750600) (lf 1597507) (lf 1597507)) (node (lf 109412288176133265261609034) (lf 7305658325498614562824) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 11543085067)) (node (node (lf 4228128799) (lf 954875276826345512) (lf 4228128799) (lf 4228128799)) (node (lf 1663051) (lf 1053967664244621402) (lf 1663051) (lf 1663051)) (node (lf 1007707) (lf 7453250302382673575962) (lf 1007707) (lf 1007707)) (lf 1053944574500093963)) (node (node (lf 1333088032240467976) (lf 1035922479141044268) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 51133264076821) (lf 137998642298900) (lf 51133264076821) (lf 51133264076821)) (node (lf 3162407) (lf 891817185730150462) (lf 3162407) (lf 3162407)) (lf 918828887084204056))) (node (node (node (lf 1597603) (lf 12885426228) (lf 1597603) (lf 1597603)) (node (lf 16711688377) (lf 8633995063081749282874) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 134702925807678) (lf 6913040483) (lf 6913040483)) (lf 3506533)) (node (node (lf 81605370723245044590002182) (lf 136354475212896) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 55531042021443) (lf 9372062992111659581512) (lf 55531042021443) (lf 55531042021443)) (node (lf 69826438324327) (lf 891787500392595464) (lf 69826438324327) (lf 69826438324327)) (lf 737291)) (node (node (lf 12886220944) (lf 1117018059967332392) (lf 12886220944) (lf 12886220944)) (node (lf 1679437) (lf 9150639028225121796196) (lf 1679437) (lf 1679437)) (node (lf 69826438225983) (lf 7453376406470775062560) (lf 69826438225983) (lf 69826438225983)) (lf 1008918476045942860)) (node (node (lf 8633913991695816810634) (lf 1035930175722176564) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1827015) (lf 137999447097376) (lf 1827015) (lf 1827015)) (lf 3211569) (lf 136347495333912))) (node (node (node (lf 13221601413) (lf 123157785346106) (lf 13221601413) (lf 13221601413)) (node (lf 12685107373) (lf 9371999934020294885434) (lf 12685107373) (lf 12685107373)) (node (lf 13134604257418382426148) (lf 1130525565549002822) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3482023)) (node (node (lf 10805715085) (lf 954857684640038952) (lf 10805715085) (lf 10805715085)) (node (lf 125908377247941) (lf 9150593979034708475980) (lf 125908377247941) (lf 125908377247941)) (node (lf 679987) (lf 7453178237092054122508) (lf 679987) (lf 679987)) (lf 17046790270)) (node (node (lf 15235113123) (lf 7527109346167288709164) (lf 15235113123) (lf 15235113123)) (node (lf 6375989323) (lf 134699301601288) (lf 6375989323) (lf 6375989323)) (node (lf 3383707) (lf 101166210220070) (lf 3383707) (lf 3383707)) (lf 1117015862219309152)) (node (node (lf 95119165653132) (lf 1117002666804314164) (lf 95119165653132) (lf 95119165653132)) (node (lf 51133398212635) (lf 1130514568150859812) (lf 51133398212635) (lf 51133398212635)) (lf 3350935) (lf 1008918473160097816))) (node (node (node (lf 9664798852) (lf 116561655005256) (lf 9664798852) (lf 9664798852)) (node (lf 17114325179) (lf 918844281186779208) (lf 17114325179) (lf 17114325179)) (node (lf 1892581) (lf 7010429355525432049672) (lf 1892581) (lf 1892581)) (lf 3416479)) (node (node (lf 14228299908) (lf 918836583665713192) (lf 14228299908) (lf 14228299908)) (node (lf 15503794375) (lf 8486511196778003169364) (lf 15503794375) (lf 15503794375)) (node (lf 958517) (lf 738671705970737172) (lf 958517) (lf 958517)) (lf 1026915282369413164)) (node (node (lf 1026915284114751620) (lf 7822338316140471222316) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1843405) (lf 1130494775330652172) (lf 1843405) (lf 1843405)) (node (lf 3326223) (lf 855777393594843178) (lf 3326223) (lf 3326223)) (lf 15033171992)) (node (node (lf 12819226795) (lf 1144030862041055284) (lf 12819226795) (lf 12819226795)) (node (lf 6241820749) (lf 137999850258470) (lf 6241820749) (lf 6241820749)) (lf 3293511) (lf 1117015860944044056)))) (node (node (node (node (lf 155655) (lf 105564659515436) (lf 155655) (lf 155655)) (node (lf 11363716796102272647188) (lf 9371810782835944980538) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1843297) (lf 138003608223792) (lf 1843297) (lf 1843297)) (lf 3277151)) (node (node (lf 7527046280383705464964) (lf 128657088397396) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 13356277955) (lf 8486511190180933402696) (lf 13356277955) (lf 13356277955)) (node (lf 129207851638955) (lf 101164196954120) (lf 129207851638955) (lf 129207851638955)) (lf 12482723851)) (node (node (lf 6375858207) (lf 1026937269984591912) (lf 6375858207) (lf 6375858207)) (node (lf 58829979607107) (lf 1117019159478976602) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056379) (lf 6125057710773940551712) (lf 2056379) (lf 2056379)) (lf 954868683447631936)) (node (node (lf 90067113590792198824411146) (lf 8634085127377715462188) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 102762974708232082422267924) (lf 1103475377529241626) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3408169) (lf 909835982286176326) (lf 3408169) (lf 3408169)) (lf 1026915279751708696))) (node (node (node (lf 2483101701) (lf 737332) (lf 2483101701) (lf 2483101701)) (node (lf 34638576115739) (lf 8486457139288823463994) (lf 34638576115739) (lf 34638576115739)) (node (lf 15772459235) (lf 1103490773510832196) (lf 15772459235) (lf 15772459235)) (lf 3359083)) (node (node (lf 1433739) (lf 136354743648356) (lf 1433739) (lf 1433739)) (node (lf 46734143692805) (lf 8486457149184428113996) (lf 46734143692805) (lf 46734143692805)) (node (lf 13503584176538181550126) (lf 5903624713299868942348) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 15033524320)) (node (node (lf 1335331) (lf 864785690750517292) (lf 1335331) (lf 1335331)) (node (lf 13758980293) (lf 138003608412254) (lf 13758980293) (lf 13758980293)) (node (lf 14093884496544365527102) (lf 747687704002871332) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 1026937269984591883)) (node (node (lf 26941055131685) (lf 954868679756480564) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332287332377) (lf 1130512368859136032) (lf 53332287332377) (lf 53332287332377)) (lf 3391797) (lf 1035930175722176536))) (node (node (node (lf 7231862348606289805445) (lf 139650460008506) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 69823350956091) (lf 8412616123096857378880) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789605) (lf 138002266177610) (lf 15369789605) (lf 15369789605)) (lf 3252619)) (node (node (lf 1319057) (lf 1035922479140667432) (lf 1319057) (lf 1319057)) (node (lf 7822338331541218279556) (lf 9150611993433217990732) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2007251) (lf 828753600296828940) (lf 2007251) (lf 2007251)) (lf 126450682626059)) (node (node (lf 55528357437477) (lf 9371783753541599313964) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449862223) (lf 1130507969201946632) (lf 7449862223) (lf 7449862223)) (node (lf 3260681) (lf 882806693175001126) (lf 3260681) (lf 3260681)) (lf 1117021359777448042)) (node (node (lf 1433647) (lf 1008918473160097844) (lf 1433647) (lf 1433647)) (node (lf 50033349713947) (lf 137999716040740) (lf 50033349713947) (lf 50033349713947)) (lf 3506497) (lf 1026937269984591896))) (node (node (node (lf 13422952585) (lf 126457259802696) (lf 13422952585) (lf 13422952585)) (node (lf 1581121) (lf 8633995070778330677320) (lf 1581121) (lf 1581121)) (node (lf 16711999689) (lf 6125039683181291503624) (lf 16711999689) (lf 16711999689)) (lf 3539325)) (node (node (lf 48930482233353) (lf 1053944574500093992) (lf 48930482233353) (lf 48930482233353)) (node (lf 48933166964805) (lf 9150611997831264501844) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523817079) (lf 7305658332095684329492) (lf 8523817079) (lf 8523817079)) (lf 1144008871808172043)) (node (node (lf 56628003282983) (lf 8633995055385167888428) (lf 56628003282983) (lf 56628003282983)) (node (lf 1646737) (lf 1130507969470382092) (lf 1646737) (lf 1646737)) (node (lf 3490073) (lf 104459510726704) (lf 3490073) (lf 3490073)) (lf 16643981336)) (node (node (lf 35737416605737) (lf 136347495645236) (lf 35737416605737) (lf 35737416605737)) (node (lf 123160135106764) (lf 1130511270018580522) (lf 123160135106764) (lf 123160135106764)) (lf 3293515) (lf 1144050653250650136)))) (node (node (node (node (lf 548883) (lf 11543461932) (lf 548883) (lf 548883)) (node (lf 12819308711) (lf 8265042167208377647162) (lf 12819308711) (lf 12819308711)) (node (lf 1585320401457348696) (lf 138001998348358) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408225)) (node (node (lf 253969) (lf 15301640282) (lf 253969) (lf 253969)) (node (lf 13624729795) (lf 8486529204579442917448) (lf 13624729795) (lf 13624729795)) (node (lf 1126029114627145898) (lf 891813890416492552) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 12886040640)) (node (node (lf 35736342700049) (lf 123151745499176) (lf 35736342700049) (lf 35736342700049)) (node (lf 99740291233317385788735498) (lf 8486529217773582450784) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056413) (lf 747685502295261216) (lf 2056413) (lf 2056413)) (lf 918844284475113544)) (node (node (lf 129204361732267) (lf 9150611975841031946284) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510330671253) (lf 1130507970409906202) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260715) (lf 108859033845830) (lf 3260715) (lf 3260715)) (lf 109955995041816))) (node (node (node (lf 4630618117) (lf 15704342580) (lf 4630618117) (lf 4630618117)) (node (lf 11585104751532957843482) (lf 1035930175722438714) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15504007363) (lf 138001863344196) (lf 15504007363) (lf 15504007363)) (lf 3506539)) (node (node (lf 1187857) (lf 139653412798566) (lf 1187857) (lf 1187857)) (node (lf 97926681079912863791333380) (lf 1008918473160212556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 974947) (lf 828743704692031500) (lf 974947) (lf 974947)) (lf 15436177510)) (node (node (lf 2886000675) (lf 94564040212524) (lf 2886000675) (lf 2886000675)) (node (lf 121509793849485) (lf 1130484879457419272) (lf 121509793849485) (lf 121509793849485)) (node (lf 3187075) (lf 891802890870849572) (lf 3187075) (lf 3187075)) (lf 123154631229530)) (node (node (lf 11068262641749675245580) (lf 1053947873035026484) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 66526963769417) (lf 1103473179177041956) (lf 66526963769417) (lf 66526963769417)) (lf 3522869) (lf 954873077803057176))) (node (node (node (lf 1122313) (lf 12885639232) (lf 1122313) (lf 1122313)) (node (lf 11732417495893935505438) (lf 8265096213702441074752) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1892455) (lf 16845226072) (lf 1892455) (lf 1892455)) (lf 3449251)) (node (node (lf 46732801122323) (lf 105557411659816) (lf 46732801122323) (lf 46732801122323)) (node (lf 1630279) (lf 9371999943915899535436) (lf 1630279) (lf 1630279)) (node (lf 2056371) (lf 101164465897484) (lf 2056371) (lf 2056371)) (lf 837764092583575563)) (node (node (lf 88255274378863047984037892) (lf 9371810775139363586092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893198023) (lf 134699301928968) (lf 13893198023) (lf 13893198023)) (node (lf 3195149) (lf 999900283486847014) (lf 3195149) (lf 3195149)) (lf 11543085080)) (node (node (lf 7449485359) (lf 1117004865827602484) (lf 7449485359) (lf 7449485359)) (node (lf 104576584816600607743361050) (lf 134702523793446) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3195205) (lf 1144030862041055256))) (node (node (node (lf 352267) (lf 116561923440716) (lf 352267) (lf 352267)) (node (lf 175926222913568) (lf 8265096218100487585864) (lf 175926222913568) (lf 175926222913568)) (node (lf 136354878750920) (lf 6125057697579801018376) (lf 136354878750920) (lf 136354878750920)) (lf 3441023)) (node (node (lf 1269787) (lf 1026926274868150312) (lf 1269787) (lf 1269787)) (node (lf 1477229061188648968) (lf 9150639019429028773972) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1693419988264583256) (lf 882806691967041556) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 139646432870411)) (node (node (lf 10847144907794593103878) (lf 8265096202707324796972) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6107603027) (lf 1130525561656688652) (lf 6107603027) (lf 6107603027)) (node (lf 3244315) (lf 108857557303344) (lf 3244315) (lf 3244315)) (lf 109955994943512)) (node (node (lf 11215908654132681342992) (lf 1117015860944044084) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 69825498701903) (lf 1130525563669954602) (lf 69825498701903) (lf 69825498701903)) (lf 3391829) (lf 12885426216)))) (node (node (node (node (lf 1335429) (lf 128654404042796) (lf 1335429) (lf 1335429)) (node (lf 1564851) (lf 9371846811632964010042) (lf 1564851) (lf 1564851)) (node (lf 15101321377) (lf 16845832302) (lf 15101321377) (lf 15101321377)) (lf 3375461)) (node (node (lf 647179) (lf 17046683738) (lf 647179) (lf 647179)) (node (lf 15235375299) (lf 9150620998433449492552) (lf 15235375299) (lf 15235375299)) (node (lf 7315693645) (lf 855758701897170952) (lf 7315693645) (lf 7315693645)) (lf 13691347020)) (node (node (lf 10625756950164884619280) (lf 139646433181736) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8634004080183119200394) (lf 9371981940512506298464) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1810621) (lf 891813892027105312) (lf 1810621) (lf 1810621)) (lf 1008916277022687304)) (node (node (lf 129205167055019) (lf 900822184887795764) (lf 129205167055019) (lf 129205167055019)) (node (lf 9003002017000365523092) (lf 1130525562596212762) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3440941) (lf 123151745187864))) (node (node (node (lf 11074084997) (lf 109963645616186) (lf 11074084997) (lf 11074084997)) (node (lf 9224227824150620029082) (lf 8634103149472806371386) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8634112179769926238370) (lf 1130514570432561222) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211631)) (node (node (lf 2214731785) (lf 94561490010152) (lf 2214731785) (lf 2214731785)) (node (lf 125908377182403) (lf 1117004865827717196) (lf 125908377182403) (lf 125908377182403)) (node (lf 1007699) (lf 666609716570521612) (lf 1007699) (lf 1007699)) (lf 16643981323)) (node (node (lf 12013838499) (lf 1116987273641361452) (lf 12013838499) (lf 12013838499)) (node (lf 121509793800333) (lf 1130493675550572552) (lf 121509793800333) (lf 121509793800333)) (node (lf 3318163) (lf 7305793448880598712356) (lf 3318163) (lf 3318163)) (lf 139646433181703)) (node (node (lf 103915460059301) (lf 109957203165236) (lf 103915460059301) (lf 103915460059301)) (node (lf 12691792317210304249880) (lf 137999715532836) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3506491) (lf 1053952271081603096))) (node (node (node (lf 40134926082057) (lf 128655746220096) (lf 40134926082057) (lf 40134926082057)) (node (lf 140200686117051) (lf 1144019866924826688) (lf 140200686117051) (lf 140200686117051)) (node (lf 13208400242012120989734) (lf 6272523563778688778248) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3187075)) (node (node (lf 1220740) (lf 123151745187880) (lf 1220740) (lf 1220740)) (node (lf 98531217785703672605851654) (lf 1035944469373599828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1126034062429536434) (lf 6051252713483388846100) (lf 1126034062429536434) (lf 1126034062429536434)) (lf 954857688331354156)) (node (node (lf 94569074278532) (lf 8412616112101741101100) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695945) (lf 1103463281961631756) (lf 1695945) (lf 1695945)) (node (lf 3211535) (lf 891803991590617126) (lf 3211535) (lf 3211535)) (lf 13422362648)) (node (node (lf 4228243495) (lf 1026937269984591924) (lf 4228243495) (lf 4228243495)) (node (lf 6241869909) (lf 1130512369261789222) (lf 6241869909) (lf 6241869909)) (lf 3162439) (lf 139646433181720))) (node (node (node (lf 1400971) (lf 126457528238156) (lf 1400971) (lf 1400971)) (node (lf 106115624304824) (lf 9150539933640156676168) (lf 106115624304824) (lf 106115624304824)) (node (lf 61030211084331) (lf 7305649318299359805448) (lf 61030211084331) (lf 61030211084331)) (lf 94560952975371)) (node (node (lf 85232590957989897410068490) (lf 109957203165224) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13490512009) (lf 1035951066443415642) (lf 13490512009) (lf 13490512009)) (node (lf 16712106168) (lf 891794095985967124) (lf 16712106168) (lf 16712106168)) (lf 102260621656075)) (node (node (lf 22542605918217) (lf 9150539918246993887276) (lf 22542605918217) (lf 22542605918217)) (node (lf 1744981) (lf 1130493676355878932) (lf 1744981) (lf 1744981)) (node (lf 3211553) (lf 108863999901766) (lf 3211553) (lf 3211553)) (lf 125351036780568)) (node (node (lf 3557187619) (lf 1117019159478976564) (lf 3557187619) (lf 3557187619)) (node (lf 105785658228184424664121374) (lf 134703328297008) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3539285) (lf 737320))))) (node (node (node (node (node (lf 155653) (lf 17046683688) (lf 155653) (lf 155653)) (node (lf 29140480991253) (lf 8265006138411358617658) (lf 29140480991253) (lf 29140480991253)) (node (lf 140202833862863) (lf 16442392624) (lf 140202833862863) (lf 140202833862863)) (lf 3473755)) (node (node (lf 95117487743109) (lf 123159530176596) (lf 95117487743109) (lf 95117487743109)) (node (lf 4765294659) (lf 1117002666804461640) (lf 4765294659) (lf 4765294659)) (node (lf 109412288176133265261609002) (lf 747672310840082440) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 425995)) (node (node (lf 6375612447) (lf 1026932871938015272) (lf 6375612447) (lf 6375612447)) (node (lf 50033081294923) (lf 1117018059967332442) (lf 50033081294923) (lf 50033081294923)) (node (lf 1007675) (lf 909811792090628122) (lf 1007675) (lf 1007675)) (lf 1116994971498381370)) (node (node (lf 1333091880732491784) (lf 1053936877918961708) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 48933972254741) (lf 1130491477735243802) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211559) (lf 7453376426261984362564) (lf 3211559) (lf 3211559)) (lf 954857684640038936))) (node (node (node (lf 106663500660868) (lf 13422362676) (lf 106663500660868) (lf 106663500660868)) (node (lf 16644571321) (lf 9150503897146556252218) (lf 16644571321) (lf 16644571321)) (node (lf 7181475939) (lf 138001460691006) (lf 7181475939) (lf 7181475939)) (lf 3539301)) (node (node (lf 1187979) (lf 139653010145376) (lf 1187979) (lf 1187979)) (node (lf 46734412161093) (lf 954875277229064268) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826438324303) (lf 999873890375893000) (lf 69826438324303) (lf 69826438324303)) (lf 1138778)) (node (node (lf 15033704592) (lf 1117021358502264872) (lf 15033704592) (lf 15033704592)) (node (lf 59928551710789) (lf 9371999957110039068772) (lf 59928551710789) (lf 59928551710789)) (node (lf 14093884496544902529118) (lf 891800693055733792) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 1026932874555457612)) (node (node (lf 8633913990596238000266) (lf 1053944574500094004) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14899888326) (lf 134702523744288) (lf 14899888326) (lf 14899888326)) (lf 3244337) (lf 139646432870424))) (node (node (node (lf 11074183301) (lf 125356808634426) (lf 11074183301) (lf 11074183301)) (node (lf 12953559213) (lf 9372062984415078187066) (lf 12953559213) (lf 12953559213)) (node (lf 13134604253569890156580) (lf 138001997742150) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3359091)) (node (node (lf 1187981) (lf 94564040146984) (lf 1187981) (lf 1187981)) (node (lf 117111747289221) (lf 9371954907919625748556) (lf 117111747289221) (lf 117111747289221)) (node (lf 111830139851395718072385586) (lf 828750301761896460) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 102258474024971)) (node (node (lf 1351717) (lf 837764094731173932) (lf 1351717) (lf 1351717)) (node (lf 7449731147) (lf 137997836484616) (lf 7449731147) (lf 7449731147)) (node (lf 3178761) (lf 891803990382477350) (lf 3178761) (lf 3178761)) (lf 1117018061242564708)) (node (node (lf 103365704237196) (lf 1144024264971190324) (lf 103365704237196) (lf 103365704237196)) (node (lf 52232909905995) (lf 134701180977188) (lf 52232909905995) (lf 52232909905995)) (lf 3375425) (lf 1026932871938015256))) (node (node (node (lf 109960827576452) (lf 13422510152) (lf 109960827576452) (lf 109960827576452)) (node (lf 140200551866543) (lf 8265060189303468556360) (lf 140200551866543) (lf 140200551866543)) (node (lf 15504023753) (lf 666607517547266056) (lf 15504023753) (lf 15504023753)) (lf 3441021)) (node (node (lf 18143619751945) (lf 954865381221548072) (lf 18143619751945) (lf 18143619751945)) (node (lf 15503777987) (lf 9150593983432754987092) (lf 15503777987) (lf 15503777987)) (node (lf 2040053) (lf 7305649324896429572116) (lf 2040053) (lf 2040053)) (lf 1053936877918584843)) (node (node (lf 125355869642884) (lf 918828888023990316) (lf 125355869642884) (lf 125355869642884)) (node (lf 1679505) (lf 1130496974353940492) (lf 1679505) (lf 1679505)) (node (lf 3195157) (lf 891806190613872682) (lf 3195157) (lf 3195157)) (lf 15301640216)) (node (node (lf 12819226791) (lf 123151745499188) (lf 12819226791) (lf 12819226791)) (node (lf 15101305045) (lf 138000118186026) (lf 15101305045) (lf 15101305045)) (lf 3424585) (lf 1144037459110920216)))) (node (node (node (node (lf 286731) (lf 109962706092076) (lf 286731) (lf 286731)) (node (lf 1387172460461588500) (lf 7527172404258653405242) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332690051161) (lf 16845226032) (lf 53332690051161) (lf 53332690051161)) (lf 3293535)) (node (node (lf 918828891648401546) (lf 136353669906516) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 13624713411) (lf 8634085142770878251080) (lf 13624713411) (lf 13624713411)) (node (lf 137454725906634) (lf 891787497708060680) (lf 137454725906634) (lf 137454725906634)) (lf 12483387450)) (node (node (lf 1318945) (lf 1053958868151468072) (lf 1318945) (lf 1318945)) (node (lf 99739700883462732043010058) (lf 1144040757645852762) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007725) (lf 738678303040503840) (lf 1007725) (lf 1007725)) (lf 1035933476740448320)) (node (node (lf 90068884478223274941366282) (lf 9150593961442522431532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726246480931749908) (lf 1130496975293464602) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3457321) (lf 8191264204709729747014) (lf 3457321) (lf 3457321)) (lf 1116987273641295896))) (node (node (node (lf 4630585349) (lf 15033172020) (lf 4630585349) (lf 4630585349)) (node (lf 34638576050203) (lf 8634031091878768312378) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789635) (lf 1130512371275055172) (lf 15369789635) (lf 15369789635)) (lf 3391851)) (node (node (lf 1695883) (lf 139653278580836) (lf 1695883) (lf 1695883)) (node (lf 55531042086981) (lf 8634031101774372962380) (lf 55531042086981) (lf 55531042086981)) (node (lf 958563) (lf 6051198665889813790732) (lf 958563) (lf 958563)) (lf 15301640203)) (node (node (lf 2617548835) (lf 900814488306352172) (lf 2617548835) (lf 2617548835)) (node (lf 14832738507) (lf 1103458883646619656) (lf 14832738507) (lf 14832738507)) (node (lf 17114808542) (lf 765702102512386084) (lf 17114808542) (lf 17114808542)) (lf 1035944471856726100)) (node (node (lf 26941055131661) (lf 105559156588596) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426865737) (lf 1130514567882424352) (lf 66526426865737) (lf 66526426865737)) (lf 3424565) (lf 954868679756480536))) (node (node (node (lf 73735) (lf 109964048269376) (lf 73735) (lf 73735)) (node (lf 69823350956079) (lf 8633995066380284166208) (lf 69823350956079) (lf 69823350956079)) (node (lf 125909316706469) (lf 134705073340504) (lf 125909316706469) (lf 125909316706469)) (lf 3375481)) (node (node (lf 1812111379) (lf 1116987273641295912) (lf 1812111379) (lf 1812111379)) (node (lf 8412634141899923931268) (lf 9371972922318135263308) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2007219) (lf 765688908372852748) (lf 2007219) (lf 2007219)) (lf 136348770959400)) (node (node (lf 55528894308389) (lf 7527136367765052981292) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695947) (lf 1130511267736879112) (lf 1695947) (lf 1695947)) (node (lf 3293449) (lf 891813892429758502) (lf 3293449) (lf 3293449)) (lf 1144042956669141003)) (node (node (lf 3288719403) (lf 1026932871938015284) (lf 3288719403) (lf 3288719403)) (node (lf 104576584825608357357961290) (lf 1130496976098770982) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3522881) (lf 1035944469373550616))) (node (node (node (lf 1138699) (lf 128656283091016) (lf 1138699) (lf 1138699)) (node (lf 35738356162593) (lf 9150503904843137646664) (lf 35738356162593) (lf 35738356162593)) (node (lf 2040037) (lf 720650710391455752) (lf 2040037) (lf 2040037)) (lf 3359103)) (node (node (lf 1261056276323049492) (lf 1116994970222805032) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 40136939708425) (lf 9371972926716181774420) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147495) (lf 765693306419363860) (lf 8121147495) (lf 8121147495)) (lf 105562444922932)) (node (node (lf 10846892702916925472774) (lf 9150503889449974857772) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1843345) (lf 1130512367516958732) (lf 1843345) (lf 1843345)) (node (lf 3522841) (lf 891820483057057840) (lf 3522841) (lf 3522841)) (lf 17046683672)) (node (node (lf 35737416572945) (lf 139646433181748) (lf 35737416572945) (lf 35737416572945)) (node (lf 1826911) (lf 1130512369530224682) (lf 1826911) (lf 1826911)) (lf 3342667) (lf 11543085096)))) (node (node (node (node (lf 548899) (lf 123156845821996) (lf 548899) (lf 548899)) (node (lf 1564857) (lf 8412616119798322495546) (lf 1564857) (lf 1564857)) (node (lf 12986944728738600517664) (lf 16443179096) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3440993)) (node (node (lf 647185) (lf 15435874394) (lf 647185) (lf 647185)) (node (lf 14161600707) (lf 8634103157169387765832) (lf 14161600707) (lf 14161600707)) (node (lf 7315742821) (lf 101164197281800) (lf 7315742821) (lf 7315742821)) (lf 13422362631)) (node (node (lf 53330676293657) (lf 126450683035688) (lf 53330676293657) (lf 53330676293657)) (node (lf 129206509478091) (lf 9150612004428334268512) (lf 129206509478091) (lf 129206509478091)) (node (lf 2056381) (lf 828753601639006240) (lf 2056381) (lf 2056381)) (lf 954873077803057163)) (node (node (lf 102815948431523) (lf 9371972904725949218860) (lf 102815948431523) (lf 102815948431523)) (node (lf 1098999269653364932) (lf 1130511268944838682) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3309867) (lf 999910174259609674) (lf 3309867) (lf 3309867)) (lf 112155286732824))) (node (node (node (lf 4630683653) (lf 16643981364) (lf 4630683653) (lf 4630683653)) (node (lf 11585104749883086422042) (lf 1053944574500356154) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15504007331) (lf 1103503967650562116) (lf 15504007331) (lf 15504007331)) (lf 3539307)) (node (node (lf 1140957193) (lf 136355146301546) (lf 1140957193) (lf 1140957193)) (node (lf 97926681115941660810297348) (lf 1026932871938129996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 974931) (lf 7231790286609372577804) (lf 974931) (lf 974931)) (lf 15704342535)) (node (node (lf 3422904355) (lf 1008900880973856812) (lf 3422904355) (lf 3422904355)) (node (lf 14832738501) (lf 1130488177992351752) (lf 14832738501) (lf 14832738501)) (node (lf 3195139) (lf 90165859450916) (lf 3195139) (lf 3195139)) (lf 125351037190155)) (node (node (lf 11068532859376786292772) (lf 1144019866924613684) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53332287234073) (lf 1130494776941264932) (lf 53332287234073) (lf 53332287234073)) (lf 3359035) (lf 109957203165208))) (node (node (node (lf 40133852209157) (lf 123158187999296) (lf 40133852209157) (lf 40133852209157)) (node (lf 11732696719070832476190) (lf 9150539929242110165056) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 61029808136231) (lf 138003608354910) (lf 61029808136231) (lf 61029808136231)) (lf 3473785)) (node (node (lf 46732801155093) (lf 109955995041832) (lf 46732801155093) (lf 46732801155093)) (node (lf 56629748359235) (lf 9372062994310682837068) (lf 56629748359235) (lf 56629748359235)) (node (lf 1859795) (lf 7453376395475658784780) (lf 1859795) (lf 1859795)) (lf 900814488306286603)) (node (node (lf 88255274414894044026257412) (lf 7527172396562072010796) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14966972619) (lf 137997836812296) (lf 14966972619) (lf 14966972619)) (node (lf 3244301) (lf 101166210727974) (lf 3244301) (lf 3244301)) (lf 426008)) (node (node (lf 3154468903) (lf 1144026463994478644) (lf 3154468903) (lf 3154468903)) (node (lf 104576584825607806998102042) (lf 138001058676774) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3227973) (lf 125351037190168))) (node (node (node (lf 614411) (lf 13690945612) (lf 614411) (lf 614411)) (node (lf 106115691421857) (lf 8412670170690432434248) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925227) (lf 6272631650169745866760) (lf 1925227) (lf 1925227)) (lf 3539327)) (node (node (lf 50031738740763) (lf 1053947873035026472) (lf 50031738740763) (lf 50031738740763)) (node (lf 13490512069) (lf 9371999948313946046548) (lf 13490512069) (lf 13490512069)) (node (lf 206716307161204) (lf 101165002588180) (lf 206716307161204) (lf 206716307161204)) (lf 864793392365174842)) (node (node (lf 15503581351) (lf 8412670155297269645356) (lf 15503581351) (lf 15503581351)) (node (lf 1745107) (lf 137998105427980) (lf 1745107) (lf 1745107)) (node (lf 3277083) (lf 891820490707484740) (lf 3277083) (lf 3277083)) (lf 116553870016536)) (node (node (lf 11215908654132681310224) (lf 1144037459110920244) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 69825364451407) (lf 138000118693930) (lf 69825364451407) (lf 69825364451407)) (lf 3424597) (lf 13422362664)))) (node (node (node (node (lf 1597573) (lf 136350985551916) (lf 1597573) (lf 1597573)) (node (lf 1466535) (lf 7822338323837052616762) (lf 1466535) (lf 1466535)) (node (lf 15101304993) (lf 1130511271360757822) (lf 15101304993) (lf 15101304993)) (lf 3391845)) (node (node (lf 385055) (lf 125359358771296) (lf 385055) (lf 385055)) (node (lf 8338874188302428700867) (lf 9371981927318366765128) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315693613) (lf 7305793433487435923464) (lf 7315693613) (lf 7315693613)) (lf 14227767307)) (node (node (lf 10625756967207516225552) (lf 1026943867054456872) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1053955576194228362) (lf 9150639026026098540640) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 137455329837244) (lf 909828290536620064) (lf 137455329837244) (lf 137455329837244)) (lf 1144024264971190283)) (node (node (lf 129205167022243) (lf 918836583665713204) (lf 129205167022243) (lf 129205167022243)) (node (lf 1098999269653250196) (lf 137999044952090) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3457325) (lf 125351036878872))) (node (node (node (lf 13221568645) (lf 112162668904506) (lf 13221568645) (lf 13221568645)) (node (lf 9224218816401005428890) (lf 8634112156672061128762) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876069) (lf 134703462678598) (lf 1876069) (lf 1876069)) (lf 3260783)) (node (node (lf 3288473609) (lf 864785690750451752) (lf 3288473609) (lf 3288473609)) (node (lf 117111747322053) (lf 1144026463994593356) (lf 117111747322053) (lf 117111747322053)) (node (lf 1007667) (lf 8191020978444014092300) (lf 1007667) (lf 1007667)) (lf 16644137080)) (node (node (lf 15235063971) (lf 1144008871808237612) (lf 15235063971) (lf 15235063971)) (node (lf 990904631520952460) (lf 1103473177297993736) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3416479) (lf 7453376408669798318116) (lf 3416479) (lf 3416479)) (lf 1026943867054456843)) (node (node (lf 95119232770189) (lf 1008916274136809524) (lf 95119232770189) (lf 95119232770189)) (node (lf 12691900403601361141784) (lf 134702523777060) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3522875) (lf 1117002666804314136))) (node (node (node (lf 79790579942186610048679940) (lf 136352327729216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12953575599) (lf 9150593972437638709312) (lf 12953575599) (lf 12953575599)) (node (lf 15504007367) (lf 630578717843881992) (lf 15504007367) (lf 15504007367)) (lf 3219847)) (node (node (lf 14228299908) (lf 136347495333928) (lf 14228299908) (lf 14228299908)) (node (lf 12027736542807803314182) (lf 1117009263874228308) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 991349) (lf 828750302298767380) (lf 991349) (lf 991349)) (lf 94564040146955)) (node (node (lf 125355869642914) (lf 8633977040986658373676) (lf 125355869642914) (lf 125355869642914)) (node (lf 1843407) (lf 1130484879725854732) (lf 1843407) (lf 1843407)) (node (lf 3244303) (lf 999890383050309670) (lf 3244303) (lf 3244303)) (lf 13690830872)) (node (node (lf 7449468967) (lf 1035944469373550644) (lf 7449468967) (lf 7449468967)) (node (lf 6241869901) (lf 1130514568285077542) (lf 6241869901) (lf 6241869901)) (lf 3211591) (lf 1026943867054456856))) (node (node (node (lf 1663115) (lf 128656551526476) (lf 1663115) (lf 1663115)) (node (lf 106115624304800) (lf 9371900862525073948744) (lf 106115624304800) (lf 106115624304800)) (node (lf 59930564976683) (lf 738665111585325064) (lf 59930564976683) (lf 59930564976683)) (lf 109960491499544)) (node (node (lf 1269898) (lf 1026930672914726952) (lf 1269898) (lf 1269898)) (node (lf 1646789) (lf 1053965465221333082) (lf 1646789) (lf 1646789)) (node (lf 2056315) (lf 7453223280784909303834) (lf 2056315) (lf 2056315)) (lf 102263910252602)) (node (node (lf 26940786663433) (lf 9371900847131911159852) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933972369429) (lf 137998641790996) (lf 48933972369429) (lf 48933972369429)) (node (lf 3277089) (lf 108864000081990) (lf 3277089) (lf 3277089)) (lf 136347495235608)) (node (node (lf 3557187603) (lf 1144040757645852724) (lf 3557187603) (lf 3557187603)) (node (lf 12913288357932668928030) (lf 138001863180336) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3277145) (lf 15033172008))))) (node (node (node (node (node (lf 286725) (lf 11543150636) (lf 286725) (lf 286725)) (node (lf 1387172460461703204) (lf 8486367067296275890234) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 17114587343) (lf 16845045808) (lf 17114587343) (lf 17114587343)) (lf 3490139)) (node (node (lf 774698310208405636) (lf 125358553464916) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 5033730115) (lf 1144024264971337800) (lf 5033730115) (lf 5033730115)) (node (lf 109412288167125515646877738) (lf 765686706665242632) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 1138740)) (node (node (lf 4228112411) (lf 1053954470104891432) (lf 4228112411) (lf 4228112411)) (node (lf 58829979623499) (lf 1144039658134208602) (lf 58829979623499) (lf 58829979623499)) (node (lf 2089211) (lf 7453376403172240179226) (lf 2089211) (lf 2089211)) (lf 1144016568389681163)) (node (node (lf 1400875) (lf 1144008871808548908) (lf 1400875) (lf 1400875)) (node (lf 102762974726248130400632900) (lf 1130493676758532122) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3227943) (lf 891820484265033796) (lf 3227943) (lf 3227943)) (lf 94564040146968))) (node (node (node (lf 872488965) (lf 13690830900) (lf 872488965) (lf 872488965)) (node (lf 1531963) (lf 954865381624414266) (lf 1531963) (lf 1531963)) (node (lf 7181492323) (lf 1130525565012131902) (lf 7181492323) (lf 7181492323)) (lf 3424615)) (node (node (lf 1433745) (lf 126459138850916) (lf 1433745) (lf 1433745)) (node (lf 55530505183301) (lf 8265096220299510841420) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826438291535) (lf 74774173384712) (lf 69826438291535) (lf 69826438291535)) (lf 15033171975)) (node (node (lf 15033958561) (lf 1144042956669141032) (lf 15033958561) (lf 15033958561)) (node (lf 42336231399437) (lf 9372063010803357253738) (lf 42336231399437) (lf 42336231399437)) (node (lf 14093884496544902529086) (lf 828753601907441700) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 1053954472319729740)) (node (node (lf 8633913991695749628042) (lf 900825483422728244) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53332287332425) (lf 101165808181280) (lf 53332287332425) (lf 53332287332425)) (lf 3309873) (lf 900822184887795736))) (node (node (node (lf 13221666949) (lf 128655343566906) (lf 13221666949) (lf 13221666949)) (node (lf 105565801365676) (lf 7527172407557188288576) (lf 105565801365676) (lf 105565801365676)) (node (lf 107598678076771388835266596) (lf 138002265997386) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391859)) (node (node (lf 10805715081) (lf 1008900880973791272) (lf 10805715081) (lf 10805715081)) (node (lf 125908377182341) (lf 8486529206778466173004) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056437) (lf 7305631306099873546252) (lf 2056437) (lf 2056437)) (lf 116557561364520)) (node (node (lf 55528894275619) (lf 8633913990591875072044) (lf 55528894275619) (lf 55528894275619)) (node (lf 6375989319) (lf 134702523547656) (lf 6375989319) (lf 6375989319)) (node (lf 3211529) (lf 91265371078694) (lf 3211529) (lf 3211529)) (lf 1144039658134208523)) (node (node (lf 846771849111306380) (lf 954875276826345524) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232909905947) (lf 1103503965503078436) (lf 52232909905947) (lf 52232909905947)) (lf 3408193) (lf 1117004865827602456))) (node (node (node (lf 109960827576452) (lf 123158724870216) (lf 109960827576452) (lf 109960827576452)) (node (lf 17114325167) (lf 8412634141893413404744) (lf 17114325167) (lf 17114325167)) (node (lf 2040039) (lf 828747002958528520) (lf 2040039) (lf 2040039)) (lf 3473789)) (node (node (lf 48930482233365) (lf 102260621656104) (lf 48930482233365) (lf 48930482233365)) (node (lf 1035941177416278210) (lf 9371954912317672259668) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 2007269) (lf 738671708655091732) (lf 2007269) (lf 2007269)) (lf 1053936880133685292)) (node (node (lf 1368103) (lf 8265060173910305767468) (lf 1368103) (lf 1368103)) (node (lf 1843401) (lf 137998104920076) (lf 1843401) (lf 1843401)) (node (lf 3227925) (lf 12348751920) (lf 3227925) (lf 3227925)) (lf 15435874328)) (node (node (lf 104465350082726) (lf 125351037190196) (lf 104465350082726) (lf 104465350082726)) (node (lf 15101305037) (lf 138001058709546) (lf 15101305037) (lf 15101305037)) (lf 3162443) (lf 1144039658134208536)))) (node (node (node (node (lf 548875) (lf 112161729380396) (lf 548875) (lf 548875)) (node (lf 12819308723) (lf 7822320309438543102010) (lf 12819308723) (lf 12819308723)) (node (lf 53332690051105) (lf 134703329247300) (lf 53332690051105) (lf 53332690051105)) (lf 3318163)) (node (node (lf 918828891447050372) (lf 139652204838996) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 14161584323) (lf 9150593976835685220424) (lf 14161584323) (lf 14161584323)) (node (lf 137454725906602) (lf 855785093397463048) (lf 137454725906602) (lf 137454725906602)) (lf 12885426183)) (node (node (lf 35736342749209) (lf 1117009263874179112) (lf 35736342749209) (lf 35736342749209)) (node (lf 99740291179273090748661770) (lf 1144042956669141082) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 893021) (lf 828752502127362080) (lf 893021) (lf 893021)) (lf 1116998270033264704)) (node (node (lf 90068884532267569981440010) (lf 9371954890327439704108) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102762974726248130400518164) (lf 137999044444186) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3522857) (lf 909835983762571334) (lf 3522857) (lf 3522857)) (lf 1144008871808172056))) (node (node (node (lf 1409392645) (lf 15301640244) (lf 1409392645) (lf 1409392645)) (node (lf 11585104751532957909034) (lf 9371900854828492554298) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15369789603) (lf 1130514570298343492) (lf 15369789603) (lf 15369789603)) (lf 3441003)) (node (node (lf 1695919) (lf 128658296356966) (lf 1695919) (lf 1695919)) (node (lf 55531042021381) (lf 9150539935839179931724) (lf 55531042021381) (lf 55531042021381)) (node (lf 958547) (lf 6124985642184786214924) (lf 958547) (lf 958547)) (lf 15301959780)) (node (node (lf 2885984291) (lf 918828887084269612) (lf 2885984291) (lf 2885984291)) (node (lf 13758980237) (lf 1130480481410842632) (lf 13758980237) (lf 13758980237)) (node (lf 17114808510) (lf 101166076002340) (lf 17114808510) (lf 17114808510)) (lf 1053958868151468043)) (node (node (lf 24741897609229) (lf 1026926274868150324) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972287513) (lf 1130525562998865952) (lf 48933972287513) (lf 48933972287513)) (lf 3473717) (lf 1026926274868150296))) (node (node (node (lf 319495) (lf 112163071557696) (lf 319495) (lf 319495)) (node (lf 69823350956063) (lf 9150503900445091135552) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369543845) (lf 138003608223832) (lf 15369543845) (lf 15369543845)) (lf 3408249)) (node (node (lf 3422724115) (lf 1144008871808172072) (lf 3422724115) (lf 3422724115)) (node (lf 8412670170696942895236) (lf 9371981929517390020684) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056419) (lf 76971719917580) (lf 2056419) (lf 2056419)) (lf 139646432772107)) (node (node (lf 55528894341157) (lf 8412580083304722071596) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695943) (lf 1130512367248523272) (lf 1695943) (lf 1695943)) (node (lf 3326217) (lf 909828290939273254) (lf 3326217) (lf 3326217)) (lf 1144050654123114616)) (node (node (lf 3288719399) (lf 1035940071326974004) (lf 3288719399) (lf 3288719399)) (node (lf 104576584825608357357961242) (lf 134701314867238) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3547567) (lf 1053958868151468056))) (node (node (node (lf 106507) (lf 136352864600136) (lf 106507) (lf 106507)) (node (lf 175926223028272) (lf 9371864833728054919240) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876169) (lf 828750301493461000) (lf 1876169) (lf 1876169)) (lf 3383707)) (node (node (lf 1261056276323049480) (lf 1144016568389681192) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 48933166964745) (lf 9150621005030519259220) (lf 48933166964745) (lf 48933166964745)) (node (lf 8523800679) (lf 101165002260500) (lf 8523800679) (lf 8523800679)) (lf 125351036878859)) (node (node (lf 88859811084653856798556166) (lf 9371864818334892130348) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1008919579920498832) (lf 1130514566540247052) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3162395) (lf 107758045659184) (lf 3162395) (lf 3162395)) (lf 94560953106456)) (node (node (lf 91880723694654925561987088) (lf 1026943867054456884) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332690034767) (lf 1130514568553513002) (lf 53332690034767) (lf 53332690034767)) (lf 3490125) (lf 426024)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125355869110316) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1515687) (lf 8486403096093294919738) (lf 1515687) (lf 1515687)) (node (lf 1585320401323098144) (lf 138003608961118) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3490145)) (node (node (lf 253963) (lf 15704342618) (lf 253963) (lf 253963)) (node (lf 15235342531) (lf 9150611991234194735176) (lf 15235342531) (lf 15235342531)) (node (lf 7315742797) (lf 101164197462024) (lf 7315742797) (lf 7315742797)) (lf 13690830855)) (node (node (lf 53330676293649) (lf 128649974726696) (lf 53330676293649) (lf 53330676293649)) (node (lf 129206375243971) (lf 9371972933313251541088) (lf 129206375243971) (lf 129206375243971)) (node (lf 2007261) (lf 747685504979615776) (lf 2007261) (lf 2007261)) (lf 954873081494143048)) (node (node (lf 129204227498147) (lf 9371981911925203976236) (lf 129204227498147) (lf 129204227498147)) (node (lf 1098999269653364884) (lf 1130512368456482842) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3326251) (lf 111058057101386) (lf 3326251) (lf 3326251)) (lf 116553870114840))) (node (node (node (lf 9463472261) (lf 17046683700) (lf 9463472261) (lf 9463472261)) (node (lf 105015911276715) (lf 1116994970223067194) (lf 105015911276715) (lf 105015911276715)) (node (lf 15772442819) (lf 1130525565414785092) (lf 15772442819) (lf 15772442819)) (lf 3195245)) (node (node (lf 2214731789) (lf 139653681234026) (lf 2214731789) (lf 2214731789)) (node (lf 117111478853827) (lf 1035940071327088716) (lf 117111478853827) (lf 117111478853827)) (node (lf 974899) (lf 7305577262904345001996) (lf 974899) (lf 974899)) (lf 15704342539)) (node (node (lf 11208532131) (lf 1026915279751774252) (lf 11208532131) (lf 11208532131)) (node (lf 13758931085) (lf 1130491476527284232) (lf 13758931085) (lf 13758931085)) (node (lf 3252619) (lf 101166076510244) (lf 3252619) (lf 3252619)) (lf 128649974726667)) (node (node (lf 11068532857727317475340) (lf 918844280247222324) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526963769369) (lf 1130496975964553252) (lf 66526963769369) (lf 66526963769369)) (lf 3391803) (lf 1008916274136809496))) (node (node (node (lf 40133852274697) (lf 125357211287616) (lf 40133852274697) (lf 40133852274697)) (node (lf 12953575611) (lf 9371900858127027437632) (lf 12953575611) (lf 12953575611)) (node (lf 13208400242012121219142) (lf 5460866824533992112136) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506553)) (node (node (lf 46732801122309) (lf 116553870114856) (lf 46732801122309) (lf 46732801122309)) (node (lf 56630151028807) (lf 1008922871206723668) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859763) (lf 891789697939456012) (lf 1859763) (lf 1859763)) (lf 918828887084204043)) (node (node (lf 125905692565667) (lf 7822320301741961707564) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972615) (lf 1130525561388253192) (lf 14966972615) (lf 14966972615)) (node (lf 3293453) (lf 855775194571587622) (lf 3293453) (lf 3293453)) (lf 12482723864)) (node (node (lf 4228243499) (lf 116554273030196) (lf 4228243499) (lf 4228243499)) (node (lf 1810525) (lf 1130507971215212582) (lf 1810525) (lf 1810525)) (lf 3260741) (lf 128649974726680))) (node (node (node (lf 1155211) (lf 123158993305676) (lf 1155211) (lf 1155211)) (node (lf 106115691389089) (lf 8486457146985404858440) (lf 106115691389089) (lf 106115691389089)) (node (lf 61030211084387) (lf 738665108900970504) (lf 61030211084387) (lf 61030211084387)) (lf 196619)) (node (node (lf 10404224882845061103626) (lf 918844280247222312) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 13490512069) (lf 9372062998708729348180) (lf 13490512069) (lf 13490512069)) (node (lf 1693419988264583256) (lf 855765298966937620) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 918836583665713163)) (node (node (lf 126455515504802) (lf 8486457131592242069548) (lf 126455515504802) (lf 126455515504802)) (node (lf 14295916739) (lf 1130488178797658132) (lf 14295916739) (lf 14295916739)) (node (lf 3293467) (lf 107764488273988) (lf 3293467) (lf 3293467)) (lf 6040125464)) (node (node (lf 1466419) (lf 1117018059967332404) (lf 1466419) (lf 1466419)) (node (lf 69825364451359) (lf 16443179056) (lf 69825364451359) (lf 69825364451359)) (lf 3473749) (lf 13690830888)))) (node (node (node (node (lf 1335435) (lf 139649520484396) (lf 1335435) (lf 1335435)) (node (lf 1564839) (lf 918836584605384762) (lf 1564839) (lf 1564839)) (node (lf 123709958095008) (lf 1130512370872401982) (lf 123709958095008) (lf 123709958095008)) (lf 3424613)) (node (node (lf 647199) (lf 126458870415456) (lf 647199) (lf 647199)) (node (lf 1613893) (lf 9150639012831959007304) (lf 1613893) (lf 1613893)) (node (lf 7315497005) (lf 7453376393276635529224) (lf 7315497005) (lf 7315497005)) (lf 14228217940)) (node (node (lf 87046201075363972919787536) (lf 1117015860944044072) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1053954476615417994) (lf 9372063005305799114848) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 2089087) (lf 101165807894560) (lf 2089087) (lf 2089087)) (lf 112156226453515)) (node (node (lf 6862972516324592599178) (lf 954865381221548084) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1827027) (lf 1130494776672829472) (lf 1827027) (lf 1827027)) (lf 3522861) (lf 126450682724376))) (node (node (node (lf 10000375941) (lf 116560715481146) (lf 10000375941) (lf 10000375941)) (node (lf 9224227823600260169882) (lf 9150620990736868098106) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 59930162274341) (lf 138001997561926) (lf 59930162274341) (lf 59930162274341)) (lf 3285391)) (node (node (lf 3288604689) (lf 900814488306286632) (lf 3288604689) (lf 3288604689)) (node (lf 125908377215173) (lf 8486511192379956658252) (lf 125908377215173) (lf 125908377215173)) (node (lf 811091) (lf 666609718046916620) (lf 811091) (lf 811091)) (lf 17046683655)) (node (node (lf 11476983971) (lf 7084387488397454164012) (lf 11476983971) (lf 11476983971)) (node (lf 1695823) (lf 1130494775062216712) (lf 1695823) (lf 1695823)) (node (lf 3449251) (lf 891802892078989348) (lf 3449251) (lf 3449251)) (lf 1035951068926492768)) (node (node (lf 103915460010125) (lf 1026930672914726964) (lf 103915460010125) (lf 103915460010125)) (node (lf 12691900407449987383320) (lf 138001058660388) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3211583) (lf 1144024264971190296))) (node (node (node (lf 79791760533807327459983364) (lf 139650862661696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 17114341567) (lf 9150639008433912496192) (lf 17114341567) (lf 17114341567)) (node (lf 15503777959) (lf 7305541231908302716936) (lf 15503777959) (lf 15503777959)) (lf 3375485)) (node (node (lf 1736853) (lf 139646432870440) (lf 1736853) (lf 1736853)) (node (lf 12027736546106405347334) (lf 1144030862041104468) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 958565) (lf 7010483405318030360596) (lf 958565) (lf 958565)) (lf 1008900880973791243)) (node (node (lf 1026915284114751620) (lf 9150485875051465343020) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15101173961) (lf 1130491476795719692) (lf 15101173961) (lf 15101173961)) (node (lf 3260687) (lf 93464394334250) (lf 3260687) (lf 3260687)) (lf 14227767320)) (node (node (lf 7449600047) (lf 1053958868151468084) (lf 7449600047) (lf 7449600047)) (node (lf 6510321749) (lf 137999850078246) (lf 6510321749) (lf 6510321749)) (lf 3227975) (lf 1035951066443415576))) (node (node (node (lf 9887652990688889487364) (lf 136353133035596) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 106115624272032) (lf 1008916274136957000) (lf 106115624272032) (lf 106115624272032)) (node (lf 61030076801099) (lf 828753600028393480) (lf 61030076801099) (lf 61030076801099)) (lf 123154631229464)) (node (node (lf 12483518602) (lf 1035937872303685672) (lf 12483518602) (lf 12483518602)) (node (lf 13490495625) (lf 1117015860944044122) (lf 13490495625) (lf 13490495625)) (node (lf 1040507) (lf 828753601236353050) (lf 1040507) (lf 1040507)) (lf 1026922976333217803)) (node (node (lf 26940786647049) (lf 1008900880974168108) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132995625029) (lf 1103489670777962516) (lf 51132995625029) (lf 51132995625029)) (node (lf 3195173) (lf 111063023337546) (lf 3195173) (lf 3195173)) (lf 94561490010136)) (node (node (lf 1532083) (lf 1144042956669141044) (lf 1532083) (lf 1532083)) (node (lf 12913288357382577569822) (lf 134703462531120) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3359067) (lf 15301640232))))))
set_option maxRecDepth 524288 in
private def p24737 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9f41124e6d9cda028a765c041037a04e40ad4ec98ab6028a71ac0a31c6a03da763cbe5045a2fe2762c07b16ed3b0e2a485549d8301cc0c54ebd9d4e028a752c4dd1d4909ce0f582729d77092c1374ea38a2a07225bbc5090a163af24ffce0913fd16de33185b693ff3a8c5c789ff166a05f475d8b9093ff27fc5bb8ebf80723a2275cc0391b99155e2ca860f0aad3ade32885c893ff27fc0688513098e142426883971d6527fe75b85070a12142c4d289ff13662e44125821517253ade5c88ea31d6e2e1c5c781791d753ade75c8b351722085475b4ebd827e07840d34eb78a2a3adc6e6827c9d732e4475c8ea29d77085c5c44eb9842e2e240be8b8e9d6f034428984c70a121344024839b1d6b20cc759c76901aa222a758c2ed172914e630785389d5f13d4756c5110c9e198c3304eab8b5e1636321858c9d5313441d24e2f9c5e0472753c63f0abd13de26e837307620f6c27b45418a8217e2752c4eb09e9180633186008ca3194c3284ea38a1220022f9c6630be53a8627181f904113a7e0fc82069d3b30841a28c288a7b14f42884e1981863862336c66f0cda380a2b2c5650cba151a5dfcbbf0fd9384e5c6848117312efe10f821517aa05e40be8bbf1692372c0638e129b83370459a43f781ea0fdc5cd4e8389c607e47414de388c237946f14e9b831a2ede0518e330b212d865db8b6116c93a6606080629d2f032474ac30100d5382e01b8e0a9d2714245f78de517d914de02781d30146157429b85871c41391603d81e30a1614240d3812b1c893a46099845502e505c60278e2102e211545f64e8f8c96161a746c0bd01722cba745c17902fa2cea5dbc1b1035a2eda744c0c900c5152632585489d0f14245a88de5169d3a16284834506922f746f28bda9d07081c6ea82308b6b19bc2da4e81817a02e47148b2e96db142403e8de5063a0cbc5b64e7f817e02f459b4e7d89c6081c70084f49cab164472a81f096c306ac5b04dd98072376273dcbdd08aa30ea72bce570105154e32e85529c3b38740f84e798a122e245cc84551bca2e5a6d7c4c50a2236bc3224e2b898a38ac30d4e7180ea39c402783a317e6042473bc0a30aba14dc2c381709ce302cc05e80b9168239c45b24e758b0a39ce32e85909ce300dc17d80649bc72f745a88e63017a378a737c10101460204736c5590cb61542728c0b9036207c2726c0771c9938a61a68e288a770d141a48c3a8a67160c2c485330a7615142f18e509cd715740514e69814615642ae85330a6e15142ef8e519ca20182733c64b0bbd3996027805117b5305e10a8c169cc704cc0b74e619802397e22a8e5e9c5301dc2848e289cbf0a241704e5d8a120d141a48e5b980637946004e599bca310a6e5c03b1b952dee031803900762dea72bc5531cab19742d14e5380fa0d3405845a78a76169a728c00905b5393e03880731719386603b8e189c9b00dc0434e4b80ba386e0518e1b0a8915d631f857491df142c283818911de128c4744e4985ea0b32723c26b1c8137866f081ee9c8b073c02780a31c87157429b858702d939060f78de102d938fe32e85709c7b14542858509038a072403d81e31c7138ee0e48e398272069a71bc65b0bb538d62b88e338cba156a718c5790235384e28a850b0a0e384a717c0a31c5b386c2bc4e2b8cde19120b2c50b0a1201ec0b24e29865e0c726e9c07d1ba5389e29d85889c4b19c4316c6630c59388e2c480a30a7615820b2c1e3034505760ae801b02c93886099816c9c3f07bc70ec0a30b42386e32d85589c3300fc04343478a120d1c1a18e17988a37946254e15826e05da709c0a7050209a2708c4eb0a4e36866d084f29c1f0074011815a9c1b00f417f4e0b8182019a2a1c5270cda150c32fc65f0a21382628580ff80f203fa6d1c4eb1b45306e10a8c1a9c0f13a415e83e9072937566ea85b489f713a427d44f7871217e427b85418a82195a702c4ed09e5380e27585289be337c42da4e018c9e16ae33185aa8a7f194429f85c904dd088e272822309f537fe30b85410b9609c26fec13b004937ee08a82708a5313fc29445ad8b5a09c429f85c89bf319b46eac66f0b51323e1048c898a2237542d646498c9213122fac6530be914be283852e98cf323c644822d18cd15ae2a0856a82bf01140af4df78c0e18642dd4df58be217fe33785fe9be717fc6f8c66f0c9937be32985ac9bdb078c0cf4deb83c2068230ac4130ca2194c30a4de9827206ec0cf4de7848a09044a14dc78526371a6f2c07d06a60a4c1904de383e237862c1865b0b4108f628582430479377e285823c9bbb091428e4ddb815204926ecc0c700c91176173845d09b5375e288861f1bab194c332413b827604f426d4dd386aa0c826e8c0c70245373e06381249b9b031c0314dcb8602019a6e4c4e509f5371e03e83530631371620e851c9b87106428e4dc196a20f245ab4db780fa0a346db4dbf869e36f617a828b05cd36ee20d8db986a2102217fc0c905fe01926dbc32b069a0c626ccc51104de198433185c68a7b199429f85ad0cc214f43278d989b6b0f742818307092e36ce1e68db18a2217fc6d7c66f0cbd36b609f819e9b57137427a84431b53193c30ec6630c39369e1f3851c9b4b0f641e74da389ea149c6d0c64d1b3f19bc3364d9d89ba0ecc27c4d9b86ee00926ccc4f7096e081a279c4dd09e5) (q (ReplayFast.packedGroup 6 0xbbc1768c3286170fdc18585c1124e0fdc384830b0a0e0cfc204822d0a12142c182830906c6288a5e4c26d14111706169853a86171c240eb810707ee01c402680a30ab619742b88591061617040c78927874630ea2e0c30b124e0fda185c70903ae01c4083804d0146157432585df0ab619742c88571045a0c2c0c78a3d0b820b6251ec2ef188d17062b880710b81063e11681d7020e01c4240818e8b83004c07b430b98961c240eb8071020e0134051855d0c96177c2ad865d0b2215c418585c08e13041c1fb80710a12142c384830300fa37941aa831d06420c8c011828d147a2f245bb81a503522f6470b8bdb180230b40be802d16da395c7894bd98a1237941a48c391dda390c0168ec301052f261818e9306922fd251ec35500fa1424190828d05063794124804d147a2ddc77780a30ab2157432d864b0a8a177c7218bc91df62f6a5e4c04d05b20b84176845517b128f61aa807d0a120c841418303009a3a4c5f885df0c96157473480a28e130fdc51e870903be041c1fb8071009a028c2ae864b0bbe2f247628bef182e3b141448bf1809a0b641778bf097931c241fb8bc91dfe0fdc08380711e2e3c6e1d18bda9e2f077c02680a307463bee03d855d0c96161c2ac865b0b42077c02685090a1630040be8efb1e27077c0f84eff83be01c4083804d0146157432585870bbe0b4c77f8bdd1cf6300c0be816f002a0b8277fc071009a028c2ae864b0bbe0a247708eff05b12ed603d85590cb6151402685090a16069c09c8bb5005605fc0308eff85de2f7a770c289009a028c2ae864b0bbe3c5a5e4c1df00e2041c02680a30aba192c2ef8bef179a2f2460bc3a317d92f260268e5e8e130fdc6258709147b0e8c29d470997ea01ec5bb82491dde041c038804d0146157432585df0e12249e1d18c448e130a242e0c5c105de314a2e0c04d05b1160e0e881db17a10fde38483f70b06170460b8c268b83249c03881070b81249e05a8efe8b8331540ec85091bca310c1a4807d009a028c2ac865b0aa2302c714834d1df22dca2c1c70918aa14241fb8de518860d2403e807117e62ddc5f081dd08aa160c0f78c27020e17022c1c7090b05170603e8b7717c2249c2848de518863b842e049278a12379462182ed1b6e30da1fbc70907ee160e05e8c0a8a6f115451e43f78e12315462483451e26309c0f78bf309020fdc10f8be087ef1c2462a81ef17e601c407985070a12142c605817d124e14dc1fb88ea83df013428385090a1601ec5bb81e302ca2f840d3826903520774095813904d62f240bd816d0b06196c2d081ef18153c4e3848c55068a01c4026810703be028c2ad865d0ae216447898ec517e61204116818f831e004407b4f138e1231541a28071020e01340ef80a30ab619742c88be11e262fcc240822d0266063a789c70917c231541a28071020e0134605817d1e253c6623f8dae9e2f11541704f1380f6077c788c0a30aba192c2c385090a163c3670e8efb83520694095816c9df306b477d8c2e9d5308545ea47098e1214246f28ea89853306c6144ee3842a2f9a721c04d17c631146068c3902fa00b41768060985f009c041470987920d1c084807118961c246178bef1c8630840f28f151e25390e1e48c2f17de1c240e58c4b068e0424038804d045a148c60180bd1df130be1a3807102121c240e5804d0792300c05e80a30ab2196c2a280ab16ee2f740be8c4b03c63084291856108a639ec6df8c2f005a01841788c468ac3028c2b0860f0c8212aa384c3c918960d1c0848071009a390c5f781d91dc61c246108f15014615743258587043e3c42384cbef0a0e142c11685230e123c340584ee3869e3aa2721c3c918960d1c08480711e2a390c7714f15817a300a789cbdd180605f429b4f1183b23c445ee4ee3809a1424285807b16ee069c5ee8023025604e40ee8bc3014605ec01585591c46196c2298ee31cf53c460268e2102fa300a721c0ad0792312c1a3810900e20134284850b16ee069c5ee812b027207745e180a302f6390a787c0bd016a2d9a780cf0101453c366018bef0492145428580cb018a2eb413e8f0b96de071449fc1ad127d3c2628a85090a1601ec0d181a7016204e47814f0780260b62782c36501613c0e06281c89e0315742a480609dff38a45b945638ac6028a77ece93068a2fd270bc5091c2d0ffe29183fe9df70c8c18e4e1393fe384c5ce431389020c4a76bc5070a460f2444d4e6983ae3b5a185c1d7045a004c00a80fb0616063a12ac52304a917060268e6884a718fc2e082529d630a0c1468eb105b13be6051855f0c7e170412a4ef78356252a29dc53b188a0d046254ef58ab2028a49fc26d045a24fa779cedb03a22fa2778ce4f171a04cc7114eef9dde07740ef8bd69ddf2f8c0ed8c289ddb38a45ba4e599cb23122771c5451dc53bae29183c907fd3ba62838be917de148c1e48b0c9dcf120451a4e239c4605ba719c509068a0d247194ee589022fa2771c2e705d20182323c6630c8e1312770c17d18153b7e11682529dbb0bc46124e5d9cba303276dc1d7039a2fe276ccbdd09022f8a76bc1df17e93b5613681f4868f0d2c1a34e33975a37945d54e2d8c7e170208fc0a31c5a047a29ac017014638cc29a4ed38ac2062c2cac60f0b293b46284850b17762f9471cc07b1c713b3e5ce822d17e9175632585d49d9b) (ReplayFast.packedGroup 6 0xc4618e8eef062238240048b9d03ba2e3c5cc8b97171201d41a2833f0746004a19fc17d017a01ec0268f1086230c4418ecec51c120772189cc0317ca120460643119dde3824169853b0012141c5ce8b9917120c4408180131b762e12188c07500122e3c05e8ee085bf0c1c47d41f59db63bcc5f241dd8012384a050cbf508aa2f3202cce370a89004e0858e09173500262848009002602f40508f0f1c523c5460d8b0918020d3c72b8be50902016448b40a1802602f405d800901421c2461d8c0a80b3016417c8a828143002400980bd0176141c787870917f230345f2807718162ddc2918c3f1802246c00980090a0e016417c8a8680270024009833f0142077460d821f1cba0d247428e571dfa05f40fa41dd8026002428a85070a12142c0ee83471cba0b7c1168a351472129462a8dbb04fa2ec4185c26d14050b7e00983470a123a746148c271bca0d2418e41ef835a25120eec01300120d1c72e81dd06920d140f783a3063907be2848e5883bb14542838c2917ea315403d8b771b762f8c13e8bb102fa09b4478401380120c2c0098c1b043e07740f78e1703eb013402984cf0a0e142428588e71236245c25181890902378c48a41ef8026087c0ee8c1b0616002426785070a1207bc72b8bcd02fa246c48b84a3122a11841698e711d2507be009821f03ba306c038804d06a207d4051810903dd07d628380130a1602bc134826b06160d3c10f81dd1dc605c451e8bda82e301340be8c2480270c2c0048071009a14243eb81711d8a3bcc051855b0cba15c42c885e903ea004c16f8c29183e3794610873909020c4c1888015064606340d481ad16d6031404642df98263bcc3eb80710a12142c1168a350dfa03ec00880cd031606a40d681ab16da0b7c6168481124e2fc2009c1f50fae01c4026830b02e23b1477980a30ab619742f485590cb615440048509002630a45ef8c2100fa38a41a68ef916d5004e0fa87d700e2013418581711d8a3bcc051855d0c96177c2ad865d0b2215c400485070a12142c1168a3514721bf407d8013002203340c581a9035a06ac16f84a305c10b7e5c18b75179601145ec41f582e23b145f3821702e31f5c185800900e201342848eef0146156c2ae865d0c9615c42c885e90b0e05c40fa82df183e2f5c6148de502fa3084731831308a60a1c6df8c1c85bf00240c38c131dde1f5c03885090a1608b451a80fb0022062c0d68b6d1db201340be8e2083eb05c43eb8071009a3bbc05185590cb6151418581f5183e2f5c5f4817d05be36fc60e802d1dba018216fc07b0a12142c22982de83eb05c43eb8071009a3bbc051855f0c7e182c00481f517c63c6c5da41f582e21f5c038804d1dde028c2ac865b0b420c2c004850702fa39dc2298a331236142428584a3146a092c0fa4a33861605f4038804d0146156432d8545188a311c6df806118720bc462941718fae01c40268eef0146157432585870ab619742c885710ab2196c2a2830b05a605c4519822d17ae30a40be84551cc528ce2678461001201c428385090a1628d451c86fd01f628cc00880cd0946062c5c18e43035206b40238b7517b3031404342df9c4604ac0d281a91c3905c63eb8071009a3bbc051855d0c96177c185817117c62f3451e82de976b0ffc5f04a3d815e2ed20b8c7d700e2013477780a30aba192c2c3830b0a12142c0be817100f63c320b8c2d302e22fd23ebc107020228f45ec430b801214241858c0d16123004720834f1cae2f94240891705f22a0c02d87d69caf078c7844b09843e2f446068515099e142428582d308aa11845848a33122a05ec72b81870902062460189831c52071272bcbe503c63b42185c071009a2fe40838c0d03be028c2af863f0c160c2c6008bf9181a041c00483a307fe302a185cbf9020e01c40268c0d03be028c2ae864b0bbe002472b8ec517ca0c2c1778c069caf303461f835105bd39062848e5a9c2f05f47544c47800e01c402680a30aba192c2c3817d02d930fe16984cf08c2141c5fc8bd1181a302c291845516190c2e038804d1db6028c2ae864b0bbe156c32e8571030e0024763830a98772fe46168c0c83bb3bbc0ee8c1a984b02bc05685090a16069c0d1812b035239022edc0610a8a196c2ed82d898270d446098c25187630b45f84c3b869e307a616c5070a1608b42918a38984b0d3c6224c13869e2fb25f8c5090a16310c5f98c551bca08b47738c4897bf0a241894bd9820e042461341ef83de2fca474c1d51c411ce6284807b1dca1ce218ec33f0a0e102400485090a7601f418e8db706be30b461f82f110c90fde03e831c86173c1c07d40f5809a028c2ac865b0a8a01840038e2280130fdc5ec800907ee03d41d18215182503d600483f706160e8c60f400987ee0c2c038804d01ea30a410f834917f2309451e81d305de040407580a30ab2157432d864b0a8a177c02f800905b103d61698bf106160fdc038804d099e141c2858c2908c20d2416f81dd0bbe192c2ae80a3020203d43848dbb173e11540be88e8947b141c6dd8ba885bf0d24169804d17be0a0c1448c331cf628f416f4c338a12305e03e832097bf0d2402682d905c20bbc22a8bde97e30d441fb41dd83a607745e8430b87ee0c2c5ecc0bb017a1c262838dbb1745063e2b88591031d0c2e18583f706aa141c204850900fa0d541b1831c8b83))) (q (q (ReplayFast.packedGroup 6 0xd14049807b0b06041c03885150a12142c18980a7023a0a0c0e481a50036018a0f7c1b10172387a08ec0091b822d5c74680a30abe18fc30583fe813f024c1358583020e01c40048b5918aa0a0c1a3809f00262dd204fcbcb017206c408e409380f60024284850b168a031c1418093013b006c01b8ea30349024e004806316890046032800902560bfc0498b3f179a2f840f780111859024e032812b05fe01941a28093018601dc0f385090a1602c404f809d045a12040088a34813f0d3c04f4093809e01940958583020e01c40f78b650172024c05142ff801214542858b5917ea3b3c62a8283079207045e581ab128904ae17f8be4823b2f8c5e5804f02f2387a032c51504fa160c08380090a0e04745a88bdd1806312c5d6804f04da04ac03d8305189201946018bad017e01c42838509062602bc42f885b081212942058e2e860b312c283852310bd04ae6018bad04da00245a8851504fa079c5f78171045a01dc06080fb0609047628a827d02560c84188811d063a00240098b36863b01ec2c180090a0e0c740328b3e863b01ec283831d00ca041c03880bf009e0d14051855d0c96177c00483a31cbe2d3a18ec07b0012141c5ac806586a21024060803701120d7c032411d8b06041c0388507062602bc204840b023a2e7c5d88e3316be013c05c80a30aba192c1d185df1cbe2eaa08ec10700e209b405f868f0a120472188c51504fa141c19f826d06220c7402787110a462f8219fcbb11dae2eba188c4fd0a0e1424285826d063a0d141888b2b0143214c41c885f0142216a18ec31d18a90c8628a827d0b062f445d18e5d181a013c1888c0b064200240098b448643013c083807116ce02dc051855d0c96177c1d18e60862701ec28a85090a1638ec0d143118b06041c03885070792148c52d87db022a044c1fd80a31d4e182a095c51504fa079c189812b08fe0c4403b80c101f50c4628a827d0626142c0e28321062204ac28a827d0b06141c1a8840908160cfa0c5c22d00e216440c7818b035a2dd2190c515038a160c27e85070a12142c5fa8b29179a2e84027826d0642214c405883910be216c1ec83cb093208ac2908f1888ff0024284850b16b22d0459b8481045a2f22189c5830a0e1424285831317a22f947638c0d0e02290c291818f181619742c283a31d223002188cb9f127e2d8a184c46900cd0c162858a030a0e282c2898c4907e2107c502417197de300c28a850b1e15004617f822d0196141c6dd8583020e01c41e48be1009e004432e855b0b0a16fc0b880a3060a07b47104305820e3b7a0b8c5071b76313c28984c70a12142c268834106120c146218a2305f60cdc6ec8c3707362e041c28a2c802301c42b8859102e200420f7c22d0b06041c03885150a12142c0e281ef062206b405c89450da2251c1e4830917c2028c0998ed283df00242858dc103de2cba17fc22d0196141c6dd80090a2a142c2688b4518160f2437e828303822eec4a281af16ce00dc0458e1900ca0bfc7038b7d17fa301c1c28a26878700dc6e6433f809e041c03885150a12142c0e28321045a04cc1e1833f08fe2d7c0d680b9128e062c1848bb688ff08b4285826d10710f0e116804f00e20024284850b168a2e8c5b380c9016e20244238841035e0c1c1848e6f005e2dea190c10700e214245f28b65174202e4136811d823a216c429857d06123af2185c55f014504ae28a827d0616004c28a850b038a0c84116812b067e0f245d7893f16e50cfe2858a03128a09b40d68b5e8257142c0958c0a86432f945d08bf304da0c761e48852861700242858b41168a2cdc6e0822d06150c4628a81c50a162d9c5b983c9128a2d84141c03b1b9905c60d48e4c82570f24420409f813e2fca07dc3510161020e7368082814308ac1e583c30a4211fc23c8dae813b002426785090a162cfc5a58b5116b208b42408a351b820e8c2308537169d024e5f78bf5068a2f34027855d0abe192c31f85df0c16024c04e8bf281272fbc5fa834501262e3204fcbf5099e2fb423080a11dd102761d18bed0512028417040939dd62fa2009c0371d3100460c58011026603ec5ee83c917c10026004821f00250026704812b00fa027c049809d0026002428385090a162e245c78283171a078c13481a704d6008c0b88320850700245c78b8902fa14240958de50606004c4ff84cf1836118473c88ef119638a471e412b9c1204aa0eec63f0ad104ae04f8093013a004c004804d0a0e14242858b89171e05f40ee807b02ca078c0d381a904d204ac723409f9c12004c14183111c12027c2848de50026002402684cf17122e5c5c7817d039e306c230834908aa3bc43658e44813f3824009809f0623084c0048b90813f027c141ce09017a00245c7409f9c12004c1248009171e2e645c4809f068a30a204fc17d00122e6403a80131c8a0772009c009002638245c940138012141c188809f1d8a07d4141810300260d542048e0908362e12141c5091bca002419f8009009a38245c78e4f173a02f41a480a30aba192c2ef834d1d6230ca04fc50906223794004804d063a024c04f801306aa30cc141828d1c122e545c78b9717121704016817d0bb50c7628483111bca002418e833f9c122e5a18ec3111c12160c1818009009a2e745c78b891cf20d2405e817d069a30cc1468b9505da03d4299800d02dd) (ReplayFast.packedGroup 6 0x6fc28e4641818a0ce4044416382c618fe01182cc8c73170c7184637870a036230bc0bf0c2d18c61f4851c8c5704ec0b142f785160bdc1674617839a185a314cdd7088d189e2ff83cc8c4300fc043455780fe155c0c6461f8196049230cc1cd025e185e72a818c852314442df8270851f0a4414784da8c1f100c246460d87ba14da305c5390c0f1674209459381960dba043c0c5010d094e1298592810701bc04145fd809e388a2fcc04f1ced14ce02885328bdf074476a45ed89fe368a2f4c04501b5179e0378c2e8bcb141474145df89fe3842030c04d00c10176026805c80bf013402f44898a021222243c501090d121628084848907140424143d58a060f521e8c50307a10f3628183cc888b137c222444789be111a07bc07101ed05b6027816c831b01cc0c640f980e203e216ec05105b90b6e02882da80ff01bc03f430f80ea0c3a16cc05105b10b8602882e082e7013c0b9416f809e05ba186c0750619020603780808417138c105420989c60822106c4e304190e2e270838a871f13841c7438d89c20e321c4c4e10711081e271820689eb137427a452589fe1492117c505045d0f4e28183d2879f140c1e745db8a06369211ac505046908ce28282328463141411844f989ba13e21c3c4e1070d149e27f85268a5713fc295444989be1122220c4df0881110e26f84428bb3194c32445d38ca6189a2e7c6530bc91736329861e8a6f198c29b45998cc616622c0c64b0b01159e32585668b87196c77a45c18cb6179a2dfc5cf0b9916f62e785bc8b67173c2d9459f8b9e167a2c7c5cf0b1d15b62e7856c8b3b186430b45918c32181a2c4c6190bf1161e30c85ee8b07190c318457f8c8618a22bec6430c41131633784c48ae319bc31544a18b8612822b7c5c30bb115a630786408abf18fc305455d8c7e17f22adc63f0af9148632e85208ab319742e9453b8cba15fa288c66b0a2114e633485108a6f198428845318cce1442296c6650a21131632284c4894318e425045218c6e128227ec04f11d1062e080818a89a3138c74f44c780f637aa252c07b1bd9124e03d8de8863301f418c408f80ee023a045c07701150c6e03e831a863f01f418f448f8a12123a0d3c07b034d067e03d819e834301ec0d041a380f6068a248c07b1b59069603d81a48477142c11d448d8a0e14b223fc5070a610e5e2748396811301dc044408780ee021a046c077011911462738450873b13a41ce439989d20e621cac4e907290e6e274839a87ff142424843fb8a12124a1fcc509091908fe285823e8473142c11c40fd80f203f2004c0091d0d0f2e0648dca878700245ac433f80122d5a190c00916a90c760048b50862700245a6431180122d12184c00916810c160048b3e85ff002459d428380122cda0fac009166507be0048b2e831f002459a418b80e2033407b41718b5e190c2ce412b848a070208ec5c30bd9018e01c80628143196c2b7409f80de02e40d8803100fd005e00b85390b1100467048010812700245a4401180223b1470980a10022024c5fc80091696031c7628be918421454289828300c62f040e08037007a06ac5b5809f18390286049811d01423742083c0c71d290286049811d018e028411680111d8a07d408385150a1609ac1418063038200dc76f85bf0cba04ac6018b61101104ae0c78c0d179604bc0c5411d8126004476280090a0e2d646dd812a8143024c0088ec500122d040638bef17ca1454289828300c6070401b803d16ca2d845f5809f867a0c9c407409380223b1400485150a12024c5a58c2117f22fa461484810192027c033803b006e07045b0881a813f00241808b4a8127145413e80111d8a002428385090a16024c5a88c03175a2fbc0b8826d045a00dc0608a0b1412312c2518309140d024e008851504fa0284049822d013e3a22051c13702c1028628a827d1d8a2f945fa8ba104da2ca427e85070a12142c050409f8a2614242858037007a0cf44208847060e20f2049cec5001211fc5a240118022024c7098009013a2cd2049c0111712013c5cc80751726160c5c78b85020602fc5ce83450146156432d85a11daa002459a80c902f2372c5c340118a0e004461080931b762f5c61383c917f200245a58283178205e404e8bf9178214545f481c103562312049c011184201c45d481011d3a2fe45d480bf17ae013c0e780a30ab619742c88c2900122d2c06483010126019c5f48019013d024e0e78009169604cc240818d035206b4049409f81921454284850b0602372c033801b006e07240d240939c9a2daa032c03b00cd004628380651b760194004801116a2312c6248523013a00245a882830239004604f8065001207bc049801105fe2d5c04ec0c700f614242858283013a018a17fc3450b06041c1e485231ba201c417f80c302450bfe283873b06263a3405380a30252157c205863f0c160fea095c009168237046168b568127024c09541ef8b06041c0048b59181a2f8c62a80c7009e0d1c1e48283179604b40bc812902da102c2c4860f0c1a0fe204fc0650b06041c038800904d6027c5a88bdd18063124141804f068e2f0c0bc81ef00262dba08ecbc318061454283850b17de07041168ef6813f019400485070022027c17f8b3f17c20f24291873b0026047217fc09f0126013c08e83c3001237045ab85230a0e246c7658e8a823b)) (q (ReplayFast.packedGroup 6 0x2cde1ed8b368bcf02d42f34b8980e2142403a8b991bca2e5c0398b8d1d8a2e245ce84cf1cb11b8e24f86e28c8300fc320449183c2124272fc4690e39001e22a80069cbb12fc1e94e5b80e201cc11a4e5988aa11843584e5789fe14c272ac14f036d393e32884f49c9b07fc1104e478b9a110a722c25f0a5d390e0a5849d16dd390630e858a9c7702f400342dd850a0b720b7c0c50119001e003816e9c630f6c7184e33855a2e42718c3e310e938be3af875b075a1daa713c3e5072d05b615682a911ed030609681db02d900de060803681bb00e406e47eb8fd6016c4944dd9886a00926d0c4eb1b41131e09f84c6989f313c0be8dd89c4712341344e21886e0c5c1fc4e1f9c3e3884403814d102d38860a4814b105d387e3f687ff029e1fba70cc01d01b5385e0cc81c09c2737740914e1189361102703c42309ea193c30e86470a1a11026fbc3db06e60e1a6d0cda10a49046e017811a9bdb03445ef4b87970e105a6f5c32d0a3937a60ad84509bc7092c6e04339867214726ecc17b1a6515ce01780b70101159e2b385728aab00bc05b85549ba313541cd439d87d20e726bac12d02d915062a084f8992716cc1064c919922324c1788d7499230bbc1758c909b9b147413c841e9b972f8c2244dc18cda3a926d6c37516d52f5e1ed8bd68dcf1b9c7504da987d21c426d2c4b70411368e21284950885365e21184409b2b16ac1064d7987d22d3a6b7c4e70a392d661ba83e916b135b627585249a8b092c7014d2f8c9e34a62d58206991305342684beb97d613e22aac0810aaa036202cc3df0829001e00a800700b12fce24e8bf298ab151471b82d898a703541c74c4f9a5205fc6a24b7397c6081a308cb730c21312e13785bf0ce931265e58ea08a6705f40bd8d2e82df14cc0b74c47848608ea622c28505d60b62621cd9b073130fe0e980b91cd5095608581df04a930ee1bc829b09b530e600d80da986f0b1c0228450985f0454519ca3309f130b621884b7096a239c2478303030e0f346fb822e985314c42c18482984f160c3024b7584822dd2612c82f0eca03544434c218c9e18742204c1f8a16090428e4c1d86ea136a605c49b1815111e01c806885a30aa4168838b097e130c2238be304110b462fb85fb0afa16cc1684c1385523036212844097a312d425b8bd098170a9c2204c0785522d7a601c42b0326123a600c3d907e20f325fec49d029607ac0dc408f8086023a332c07d00f619925fccd79192e0bb46be4bdd89c62f725fac2490a5d2fce0a5844897e30a2429a4bef970e10525f6c64f09e91c9624f872497d7193c2d58ea08dc701f403d86e297d30824373c5b30cb213ca371c49b092e1b8c33086e697cf01dc00c807b003e05840e34be588862f8e2be85ae97c309143934bdf87ca2d3a5eecc8909a12f6e32785ab09a11c9603e807b093212743924bd987562f5e1b983888cf319e434380d50d3d2f461c48bcd84122f2e2d985fa9793009c02e4bc38a6215f42204bc18b0612125ddc42909b52ede00c801f02c1289e51384848e4f01dc03d81c48e4b1c9c3308724976b01f403d83fe974314145d04bb18806107a5d4c2090b662ea25d7c5d90ce52eb6122828096670dcc599852c97572d8c1c34ba98cb213d25d1c1e1027e05da045c043011523e64858903054e23e25d0c49903122e7e32f85b5045d05060a0814309b52e6e2778526972b04e40cf466d8cda19325c9cda909e92e46212844691970a241a082ef11960b62186c3c906192e3e02280e0861f12041874b878b3a14e231bc0350c6d2e1603d81e301611596178838500be159406c4b83889e05825c0c04900492df60e6812f035606325b3c35316cd2dee124818704712dde6f785c896eb095c0ff823896e7367c2924b6f8846110a5b6c3e50a392dae1f2839496cf0a4c1734b658b9a18ba168c20b0982111a164c2c9003a0b425b1c5890a712d861f883d9082923c624a88f096bf17cc30e8441097e0e1a119c24b04652d66161839a96af0afc5aac37507312d462988583090d2d3e1ba8396969b0b0c2284b4b8b7237bc7504b49833208f25a2c42b07f12d06124823a967f184c2094b3b87e20f4259bc07100ea23bc1b98b358c062cce2fa8388965f13ac2794b2b83c609a2594c64f09e52c2608a8416947b28f41044a5b885e10b40124a3d896e13ca51cc2430a3923be1ed88ee94673adc1384a278b0614c2505c24904e128260cc848e940f066411c423583f208d2478c07500e623c2502c4f313ff194431749459d5a13ca49fc6030ca213ca493c35111f70db405848f1884a121a477c37307a5178e02785e31cce389c735800d02dd23a603b80c301610b6e021808880c301140b0405985b6016403048e788620fe2465c05900bd1f6e3ed8d7305e235b23edc2ed05de35ba01bc03701111cee0d586188abf10ec26d4295852e0a5426d43fd8abe0ff239cc34f05cd1c461ba83948e13176430183cc8e030dcc1e646fd883604a2368c40308fd1b2e02f868f9d860202337c3d90a5919ae0ec8e6a8cd302bc1b7466783fe377a332c43107f515ee1ba8e068237046c04085530af5198e10d84da8cc310ac1fd45558ace155232ecd970696365232dc2471b89155e05f802f0aad194e0fc822e8c9713446ea822e8c930fa41cb4557835a155a322c13b02c1190e1a7836e837f) (ReplayFast.packedGroup 6 0x125c792453d81ee140479c883703ea11bc29e8ad515462c4458f8497054a0e9c2bbc373175514f679c81f5063e0a3414d8451028a11bc2808577158a2a4424b83ad0a7915de0fa850b0752139c18f829905360a3422881450aed14f6270853c8aef34bc0fb84da8ad30ab45af40f79e7e0c0c07b85690aee0f6c28084e1126e2c1424a865f0bfe3af4451493786e60f6c28084e109d63a544c08495084a3c642968f271b5e0e142e689369303140427089890932197c793857109062c4a2bbc5770a1e0f7c57f897f1cda2be22bbc8990a0213842758577092a109478c852d1e4e0df42e685d9070a24de1028b908aef260457c849907523c9a2b4cf3b0ad224dc28084e10aee3b544f945779d2a20b22b4cf3b126e140427089e51dba27aa07bc303106e261c45c83731e7214042708227115a12546148e611e3214b432f81d901a619442ff83cd11de0d2c08480f70aee15a478984aa930f3ce428084e116022c445838987075212540a7853c9e8b12dc1034f3f869a3cfc1fb4f4387b60f7c4484f3f9e7e07d47a0c3db11213cfe1ef81f49e7b125c7934f3b87b60f7c4f24f3987b60f7c5804f3781aa2f4279ac5ff1d793cce1a6836307ed3cc66f4834d182d2c1628084e1162a264c5828f2f89323b5278cc50109c23c62485c14912150e3e5e6838e9e5b05344674f2b884613b46d54937892a126449b4e6d829e39b2461c14d11853ca64ba8ef712ed3c9e27f84eb1dd93c9631684829e470ea44334f218906119c4184bab89c22eaa78fc425092a119c221889f0c363c762b884829e3703543ad456d829e3b9a078c5fb0ada03c278cc4951b493c5e25b84f49e2b139460f40ed8bf615b407649fb9402128c4fd49b1936226d2785c3e3092e3c2a789c4ed09e939b62128e6c9e230a641d24c9399261442787c5310b06120a4b4c49512d137a6011801d1bd1120e21384a309053c3624c8497125d3c2e15684250a023c2629685cd1c212b2612081ff04ae08ea4b5cac9093a126c4b54ac99322127c56449698932125c4b44de985360a346f442cb88a211bc1654f079e0e21cc1f088849e0f0f8c1ef88769dfb0104044420b8c4618942d985891dfa082a73dc2ad1c21398e1d48bd197a2398a4fac50109c227cc4fa89cb092e39ea77fc041171926c625189b09dfb130c1c64efb892e12545654ef9892e125443c4ef7894630a276ec4eb1db93bd60a68b6e84b7096c23f4ef38b6216cc2c4851109760e32778c4e31db53bb627189449d9f125c767466781fa199a775c4950a6d3ba61b98bec9dcf140421284951dcb375c22141f583ea3b8e121832f03893b8624a8e5898531404212849518513b7e2de86851cb61a2a51cc50b14713a7628384da9c570fa41ba8e2a9d0b3b2c2794e019c0213e2740c3e905860e525c3c4ff170d399e25a85289cbb137426f89f69c570cac1ca4b3f8c022cfa6f9c01d01c13756068820889ef13ac27b4b1396260eb42348a8889ef035427b4c278536305a256c26308fd07d674e81f509592fb6280842709da191c5f649df9baa194a0fac4e3030e0c0c0fa89df1cce221c0fa8ee313be0c0c0c384e31cce224c1b988ad108a07e461388a708d2119c43488ab075a2cbc32786011d7a0d8c44e4c278a02109c2778e8493bf222c0fa8ee3112e0c0c4ef88b5184e22da6f8c24b1d4a37c43294c2786c60d844508edf1be63af24efc3730a06138c2338471100221b445488b7108e22bc0a682a903f2108c2778e2b088912be7508e011d4912b674e81f513bd0d1e1a384ad095e121c61383d2868f197c5a885ff1cb907d6273813f1bca0c8c0d4846f1dc2029c05781cb03c603fc60b801d05360a34071806708a206f40dd832d0a3a063c0fa833f1cca0c440f78e81068e1f5c01780829dc33b840d34ee39dc2069c0f1847e9dc3008c734c359182d277e0c383031cd2277a743ce870ce53b7e1d483ad151937e66fc85269dbb0ea44a24e6389e6193c2d585f31cc534be69784f89db713fc73d4ed989d6393e727862e9daf193c27c4da58a6e14b43278def1b4a13d25b1cb6307193b566d88ebc9da7309c75e4ed181aa1db2767c42716a13a761ac8e9c9d9736543274ec7912e0dcc60086030ca23a9445a4ebd86e630026f9cdf3165d3a561b98c0109d63a526fac37311de37d41c34eb184923702754c4a30bbd3a9e06a87589d4701240b04e9f87e2370274ec1950486142c19781c91d3a139c6f54e9d982e3a6600e81609d2b37cc27a4e93832201f4748c3591e093a36272851c846b08d46ea84d09d0b3a14244466d8cda13ca244c42709461222744c15908a13a1e3288ea49d0b17643174e8389ba13844f04e7b8a6e39e63278ea49cef03543b14b518a022d422f2c24b0bc927fe4ff8e049ce30e9c1d4886e9cdf0e9c1d48a969cdb13ac6d54e6989c220cc733882e97970e3c5e5820c9cc3137c733413f827e07840d349df93b6277c4d284df1cc1399e2808e61892a3982617cc2f0b71398e1c484c3041139862128b509cb313fc27589449c673ab427c49a58a0a14044d24c3f874e0ea44e14c2f8ca22cba3d1c3a907561e8a60ec3b7185d046e05b811a982701bc61f4557839a155a5ecc4951c652e761ed8bd8973312546094b9789d2307259dc3d9167517be05f85ee8bdb13742f64b91892a2e425c6c0c50111)))) (q (q (ReplayFast.packedGroup 6 0x3545ce4e6d87623cda4e8c3ed08fd25e630a84f292c7258c24f849712f1258e556849912c524e678689d11271176e1b985da987f095c7264bbb896a2eaa587c4e717752b9e2808b0e9317262c24b849912cd262e560849f13152a3e5478e688f6f0ea41d683b10f6d2a3e1d583af151d27ce57383b314f927860f5826e937b26f44e189f3074e27824dec9bd187e0ecc4dc49bd937a0eb44ec4e698fc61ef41d387d093a3127c4e84e4f86ea3a72647c4e3191d38ce734833c9c5b38b424b849912d938b64cc849f15a137561b884c31ba9312e62585269c5705241034dd59baa0e6a587c4ff0a062c3a712c1ff04c608ea6ccc1ff04c608e22bbc5030aed2f96146831e97270dd41d24b519d4a2d066d5864f098234a2589c4b716e52bb627f84eb09362942571cecb09f12b6e1f083d915712b660a6880095af03445a74acf9152127440d491d8a162472554c14f029a231a4fdc3f113f52a9e1f48394954b053c0a688cc94af228c1ec88988343377c11d81e30341295626e8e3294a720b41ec882a81ef03dc5824a5189ba3aba502c14f1189261e1ec87fa930322941ec889a92fb214c1ec8854928b13744a2497789ae08e248ec1ff172d18f627584ed116518ee27584ed159d15c60a4891c8adb125424c88168a7f2f9410640f79c5603da263c87f07c2228a206c89d07c221e21f7c85507c2213a1a3c8a507c22202132c82d07c2209a12dc3f10c0619cc59d818b9c0603cc5a040f781ee222c0c5846d1cda096c582818b01ee119c132432d83d63662132c34d04ca138c2808303111e0d8c12a8f290932197c2b884831111096e582818b09ca2c4c51c425995be0f74558418b83162c1431e8de91cd1062e0c580f7160a18ec271863d06c6096456e8aeb12f62b941ec856c84b318f41b1825b0482140407b8de500fa0c0c1a68365065a305c60f829b099a02c412c82390476061c26380f308c214fc2068499068e0f645738ae107de2b8a31ece931dc518ee582818b04b603dc18189d71d0627844f189db092a0d8c4ec83d907e238944ee846913720ecc770460d87ba21ca29fc97512fa0fbc4bb440d95b22b7c1f78ada831712340c5425584aa220a0fac53f09e9062e79980f71cda062c306830308c6103456e8af715ca2bbc1ec83f103ea389424c897a881b138c31d80f7060618f4287840d07b22604571440d8a1e13ac56b8adb1c4a120c2068a048c7b07d4798463b8a0203dc56f8ae707b207d44be849908c62bc4316c4ed1d5d1836181831f05360a34231846f08a23ccc0a2860d15ba2bdc5728aaf15de0fc424b8e248c1b138c280862d1d4a193c2d58601040e130c31d84970c1a3af231dcaa518022a9a316c50115be2b9c5588af114fa0f6424b84ed07663bb20c5cf3303150fbe27584951c9e120a0c5c0f71cda261c0c58a5714aa294c27583ee8957185459743ef81ee29441ec849509c61404757418b892a138c2808de50606062c56e8af715ca0f6429c859118020dc41d2423f83fe08fa0c5c883060618b40c5825587b222120c5c425092a138c2808b51185214b40ec865103163a94573418b89c614b432882271d4a138c29c85910a6e171c2968def08a63abc25a818b079a0fbc255418b8c7a38b431d8e3f096a12dc1e683d3041209540c5827093ff12545c98c0c8c5b1254271850113fe18b45788ae309d60f6477683b70f9927fe24a8ad715be2b6c4ff84a31c4a1034614498781ee39b44c3850115b22bb45758ae107b22aa42758eed076e1f2a554c49903ea25d24c3c303130e12545548add15ee2b941f883d91c4a3b4c5774aa9892a2aa475e8ec71da7138c24a85010a6215f42348ee7181a053447c4ec787ba0f645534ebd954a2b5c75e8ade955312542718aa90c5a2bc45558ae31d7b0f84778462d892a140427684f50c9e18b429b848307b22b9a554caa515ae2b7c56d83e11ded261e56c8aed15d62b8455483d9130d39b607b882893ff12544ff84829c4b120c71289fa9beb127429b4b9187b62e426d8c51b1b5f03f46ef48bd829e053445e426580fa11fc1328f0481ef123407b4b91855a37d255ac3db07c62ad257fcdd7181924de1ed83e3139103de7998aff08da03dc1818937116e13fc5c884e11142225c40d88a91d7a12746d84937926e2bfe7998afe9b1303541c44b7b8b663d1257fc0f706062bfc5bd4b9187b60f7c57e4b7b81ee22da57fcec711412b0e1d382a9070d03de07b8b7b08da3ccc1818b91092a36245618425092a138470f8f1f08860f7c30d8f3515fd2b0e2708f3915853626416883710563b4c7904b918a02138444e88ad1126205c1ef8f2e96f703dc49bc4e5126e28e2589c3d703e903de79980f695ff204c2b68892957b0f6c1f18abc958722b42b6881e93eb17342e4453d80920b3a07bc0f70a7a3cc24c0ced9090524de1a683d703ea0fda29ec0f70a021384181853d126e26044fa8aff07b607d4561849708c6197c78e8b1893eb0f7c4fa4b05869a0fda4fdc4a309de14924c0c9811e8227d66f281f51e220c7a4c3c4971de12606121830307be0ea474a81f5063e0a6c146846308a2051479e8b2f0c9e18b455b8d2f094612242f681f716f524de29e80f706063cec0fa831f051a118c237893713d627cc4e989fb13860fc41528d88926f3cec4fa83a91d2a2cbc4e489e90c9e) (q (ReplayFast.packedGroup 6 0x183c3e984eb16be2d444ff87858f521e1450487ce8ee70eb41c28f8b099213a43ef87bf0ee613ac5af8b5113fe1e9c3c08a090f751f7e7c58f8d06fa0e1410284690fbd3e361c1837d1f16133428c860f1f120fb43a8876d0ec22d7c752818b0ead3e2e27384e918493e2626582f907491efe2748b190c1e1efa7c3c4a30fd12ca624e8b2896eb06645ba4205884613b427a8e070c9e081430e84449efb13941d88f7c8ae7154c2b94f85866e0b6a58ac42317852bfe24a8afe937b139427489bd09ce257c0a78aeb1cde2c527c1c4e509d222323efc3a907621f7a7bfc88d1efb035441a42eb806a0baa5afc14d1d0d192e0fc864a9653053c58947e39efa0eb47bf47e196be2ca210cc4db0432118231fc01b0c7d1de623187dd0ef2119c3f187e10f363e060a68b128fc3118c3ee849b092a1f0c3f0843111ce123c297831506ca2e127bfc3950f913df61d683750f913dee1aa88e69ef307ec1044f77839a0c2a7bac13700c12d46275849d16a135b61f88d6c9ee7138c41a4c3398660a340084f7186ea2d3c708cf650729189e1ed8373084a0ab470883070c4d3dbe5ef83e5008e0e527b6c431091d001e1a480069ed7032c20f4f63924623740a788cc93ef05240a589f68e8b1d14374814f0de100ae0158f629ed300841664f67804e01fa7b2c04701b512960a084a49ec705fc02e418f9c12063a7b0c02700bd17f644f8767022a216200ac87110ce0fc4432400f801e00542fe4f5f90be229408a876c96830d2c2094b13968212cc5894b41968213d27aec4d112852ebe5d785289c6b12343c4c3550631094e129878907521e124c6c97b131a0eac3c64253876e0ec44b94229869a0fe209ac229026a094c7604a0b848a09f2002c4df141500060388001000a38d271dc1cf1c752b46591849b15a13c060268f0088bf117c6de4f5b819203ea7acc34105120b62365c0cd020203e20cfc2f1064e1b2a0a1c1a3033e050c1fc45658052159213ac2750a390bae14282eb070a0ac27abc0c5069a0cbc044801d06313d56215848e93a3274420a4f5384922742159c5d505653d462188a089e9f0f7c7314f4d87c214da6eac30307f1281e2d5850503f2131429b83d71ba925de0c381c0825b090c50340c1941206644bb4017825a005c0604f438a0e35ba12acf4304a9303624a8c0c9c2f090c70b4a4389fe290a72ec4e31cb9381e26f8e069beb137c6fa4f4b87ba14b27a4c4050919180e3018f2c9e8f00f40344491891e12442304f4580ee01f419e4f3983f2092c2d6457787b615da38dc24b133519fe05580248cfb19fc1d983b70cf919fe33f83b90e3538fe71f85469e4b0fb420f4df987ee0042165c42f0595275e1258df909a106d60c481b4926f24dc4eb83dd138d2efe1888bbf03dd377e0fc8230948714142808a429acf0aec1bb839a9447127c24c8a229ac306ac3294a4d893e12645264d5f830e194a696c07900f6377a668c24b1e49333e6b08d67035a3342666c07d1e7133266648d5f199e06bc69a4cc9999206ac0d88ccc999333240d68d2c8463092c1184f4187be105a79fc22504410c6e6f4831a9e7b07ac0c24bbf82ca2efc0d683089e7704e40d24669814e19a279cc28d00493c8e1468a29869a0c62509cf2314260eb45144f2387523c8a79bc31f085a0a3422842cb8036008c1654f35838209f4798c1e3034d30ce619801085330a6418c45ad8b5a081a797cc951ace05f46a843c78b6e191c1e382309d07138c741435786ae0b9a796c24b04e13c964f08b7709a12c2e64584da8a672c2c63c85331a4d06060a481809e470ecc5074f2182921342774c0a704d13b5626e8ee892af25641d4895699170804012495f92be26341d3897a97db13745f64b0b9616322a734c35106dd2c6679187b3076e29ca572c22501252a3e1f0841693672a3c7348ed515c926c64d889b2947f29042518a3e961705fc0bc8c7e93e73c9479089f28a5714ac5cd8b0b07e22c62794c1f91a5d3c9e1d284d904413c965518af7074e2c7a790c3ad07522a4278fc24b045d322e6a185331915038602380e09e3b134412589de9d0f2f6c7524b3f87e22cfa55ece871ad9096655e82588a7f053c29f47819e3a0eb41d887809e3b255c1dc87849e333c641d683b10f753c6653c83b90f9d3c461548afe9b97372c1034b51829e2d42786c2630a5d3bde13186d09dc313fc2808af495bb0ab477b48c3829e230a0dccee103712aee55d83db07ba2aba55dcadd07c62aea77bc2a914d93bc615682a914c52b061ee8ac096272c4c2214dd989b610ce2198dd882c701240b1418b8c9e19343008d9f03160f3a336c4eb0cd93bb6024862a93330c0c1e645c1893a12544cc45518b821542203c4070919189e313861a9dcf053c7734a05829a2812773cf2d12793b8e073820c8c23184420a4aff8a022bfa770c59f0c491dc60a5877097830e9c1548df69607140c2808b028bb70aa42ed4a0b8a6210945e0460396ee08222edc6030bb525ae08a8a0a86530c1c194496992d225aa6ebc4df1dcd2f6628084e11bae2f6276ec03f01c13b561da8a7a9cb3137472c4b3f87b22cfc1e64ed386aa0fda1bcc37909b5180e30185f51bed2f36281850115712e7606a8bcd17393b1e1838e9d07a1149629b86710a493af627f8501164d3abe32a857f08b13a761f6848c9d27) (ReplayFast.packedGroup 6 0x1f82305c4dd0752182a605c4dd0a5a25142e684b31815182e1b985390aee164430583cc994f3cb475b8ca698430f7c5dd8b068973251427984b91841372e72189f504e5016608a83ab00b12cce2708b329b7b0f9c3f14d1381fa3892686c429169915a61f1856885c70b8c5c94d0b89ba3b6a5b6c4e916d932fe75b8f2c827b099c2974061827a112c0304cbd892a12744a84cbb884e128c22c4cb989be138453a4435886210d40d34cb780e63a6a659c14d195132c61248ab29953138c29885110afa16cc6544caf893a053c30e85ab195313242214ca58842123a207c24b1cb22cbc3368659081e3292653c3b7165d32962df8f2c98db2f6c5974c6b87662cba634c3e1082518de073863697fb035442848fd89a2083406a883e8bb7386461c843a8b3f07e46e5423d89ca11c423387510eb61d9c0a684230b3e125424d849d0ed21d743a9823d040e16bc2be8445053e0aa46d4875e847b07dc0fc8757033228e4121823d07ce0fa46cc80f30ec61d843af876d074e0fc42ed459f8ea20534233876709ca138c5b786250afa16fc2cf85b309a2081c1068757097a14c41eb8a390ea62ff413989e102063dc43af83df07c6046a255c4951e2105b61d983f3095503d61a280f4812b02540b6890491f3011c6f982ce8bbb26dc15689b882db23e404a82a511f902560b688f880bf17742a382d9012a017a305c3250c1515960668564861b0d0c1864adb80ea2b6a220c52d09721102592c49b092e2c9262bc03f17192d760618b5b807e022258ccf5f024e347a308c3f10c212c360118e21034923ee0a688fb04192c1e1d4894496032c045838c6d02f6344a583c17f02f231aa580cd0d18d205f4685403b807601a20dcc1b908850a6e14d831e95f305340fc8e7c95bf126c24a8ab8800b12540024a8793ce23644998e4313d127b6284851c8f4312e46d547338f4214bc48d8913123613b457d8a870e6627b2559c187045d1cce48d87a104ce1ccc24d8ab306ca2c62543c91b13ca246c2768afb1f0227b62318af89237183c3d0c4ed09d612dc2598b01161a2b7c58389ed1236053410385af0afa11143d08469150d23ee5f184448f430aa447d87a095bf13ac2768463161923ee1ba8ade8f430a7c1548b6b15bd17e606a882c8bc70d3419783f688bb3acc3d043a1994a329c2918c9a861f3d2447d422186ea3a02084c4d70441041e05f8dbc81eb0a1c1874007800e32dc07a83a3197a042407e8ca881eb0e8465c807508ba32c47038caf039e041c1d08cb900ea3a5c62b8cbf000e32dc1a7817d01ea114c2f18cba88bb32fc6588e07195e073c74b8c5702fa041c2fc43a1800e32dc7558007196e0b8c0038cb707420a4c1a78b5d16b611741088cb29d570be45b34cbf800e32dc1d18eab1979001e74b8c57197e32c40038cb29b7b074c7354cad819201aa003ccbb03a6041c1778217195e32b40034cb585f22d9c39c829707f1178e17782f1196e36fc65a42e188561142007c5e3001e0b8207ac0f51e02114c0168dbc9d970be422e4ec3817603ac02f4dbd9b7a32d2755c34b197d32ae0a081a6820f02fc05e8cab020e315a015c0bd00553a2614a82e683a3040c0e885c297030a3c5c04e07842e32ca656c17902fa32b41e58c569ba327845bb8e2a9633101c0584a358a0228d24d9c9b30f6f2c643db87c987720ecc3e44d2d8ebe1d8c1d4876a8a57149c275852a9a531e2c3e2c49f0f8925be24e849b12dd1e0e24d878295c30ec41db8ae0990f244412588e498eb0ea442a498d84a6263262ec753102203544034a358a06141451a4bc5817e1cea051c4e701452de65e2818b16f1067e016819e98b71d540a68750923f053448f4c59883a164a614c767111203544184b359da220da479c373166a0f32469c8d3117a23ca5f8c49f036d1aae24d8954807b00f4033469b87ba1a6a34fc69f07c60f7c34d83630d551c8e1f482c31e891c865f8872307b21c825f8c3dd07c21cca5cec1f917392e961208d2c84bf097c3684afd89be30a2301c1f90c052b6e1a08bf0955301ec03c81ff047906be75584d083572aa40d78c59035631720d7c1ad035e31da560c07b00f2098c11f407d80fa01ec1fd4aa998b631d40d88c8693df05347658ea493130fa41618dd1169924d62878f8091b721041ed883e8fc7141c28e47df90820f6442147cf885628223e6cadb15822bf23dfc07b00fa19823d4c2c71d111e9621781571699179e76185e68f3f187469484c108891e4624d8b128f0b22b40a688048eeb236c4f7814b126915c6554857113111dce0a688028993130410342059c16139c0a28204879f139c01d81610272057428c8e0b038908160e48e1e83171464272818b01ce08145d282250707085413e4205820e0812115c14b126108160c580e9168e08141d883b709d220a427484e7184a139411287f9110a183c44780fd16be2b2441f42059efa3e0a0c5c18b09ca1daa0c5c4e7099a146427284e9040a1e5c3d1879d0f360e141be8383075a183c3c987a51f1213ac1f6879908d21e7c7528dc11c0e193c0c586010f2208ac1e742059f161dcc2748775029a145c102829f09921f3423487b307660a9c3f183630f81132626484e909da3cac73e8495093a07e43c2420589d21dd40a687a90f9a13b410284c31cf91ea62748775099211a43d983b30f92))) (q (q (ReplayFast.packedGroup 6 0x20b40ba83c7876e1d520bac82b000220b41218821048a208c529866d106e0f1c3aa40c7818e019207cc0f902ea1a9c4154175800203e421f85f914a605d412289ab0f2e045465383b708ba278a353c0f90eaa03e42788001087e17e43d18a5302ea091441181150cda117441b45f993b217e43cd46939916009421c8b968c2b137457f44298936302a1fac0191ed103e606882450a36145407c83f508520dd41cd8d67058e1a4c23bcc8b14b62e5a214c24501f2214412280f910a60dcc0008c7507ea05d40fc8477028a13e432785f31bee0a7c22882e10852216c5f6885888ef091407c800118ea3ca40ba43f581f205d4000824507ea31d442b87f3029a3ca21fac3f5087f146c56b43f5848a03e44284131849623ca07cc0f90002146c0688b4f04aa0fd40988e7687eb22143af83b7078f045422e437d8c26171c08a843f1bf504c607c8e9d07520f7c30a84f881f30344000851b01f22d3c09888a50752223a098c0d10a362d3c0ba81310752378c1f88882826313ac0ba824b0002034428d8b4f04aa07e426e888506fa3a94282864f0c9a16dc29b86471b3e08bc293818708f6329445040f982ea07e428284dd000206a407c87850d4e229412584eb197e3c4459785df07ea31b461781010c9e19641e085b70a6e0f1c2df822f026211dc75d81cd017e32da3c2c4f902ea000407c866d03f2034432785ab09a2146c5a7888f15b61e1207cc1f90d421a8c448889b049632fc7888b2f07e630bc08881170c9e196406680f90b6e16fc2ba822f1eee3aea56dc37309f234bc32781450be637dc14f845105c210a445b8bed116515062a08ac29467224c4e8c14d0ff50256215809505c11a262978cb11ed919b61f88f1088bb13e432b859d146610fe7a9841485ef16744e841758a3603445a782431042090c7b340959b6e0fe2000cadb0cda10fc17b800104960d9c1b6836306ba318c23382450a361a2422e80b107da05d4231806b044a0b246e08f7f19e633bc6748c6102fa0252344c2450a3611741f6868898c7037c336c00106da2f7c068866c9793118c7124adb86da2b6c0004b359c5e0ec41dc88628003146c1b3800109ee091422e84030eda2cd41d78870966b2f7c4474adb89ee2f7c28d8245000211741f6843f05ee092c3368c2909de14a433986750ca216fc7898f2d1efe039c11e466d887e0bdc28c851b0a2a384c0008367048a11741f6806b09ee092c5ef866d1b92085466f8c6301d608f2336ce2f049619b4631821518c119b6075866c847b11b43b2823d0ea928f603b81c291e709c475b8ea48ecf223c1d688708d13370435e466d8496180c13885c51b3e380c41a4661966a223a21fc0010486146c21f8f710eae20fc1d78471107513de06f8ef301b510fe23e800104861d5c41f83b110910e2628d8f7085ef146c7b88f8b0002091420188510eb2217c1d784f708e22132089c049089e0bda076c0b5179100061218245000203b4307883681db2084411851b022620d40768f7101bd044e28d8f2481db2084411824b0a3e1d546e4821519ee11746dd8f6b1a41000612182450a3610fc7c583ed00020924076866d06be2122076c51b1f160914121843f00020fb40768f1102262f7c51e835f842a3722089c51b048a090c21f851f00022cac06f837516d63b6c2f481c281db146c122824306be11f4330400184863e2c28d8245087e0d7c3b3847d01fe0fb406f80ed1f1a210441c868911b620fc7b3810f02260dcc1c48cf719b223cc1d185fb049a33ec2d9834104123de400081fd15b53e3606f8661049633dc7b5c0e51d2e326a076cd2119c203b41258bfc8ecf106c7c540ed9082236c41f8f6706e603b41c4466190a621445fe8c48887f198421f860f10951986307889a887f1174201843f111e11f677980db17bd11767b58123083d10fe59a8c4886bf1d843ab835f0c1e1db21afc7591f1a3dc412581f90a06138c3af83db18920d7c0868f2d052216b42e385f31bee10fc236876486bf1d7c1b983db0496140c20f83ed08fa17cc300853708ba37dc1e6875b064a0d7c3ae447d849619c429484ef08ce1d9a22ec75f06e60f6c28185b70be6180429b822f1bee0f340c382a9060611f43b2866108b93e363ac876b1e4b32fc788810d1e4928f644c8f7f111a312442445c984e2171c2e485ab0ca228f2624cc4917ad13de429885110ba208c27b87589f17146c28c85151ed6384c20f4f7f9efe1daa7c1c3a91051215642683a710a93d866cf8b9a91d7092c4754e07824e3d8470384951f061d92703c0df1066381c7598ce09f07037c6128ce1022a215a3e1c7c314ca0eac3d847c3874e0ebc3e14ddf8172020a617cc2f1bbd32fe65f8b2e9efb091442e4f6f822a210a7b3c83f01aa1d5a7b0c89d092a22827afce0711413d263ad8f2b909a04544334f11849619b2655c4cd09a613646554569893615a265dc4ef1975329e08a8ca695870f7c56148f387b623ca0dac4990369246e205891a977f38f45df4f01816a3d82779c3751edd3b6e0628f84878f14141e34ec787ba3b1a5ecc49b17b13aae2708ef29cab127472a4e9b848a0722724c0c305b527ae26e84e313d50bd617a86429bfb01146fe4331843a0a520d6c1ad1ecd0a36021828d06620b322b0c10b0a461582712c28b1c91381e3b4811510b51f861f082ad0752) (ReplayFast.packedGroup 6 0x53c45f45d982763a8a02ccf0d00b116e60cc832509190b7e16f89008aef1274355456989361254535453987c62182248cbab096a251211ec3b10ad10166431805910ca209411e886685231274406422d834e078c297405986c6016210cc3db10c901667228cb900b2298c5068a6114ce08b453588f7092a0f6c10c422d948e298c1ed87130a5e1234124832503c6249c53287b10f8604546054219989214b46f78ca68287078c283814318c6129202cc219197201645388a7507ba126c2488a79045a119c53b422d941e2924183849b07ba31243d9848d080629cc08a865f1d9e0a442ff822d1d8d1246507848d064a061c2978249092207e44dc449198922e7a02cc2191972016424885391e162a0a29cc2ad09360f8c63a8c6108ce2a62248c2ad09360f8c051852f091a092419284910a720ab424d8d97089223fc0a689c08a73061c30d85b50ca62092248ca11142e0dcc6cb86230b120e344cd80d50f4d0166540837307c6284c50a8a4b150214bc246824907da0c940c38491096e08bc2dd860f0b3a1ee402c8a88892312341f6852f049228541b98c49092214e411784210b760fe42c88998892307e44df432587fe30bc2474219864a2182051c48d0a5e141c21888e71eda3dec6e38c6306322e1423084910432007405185191e0514e62ec87090b720c0c117818707fd0c961928a8114e22a1424d8ef11892183c53f83a918410c9665c8c4907ba0c9424d85770c1629e453d83070a72164424683ed079a12d4528460b891a0fb424d8627091a0fb41ee8c49153e182c3078a8c8aef0c9424d83dd0aee32e462487e114f614442de862d14ee1234473852f1eda0fb41818249030e2f6c261822e8c5b312431647e18fc210c4473852f1b8e087c23047e1864a32e4156849b07ba312429685cd1cf6365c2598a9b0fc2183c54543258aee32e453a8373064a284e54a893f9d3a36d2192ca9706e60f74509832515261234473852f07da0c0c12483cd185a24fa192c3dd09da0c946584a139cde284a192c37307ba381432785f30c0237dc1928e9d079932c66248b071427183c5444577942a28645088a0f055a126c5098576994f32244db4c759d3a189a2b4c5691dad284e3078a1298c725f42464c6198922c5261bc2c7186e0e6a56eca7b15ba2a5a624c50310c930be21b8788981737fc20b4bdb8a0636ca5e5c2b9154d1b9e06a86e6967b05e459e4b9d89ce37125b1c5031e951f8624d87e095ff126c2118f0895b7108c7574ad783c632aa563cba31c992b0e7558209097a130c5b147758a1e2f2a2b8c5710ee92aae28c828094d300040e449ab80de01d4661497d86aa0a6211cc243047125ae6cd839a92b30de401242b5870a00d415a493d8082058247ec3e10ff923ce27f85051489063609981d5031901763658e3f00b9065e21c8197091d237e5348aab05522b1a44fc423029a111242acbdb09e518c6274863090730eb41d489588ec73b9c46f814b029a24f22fdc3e310c5017601480bb01ca01722e0c0bb016a331a0dcc49d03d6052c0dc441388262b2c24f89928827127424d896c81f317044c98499164503c674084d516990006121851b000203e420985fb01e221243b1888d169e034475085ab0b8e228c3b581151bf63cb4124852f11711d8e078837b01f23dfc07880f90486212420987630b623a823d1c4070a5e099c7824763800203e40788a57113216244518bd71ce2104c121884903f21414647836110fe126c23788aa86fb13bc17bc3f10a5108f63ad8b9d107503c63d187630002146c1218f7104aa17ec2098245024e037c42a883901e220fc3af83b5047a16ac75088fd029a11b4612423d822a171c1be82f681e3090c20985fb0a363dc43b187a310aa0004122812701be20e411e83a7022a016c74980d501e121563f88751173a1fe241cc839022a21541d580d519c121562388862907311c43ad47a38bf61d8c000851b1ee2104c12287a308e221923efc46d11251e8e441812701be1d8408a80d50f451d8e00082430826224428d8f710ec6210a3d1c3af19c11d8e4428e770ec631241d7847110cd17ee12288530a3609142fd8f7110a117ee00082450bf61e8c23888548f4703e47be45fb848a090c20988391d4e31222fcc5030a0a2682209c5f90002091428d847110463dc4416882b104a20a41b983a708da20bc56185fb0be616fc3098413106e14bc4b587548f0b11b441746a789be2bfa2fcc0f91069104e1ec83f108250bde41f8f2d111d05d6145840705cd03e60ba80f905ee3a842d986590bf2000435384f907721d8a353c17501f20bdc75085b30cb236742fcc17505ee03e400082450a3617e43c287a30d4e1f7a42cc75d09361d923efcea10b56171c43283d90fbe37ec3ad47df9d4216c42ce8249049621c423f83ed0fbe3d2420a47df876e1d6a3d1c0f902ea17e400082551cc60bdc4318ea10b661964789846911111e162fc817501f20004122897d1cc62134428851b0d4f1c4416080db169d17e60ba82f701f2000475085b30cb23c4c44f800108d2219a2e4c4dd1b490bde00082431086090c1228839048600040ba80f905ee0edc3ab42f790821f7c17b8f6f0ead0bde2e482490bf22fa410484eb0b620bdc42545f9896e13cc32b859d082a2d841f6847f1095117627689e8887f0ea45eb41758002)) (q (ReplayFast.packedGroup 6 0x127c6854d619db63a6a5d5cbab103534b61d683869a433c8c1fc4cfb9a1620da3c9c79313b908ee1228e4904ee114407e84d7047527c61248652938327041d989f0981719445b1864f0a02302c29b476d9bee226a2f3c76d106e314c44740ed8bce03b267bc51b039133ce281889a897712ec29b4c4789b608540084add83822d6c05381a6957303f4623496592ca126455c4945928a2b744b18df712ca125c4c24cef92aa0eb44b14c8d9b6e2d12511c3ad1bed251e24d849d1181250e27584ff1d4a294432788c91bea126c4604905928e288c4a148c99192127c4824c698596069220ac4f914aa195c4c5859d082a0454634875c8f1310dc3c483fe89fb13f473a818c8fb31f6418387c69907313c64181791919337e4cc8472862b0c54058455f8276157a568cefb15a108b6283814104591e6e3cd8d2c99b322641ee887e998f052c5994aff855a2bfa661c46f06dd32fe55f827c95bb258c24f84991bee2ae2564cac911391b8e3718adc8c53137c3144cb98c7e0a3c21d46218c4238ca4a2c4dd128a13cc577ca951c62194447f42198a7208624b7c96f15dd1e263c48e2308fd2c5608a88149623108c22c4b0d8a0a140c42041438286123257bc81107b6204a4b3c49b093a259a579c85d022a228a577cacd093e2652575c4ff0a062c424a6c49b093a2532542c4df162929b654f8a6d060e2a12565c3e913d92abe24f8878897312c425c4a3f95e62bbc2518af68e4b28fc522429d89b20a7218bc437161a0c5a292c4ff0a490b661a482d88dc72abc5658aea8db31c9437186d895970a941548aca955f0a9c1548aae8f8b12743e243df87be1d7a599c4df1dc90fee03e8958862f0c5c1fd497b8a062cca470cdad051e2382219c43308c11f4e1d682190fa5246648c89248f1b1e044bd83af0f191f4e68587d299633a2c1824ca7885e114264ac3e9067932461f28ddc956f324455b4c759eda3d542394c6d9b8a187a08fc0b7023d2afe0538124853b135c14e491992120c1c48c4ab7956e35da255c4df09552ade64a82ed1af5162e2c5818484331d7c1dc82188f4b1e944c4495d92ba2adc1ec8abe8d371a6c352496b87c20f7444847a58e460b0c1f48d671c6601044b587a5010d23fe47f8872861f04f41874c63907a0f744204c6190560f6c4144c2f8ff60f6c3fc48bf917e221a616c1f91da9110627a864f0ca21874220438d897e0e32610c98905861e940ac896a838f01ec03b81c691ff125c47f4a21892e288256bcad70a5d250e24b894298170f844484bfd904e0f7441541958486080c0ca8dae97eb0a7c353479b87620edc44247978f2e0ea43cd47138e2627fa48bc90716c6245a5eec27301ca06125edc0011add03de6e980f68f5b3a9c5fe87ac92570b9423948bd814e32ac0e047a1917a234c0a5892a8a7712643d04491893e0f8c152849082a714ec0a94bd99e3620925d7c05914f92eae24b880e928f288c4a34a97952e21d20cfc0b5033d06b605a81ac894b12c425246fd81961bf24d5c07113552b5e11b8ad6940f138c5034a278a02289a220c4df08812e7e0268e4a96ef13747b94017809e005a583c4ff175d18461ec86108f430f7c5834565848a3cd2002c5010009129628687a083af03a42b241d1817e07420b2c165094904d60eb8134963705f471d495f8a0a2f7241cc83912bd25ce1f18bd892af215c3b28115113920e64ab8839076625ca57dc2a715591f4e1d683b90fa52b8615482a714392b3e5218a5495930f64449477987660ee43bc4ab5912e0f7443e4a9987da0b8a54bc3d910ed284e5098888952b222c1f1887c94970914525812a95272bc41d48b1a8f972b843e548fd91fa1fda53dcab5110d15861a585608adb15b45674a6b94f61fe24aec3dd07c22bea061c0c3038925565358955092e2572535c499093e29aa546c0c503891aae27486aa9517224c1ee88788923124425dc4bb070d2a2652581c095032e8c0e04a7b87c61fda53cc36d06ba02c253acba3091d29ce4c583a912c5299e24b883294973bf40e24a49858e322c5cb4a4786ea0e5a50bcc9519ea039468f4a15965e19642df864f0b6e092c6368d611d75284e1f1887a8fbb125c1838f0e8f971f741d487ca941f126c7a64a0d940a23624cdc26713310e5e27484db0a260e5a4ccc35b06d602c24bcc2670161256e01f81c8927b09840584901838224f40e248ff96c6220a3c9c3b1075a1e4a29cc3ad0a7123de27583d907e225e2470cef3059a36b246ac0fd15911a4e2848692917f0f6c44947b989a22ddc75d47a789fe150a060c2430181189e31388648bf714e42fd8a60821b2d84124810d14151c4e14f8dac8e130d2c70e46e780b221c22dcc3b10dcd086610c88628aef01245aa40599e1a01622b4c4df1785050e0a1852e80b30164434860f064a182c2b4860b1892209443087f5093605345ee45699892266c50688e1093632ca192c3e91ee10a4643787090f4e15a41218291064a1ee22b4c0590a0e18c438985770b7215a2389c0590a0e18c4533849f092e256c2dc8a948e13016428388690f4e1c2438985768e13141c24d870910c11f8614f80d116a91e9e43488251f021fd2389c2470c611c260008630864b183c437884d10ce2fd460e414382860c92355c3751bb118b66cd83968c4f0f74430460b90ce0f8443045ff91aa) (ReplayFast.packedGroup 6 0x1a243c1478989362ff467d478389da20c23c0c4410fc2168a2b2c49b126e342c2b284408db3061c78f46d18f12123a220c4dd088212cc2588bc288530ecc214459f94ce273225cc2a70b3d10a624d8429054e12e2361cb29101d1a7e1538a768cfb2abc40b45c9893a126c49745a59516168e2e484b1097a2ea22b0c47f083609fa295c43d0a5515064b58a968a7313a4565437786ee2f2a1bec37b1c0d0b6e28087dc8597077c2b042618752150212fc2ed18610436722810c8257193c326829f140d0436086812b05b62204402849b1f01064624d888082570984086c37d05b6097c05c812b1d36061c0c8810d0596126c29c87f6821b3a9432b859d0c9e16dc2068d0b113a21644228893076e043432941918322095c5058ddb11d10b2e68582cb11f914e65af883c895f3be4454437d85b6097c46a84af0b461694274837d0a721fda2d2c4eb0eba16941d880d50b723a140a688e28b4b28745af89028b4712bc12f82db1d36235401b8ea50ca2091426e849b0b4613a41be8b6d0a722c1448b831d060e1fea2d1c49b0b033e045358d0a895f097c16d88d5017212bc274837d0a721ffa257cc25095e21122b2c2ad13c50b6e16d88368a7309140958e9b16da04fc01b8cb106210b6e12f82db0aca099429c4565848a04ac74d80370aca2db4762831105fe0c140bc87ee8acb24dc29ccaed104d0df62848c9085b702e4417425f8172159412f82db12de2ca47c088ce85b720dc12fc565017214e42c0825f16a20df4407849b0595097e1f28b5109d2168c4608b5f1bce0b6c12f45a396a21fb424d8b5104bd16062b285811d4a193c27f84ba8b0324bc24d825f117514e62b280b90a7216045a8825f0936203a2c0c3ef1d4a193c27f8df5100d159605c88ad0172205c27584ff155e2a2c528453994d6250a295c2ad054e2eba25dcbfd1be91056156844887df24d449b437d91fa250a16dc9ed12d10b2e6858f8104c9098605c88ac84bf3e04403422d928e232210ccd290f8a1e0a0f9c49b093e205a084c509021105561f183ad054a086205cc463012b07cc0aa80950172141c307846f0cfa3dc40e6851b07ae2d540688d13161a172452884ed138107ce0aa80b9012a141c084860f04be13c423781f300020b2c1128ca716aa07241308adc82ab055404a80b90a0e0424307825f045a2f3454b8a54845b137427c8c0b024e13c43e68f5f14aa08945d34155812a13e432b859d0172141c084860f04be055412f80b9012a141c084887d09320dd427384f1101e0004112826104590b2e09e85070212139c00083ef0382393c48e8caa82ab125c7af8a8f114104263df81cd05c102e608480b9012a11bc16583751ee219f4289851b07ae073457384510732034452d803f02aa342c11d85c9138905560e481f2821311f404a40b9812a097c278847d0172089458c40b9812a02e4165825f05b600045408ea50c9a367c23e84f1044a0424124815506fa342a1f7c001099e0e0e0e0807b03990b6e12f82cb012a11f416d8383152e0e0c27f8d0b082a262c1f88964870713fc4b58d0b082a262c24b849f07e2261216dc3ef1a1629345d540b9812a11f4165825f09e2114448e82c705760e0c5cb820119161c8411282db01710e0e7068ae4859710ac04a85090f7e292417042618486098c5638d988433137410c864f09e612c45dd42198be612ea04ac261012a13c423789b2812b08640008261012a0fac7a1422d845a070204ac25f04c2049c16582190002025454084f1044a037c16d8e4d04922c6467a8d1f0bbe30a42518f5e84c30864165809509e2097c112826105b700040e48077006e024c1c1845105b614e21c1c00115020e0c084426183fe2aa455c826114f10df61be8497110221ec251852a86fb228445b88af06fa225a29cc4e708a2010c4ac43839e62070216dc8bd05b5086610c8d2109e21e6c2378f070b46160210ccd2108de13742b28cef0f023c6410c85010a720e0c3688ef7096e13b41248ba10f261eac7368a2a8acb159426e84f915de16022d1ca730ac9160652a85030a02225a2b2c96312aa13e43278bab0be61264248887c8a732b9c31e838989ba13d45778a508707137427a8a510ca22a5429c88fe8503313c6418c7a84bf11bc722800684770ecc1dc87e4839b0b1c15d8476800f001c11d8f710a36073414081cd1ee2146c1c1423b88fa001a0f9c98b07662552003c1f3048a07040038d2109e226cc11d82451e6e0b2c2b28f3100222e7211dc2450392095c13d823b04f907ce690800719de1d9c68587d30bf502e65678e0101722eaa003c463000d05563e683471d522572003c00703e605540e68389050107ce003838902aa0e0c0e6cddb0b25055623e8006817324e44828499093e3c84483403184ae3cc2003c25f1a422354003824503820b2c2b28abf034d001e46a8d2105960694135816f01be10f46648c5d000e339c6768cf1006204bc0e680b903e616942d185811ce605545f58ec08bcf07fc55c425f8bce34842738451099e10bc46a825f048a07046ee8f31083a09f212fc5e704be037c228842d085e05bc1b6806b0096009434f86d91cb21b0a2f3c36d05b63a6c690825f15ce0a7c4a2825913fa13b4279864f0be6179a4fecc2915e22f444fe494589d62cbc32785f31289292615d8a489a4310ac69082e09acf))))) (q (q (q (ReplayFast.packedGroup 6 0x2628985090a160c8c0d4818d027e087c0ab844f037a3cc419e8eef060637941e580091cca0c4c0c7831103de0f0c1a480330fae377a10fc515099e114419b81c8831b14540e08515038a113c283832303520a0c71483cb1b760044189818f06120c7419f821f050e0c3460d83050bd612040c64283835238a41e58011031e0c241888283063a040405f83c3043e12041a281d5060913862708ac291ff27b46fc851c871b16241c64775817618e232ec3ed06861972168c0d50eea0b42460c4dd08de118c46089551d5923a648489d3029225b22a8c287064e0c342a88080917713b456d8f128cd701cc33543199a6e35a40d88cd2833710ac1fc8b751bd2066c05483650631066e5ba81ff174a10ac0cd88ba91c73d8c47189f7154a24ea471c92313ee264a470c51116f6294246fc9df1d411c262d585f30412130c6c4417183d605c20ecc24b15f204c46f88b290bda37040fa80bf020a07643844239849203020dac1ff047105c60a481b502e23c82469c4df09c626fa467cc77119334cc1778d348907125c24144098b26316420d8dcd156d0fee6d6876687ef27142688a1a86ab14241fd41bb917614bc237846316ce139c26c84d306aa0fdc7aa81bb08120e92460c4f51d4a2322204cdc308110d56237846316ce0d5446048c989da2a72460c4d9074922ee6f48a288ccf090c0cc86668e371c6c4d348af82b2055c01248598796383422840c38186282a407ca9b1546128c54f47e588c611bc5b347dd839e05e46ba46c38d86234c4d78149129d1f4e4ba890b13b51f36024877f808607222ffc77f0bfd1f2622a8b1a8f8b13ac52846d989821b6465242db87ba0b6a3d5c4e319251e861cf813a896b193c30084b48f3730ec18c4799802607220d0c0fd034102564c4809483ab013c099c13303aa32da3cbcba302ee029c54440c3848a030a3cac42f02ae1142061c0c315111e4e0ff89588f13109c513420b841611223c1c4df141d1e0627f850512951dfe0a6814b125908ae0a6822a8ee305346eb476f941a28140a589328da31b443b7814d0efd04e661d831e806307140e481390061192615489c687c7137c1f18afe859b192416683988e2712740a78b328d3f10f446f82ad0d3d05060a081c0862b07fc131812c810f021c64a419b891e066c18a83f88da3053c3b843c187823512361c43d0f411a2628487928cfb006401082cf1e89186e6eb88328c3301ec51e46078b4637f20cece21091e067401245a58f2e0ec41db89d884bf097c61e45a380463a622cac15d0219160624e8cc6831b16540c64565875a1f2225acdd5180111064c387fc881b061c24744058552288a1c4cb6f1ec2186a1b4c12b03e705143c8412b817204ac43c819183220e240f98369025602e4206844086d304ac05c8bdf01a216920f9c1f3025602e41b4840d080a110644e88930a0629541db8764880b10141c4812b017213c4357867d0002385c2b28e17027a028c66f4389817204ac4174369832202e4086850909d22db4000824703fe0d9c470430f80022db20c8c36903220c3c09580b9095d0da60c8812b017229ec1b48d0b16060e2409580b9115212d44564369832207ce09580b9092e22a20c8c1f303220c3e09580b914f6227444383a914aa140c449419183e602e40958a7b1a161abc44388ad02aa06441b4886883e702e4202830f03e6000405c810d025620bc44e8887075213e432785b71c2e21140fc8441115a14bc09e824915661b42187c405025602e4417867d0002385c1878565908a22b4220c9771be1101608680b90256215a1f7c001048d0a4656e81c883231234297840512f104ae0c8829102561604220412b8256125443e83ef02561b0a1f7c12b052206441f785650b033e0447e87808acb267413289cb0a0a29541db879487df0fbc0958291021a213c43b88810a5e092460e875c888304ac41343ef893a12541f74291852204ac307888085230644095829109d61c4c43e4291825611d4086882708822ca470b8290832304ac0c88f070aca209c43e8501092a1a9c52a8f810b460e1448145658aca06440958f0710ee220443983a909f2123432b83ed0c0d159623a81911e0e15920c8c5810322183c12c41918b0204ac0c88ef711010646095819110fa125434486a68b03064409586190a1e160449b46199a16125443e4191825606447188872832304ac30c81910d87385c220c6c3104d06460c884410d1320f441388730a0a168c1c28a5483230644187cbb5061d186623a85658256342c24e85651c2e203a2b2cd0b093a0fbe095810d05233a9432c85bf0c9e16ac427883d104e3aec7968df116be134405f8618825704ac786812b05220fbc5fe8b2907ba204c27483d714710fbe1f78a6a85230a443c4849b19f50a462b2849b1a163e0422082ad122104ae24d868905221e0c3cc83dd18c625ac48d8ab509ea27fc212812a8f331e0c148878989361e023c1c78307ba0f8c44147838522126c7c08441055a1fe225ac4b509ba102c49f873285231a2408680b9106626943c4879b17fa126c27884dd0d4e294452a82a7096a0a4430787830f5627941db87988f572a646da479b926e1a9c15688288d13126c3448f810f360f743fd479b89361a247c08441055a1e043fc479388622c2a344cbfd0f12126c26e88210a0a294428884b70b7a) (q (ReplayFast.packedGroup 6 0x3361b180cc81c3127c29640cd885614242738c8d08a23d545a2822906da0a6426d8b85037502ee0a2812a816f24f479f40b591c62ef2015c6d1005502ce08b8f408143139c6ee408b86e612d2040c4d5089a0e6a03fc2950749018e1f38e8c80bf00ec3cc405d93ae07e478e85e50f72092c25184a70b5a04040f68132807b092c2f6403788461602019c2f11b7e34c2015c78b0f3a05243bd402987ce04aa013cca90c35002e00582f90051002e0408c7f0016352c01382f11aa1009e03f803300162d546748d4b1aa20e143d9400b810200a4013800b0056190a005c02700523e14665834f001634540198323006e044c04080ec806f35e45ef85928053002c68a80290836009c0918033083a33a45a78f270cf200be12e8a788053002c68a80631a9e3534144803319d201fc0138dcf18fe00a46a880b305de332c7ac805f1db617842ac8d4b0aba0bac1c28323077a3bf40c8400b80c6353c0178d4b001600cc6748d51016a03341e486370ace1b2a017ce0d18fe00bc67f80791aa202ec02680631a9e002c1a1810500ea01fc01384110116072c3ba402f98fe02ec0198ce9009a018c6a7800b0686041403a807f07920174365857501420c2c2bc811903d2350a005c0631a9e002c1a28d54801735540708d49020635440318d4f00ea00cc67481df0016352c01b8ccb005e02dc01e819f01b3013406c403d9aa2354c01e81d118fd00f6174800b1a96009c01e40d99c363b0a01bc00b1db6352a005c0e11a92077c0818d5100c6353c03a803319d201fc1c280f518fe038c005812f1996047401b80631a9e0a1c0198ce9006a01fc15885d703ba0362097c3270aa9038e0318d4f00ea35440708d490206077c07a8c7f006633a4071811d199602dc19385731d9104761748e0a81c7018c6a780751aa203846a4810303be03d463f811d016e038a08ec0631a9e01d408181df01ea31fc143803319d20e1401a8e6b0baa09b415840f5809a0bc405d8e1b035903866a88d5300c6353c0198ce9004e0d445c28d4101c2352c01a8385050e03d463f804d05e202ec0d685470a9215641588327199601dc6aa866b020233fc49e80fe81eb35540708d53004e0d445c280631a9e35042408d4b006633a46a183cb1a4e04bc5be85570b2e332c08e80f5006f0c8c01b40e1833e354c6a880e103a30bbc1d18d4c81c300cc67480291aa6009c1a88b851a82354476185470aa63b6c0708cca81bb17bc0e885a080c7018c7ab8cca80c7020463f807f1aa2018c6a682ef1e02152c2ae85470ab2151471b803319d236dc6a58385050a311416e83bd056a0d2445d4063810231fc6a88063016b03f467f4063816a00cc67481d700c603746a540e38026332a045c03319d200a403f834d069e353c4658d4c805731fc0718d2700fe009c1b18d430a66355405e81d3005615342d38e5103e2332c0d4808a81c70bf401980270092113c1ae836301c60b241fa863f0c59038e19a836f07ca0b22031c03319d200bc03f80630646371a06ec2e906a62d9c019802706560dbc2318bdf059100ce0718033052636b40718d4b1aa2037463f82f104350a4e0718d4b1aa200cc205807f0a9615746d680dd18fe0bc41df80e3006636b45c7823786c604aa10dc07f043506b60168ec281c706b46a68d511c1a31fc1778e0d18fe3b6c665804700fe3c042a5855d046e0dec07142379aa200cc205807f077506b601983631b7e011c5e4419f9c1a31fa070c1ad1a85018e78080b50d1d00ce019802700c60cbc5ad4063846e018c1808c7e80c7332c0708d4b046e0be46a6828505d201fc78085451c6e0b646aa40339aa2018c0198cca80c7009c03180e118fe352c6a7807f033d072e0e580b0806700fc01980e284db0c8c1938037199508de6a880331b9226ca070c03301c1086e7808edd199500ce013821b0066190c7348b92806708dc1368d4f05d2352c143837b00fe1c443208ccb00660c9c15885d10ade38dc2a78f591e02353417d8c7e84db354410d8027069a0dbc11b82991b8e0e543208ccb1a9a0ba46a5807f060231fc6aa8f010692151471b8c44846f0bf410d802705ea35346a8804700fe19a47298d4f171a332c059806718fd086e0138bd317aa0c8c6d48337057a011c1c882c3199618c4000862b00ce03b6693807f18fe350c29980e7836203b2059c2ef05120d0462a8f0080ff009c03f8d15024a020463f8d5101d213dc67440818602020204fcbb70c0d01fe03f8c7f004e3544073806319d10206013806a80ff03ac6a840279aaa354404f8d4b1a86074c0648c7f009a0314665802700de032c68a80b305e23b0c2a2807f1aa60d2c08285c280ff02cc06480c51996032c68a809f1a9631fc01382f11d86086c2a5855b0a8e154c2a480eb009a350c05480a717a62f5407e8cff0202067c0d6808100fe04646098d4f1a820c8c0d4826d069225f45ca8d491a9a08dc1498eca84370c342a3409f9a86074c0648c7f009a0314665802700de032c68a80b317a62f541848d4d069235441778ec30a8a151c0e885c30aa635240828d53013e029410d87a117010c362a98d43013f027c69343098746032463f80cb1a2a35440758d4303a601340628ccb00de02cc6a984110696041431c428393ea390a13dc14919a1087e018827a83df04f4058418f97b2218a0c6cbbf0021) (ReplayFast.packedGroup 6 0x2b0437a41df975a087c75c8b5d012618c20eec3770c41075e2038e8883a31d4c58a880a839738342238b5483770aa416841b58a2218a42d984c8835b0354270419f89a2210a0c8cda310650626211871282df101c0f7416b88f2096a0b4c3e906ee1e94161862082ab0a0c4f04133829a083447d838d0b6104be271895f0a2205142de8d5f0381048e24a87c481e303c405c411f89360f84659411d876a0ebc44241078ff203543f74105847209c2080c3db0e010236391808c81f70eb424840f589be3c2a077c2e90f1903ae26e88e081c7001c43440d984062402067c4a313ad033612481b4818f20cc2808eea817f3d540c389f10a5d02de24d84e0814302ec589408d87d23082041c14d03d632bc2c5407b8f5a208a03ccb4d0171019e191819080ab140c52a401f87ce28e2003c363019a015405c844b000e183c05c814509ce20cc033815702b2007c0ff850b15522562033cab5116e206c6b3887c803f22dc7438846800f001c063841f07ae007a016cf311511007e307805500f2118c1b1801f10e62224441807b111d007e1b18055003e01e4231846f005a162432b8ea511661d9c702402d817205140168067054a21c4432886b00f70c1c76c848280cf0a1428084dd00a21a64440863b10ea21843fb887b09460dcc1d682d71c0a0aac176842717ae177c6d0864f0caa195c08586470b1a15fc2b580cf197605ac0b48535030a1d7405f80ee805b019c03d802d10ea288c430407b8ece1db2033c86b14462252016c497005a0554432402d860e00b202ac07908c611b42378363019a22c455d8055116a21fc437888d11320234152802d890618cc2c3802c80ab183c23688b8805b125c194401f805a11bc231807908da007c0038363018e139c1b681030e72112c00e8089083e146c5b3818d06f237cc02a833100ce285c797875080cf2cd40334055841e3b32016c07908c611b400f846f000e0d8c06380cd087a102c799807b0172113c77f8055005a327c6508c9d18be028419383ad0f8100b62e080831a4636346c78d8b1ae2361466a81050696074c178802d00de0362041c0a10fb638bc03a85c1009a361c66b8d911a4a364c0168327020a19740e98b9f010607ac08f405581c602dc2e080eb077201546c38cd71b22154407e8d0881d702dc03a804d01d6361c66b8d911a4a364c6b9802d050e0c9c082865d0566041a075c3b11e3229c41838a6081c7327c6508c9d18be0ee41d8832714c101ee03d80e3193e32846518a6d075e183c51f40e3816e29b402d8918816f348c0758d8a80f71f443de87c700f61df41528c9f1ae205fc6c2844f1a7902863da87bb060e1ec203cc0c7000e01e2046c8b511320c1c43f407b8fb21fa203cc3e5083d019e3b5886f075e223200fc3cb000e2164231846f020613541d24019889e0a744574007800e007c0508419019a0d8c046846d000e0064201801f09ce307c41a846311620db420080b1116a019c42481891039019e7168427090a18bc31a8def0ba616f442488b909a23a843298cbb028a03441248167169e31a40f3401f86c6033400c846308062b9c236808d1d2e007c2278dad02460d9c23680e3044a2fe200fc08d00320d8c0668ed308c611b41b38e970172040c1128c971afa35fc69b8d8102020bbc16f88e880330db4200836309ce106405b400786c6033476984e7003201dc052846f00ce001c000818d1b85001e066836308da100c23780070d360064573801f00f2118c0ad80b90e921d3c394874b0de21c3c27180f4800f029403d8a4b0032007c0ad80070d79023604680ad014a006400f8363019a139c236840308c6106407d80b702b602e207dc7490e9e128c3a5408d811a0474050c0c709ce0db41ae8363019a3b4c20c812f014202e407d827f183e3cec493821703cd03ee12e80fa825f139c267801110b22efc05b816e823b118c20c846d1162031c0668bb10239048625188b481db20cc2518a0081c7040c7078738811b10641ae836d06c6139c04680b7800223fc5c28a88811b11b420c835d06da0d8c2738a7901fa02dc74b808c816f07940f088ff047e0fba046c08d016e091c28e8bbf11fd02de0ff80b6818f0d8c20e80e308de031c066812f02423bf40cf8d6f04f203b4066812f08de038c06381211dfa067c0508e0f09ce307c79d8d6f04f2113c231813306ba0b9c20489550c4e342c4b083fb199d067e582818c826704bc2738c1f08de038c066846d1c5a383c0908efd018e113c231814506ba04cc39c818d0812189c50c895f138504be20d80e308de031c227846308da0334097819f1c1e1ce425681ad044a2ada0d6c46f189221bc31388c0833f139c0cf80e308de031c0978133031a196a099c35d019a0c6a097c19f026604ba0cfceff01c504ce0668f32825f139c071846f018e06340008dc4824711bc43785fb1181038e23680e282071ce46df8102823b22d425188b88233091c6b74103852e114207ac4a3084e13bc24b82db0a86289c124824b030e08fc51b40e381c6040c07a83630171040e13b827909ce0d8c1ae841d11fd03d623780e3024201ac23188b1019a139c0768363083a307c04980a104ea05bc07a80ff0a662e8c0808725101e319c3f5805b1f0d04066b48d3702fe325a07ac92512522334251831881db141c2738561083a09d2071c36d0245))) (q (q (ReplayFast.packedGroup 6 0x309c23041398a0e01c403a806f00e6101c07f8b8b1982340c0df8e0f182d010609e8e3901fe145c04984f509da1ac4283806d00e201d403780731982340c020833302c204e2096c1df0d2204b4049807100e623547528e450439077e096869101263a940ef82351c8a1bca0efc093025a3a940ef86911c8a1d1a11ac14d012604b475286911c8a1b3a0efc12d03be024a10fc4630d6108763798201846a1c1a0efc4631e261ac2096c12d0d21073e3778e5b0dfd071e318812a825b235409640f79bd203da0cfc4e704ae09042858c6d141504b6096868a832b1b4c30085ab0b3201c403a806f00e605140db82070a1e130c0bac3d30df504b632785b702e9023637b808d0df102b64198e5b0e05027e6d18b6511e1024e342809f01261a0c35d806f00e6001c23386ad0d62127472a814f0846391c2cd409f8d461aa435d80930d060f6428184670d6211b40c486ac8127004434280930d461aa434e80ad0ced024e096868501261a8c1ed869c81271aec049812d07ae12341f684e5013e28e4345409f80e201d472d809f0b7603442c88e2706e20f54351412d812601c403a848d07da04b430483d10d4504b609686bb09ca0f9451c8ede82eb396c342412d81261a1434e867701aa027c77b868a81271b0409686a902ea18142c180930d6e23c400386ac812704b404986a882eb05d435140938d4605d42c8809282eb01c403a88ef00221a72049c6bb0cee024c34886a309ca02c403880750b7616c42e58175048628e406080631c2e1a141f282490d321f3c0a2869d04e21ab47718b90825b024c03880750d221b043518b3b0c1216fc2de817503fe065435b812d049237ec33b41958d4601d41ec86bb00e6398423686ac82eb024c03880730d1608cc34841718b06395a058ce09171102b606a83ab166d027e5a58e5a8127088c35d4089905a3e0446340559652022424e8a5300aa20aa044c3c7165220b203fc4e91366305203bc25d016101967988cbf034d00461ba80770022019426785e9072d019600884e9010a012602483750bb101262f48b54808702140b880110086011e024804516a9010e1ba84e900860214322801080870044021804700220dd428980850076024c0328f75042630cc1cd40658086133c2304047899e02a40328093042e1182021c51306ea0b941ca80010e4e0dd42678077008e0e5a008c01100860dd47088011008615ec042807700fa00041ba84e90a260f945cb80ad1e1a0654044843b1b7201fa044cdb905c5010e042807700fa00041ba84e9169e08fc5aa8a470a260b040e386ab0111004604f808500c200041ba80430a260e6c0e480111c162b92008c1a904d607040e48ec51c160a3418282ff01260c4400887dd039e09dc7458e7f1bc1010e00081c702ea01dc3558001013e010c0e44175810a05c60308472828313a465c8b96815b0504148409f800205c2042c07702ea2e5c0cf8001038e10b423b8ef3015a085403081c9010a049404f419f80ee05d45cb80ad085a01841128be1115d02b603b8175172e10bc1ba8b0f00c201f400080ad0af62d5c15f8b6b05363afc06d844b0f2e00fc1488c3f033d02b603b8175172e10b42178375161e018403e800104020f941f4829b014a00940e688af1502017c056803f03be067a056c17504020f941f480a5039a2d52052c0a5015a0dba100cbdb02eb144c267800900ee01f41ba8a47072a2f940088c571c79018603b807d06ea13a403081750586080426784fb17ca311a100c17500c201dc0008b97089a0e0a0bacf7100c201dc03e800106ea13a42898393172e0a3c044846b0f9a0b32044c43b0abe0502030c07700fa00041ba8711154e2d5428984fb172e30e40308291042a179a03bc08900ee135c3d480db16a9027e5058224811301dc10081ff09a601f4000837509d236a45aa809f052101de0ba8201043a01dc01284d3039a168c15c81ff00fa000445e8088843b00040ba8201170607220bac0010f990586100802505ca0874219407d82ea01f42bb807d14d2010e0218b5480fb087c100807d09ae33341fc407d843e0804000807d038e310a03ec21f09ae01f40b0423f856e2d520b0c21f0402142411f81cd02c108fe10f8201188508e6103882e843f05d42848b97086e10ac21c800116aa3a8c0e3877f0049067e0958127044a04640058d191a1e31bc68e8cc502f60c9c484417580020dd427487270a1238646fe817192b6036a0b7cf7f19b90466579876a8193067c416402383c200740b8816f0a0e03140648e45004503262278a68804714bc13181cd0a0e0fac08c401d88c604f400e81771c2a329a00ec52f02e20074237802302de032410a850709ce12341cf84db156e112c29987f48047141c27384d909ae198c297401d82e205bc231840708de141c273817505ce1f94011801d085a0a54228815b00022a341fc8ad683c31e8c0b8ce450f7e1ae4352821f0472118c39181710e161c340f08c2d0dd905c6560821f0472118c391846f0d0e1a3403b823f110a1cb4363871709da05c41d988550db6096e0a28a68847f07e41b98bed0d6508e623686bc843f02942038cc28437144464785b303f2083447681491291080e0158c2518ba052c08341f1873a0af47a341ef97c6365a0f4c77f059d079e3aa88df0ead011e61c80470049079612a8b3283c3) (ReplayFast.packedGroup 6 0x3820cac02302ea13d42768ea502ee008c0b9817501e20514110801109ea12c475284dd08ca29bc4e28981004a03844b0417788de2a720bac173002213e427a84ed1d4a05d41d9817708d2265c02a8b2082ef21a402a896082eb2c5c02a898e82e713e427a84ed1d4a13c44f984691525008e27c84f509da04f4011817302ea22141d6805908d21cfc4cc4175804604f427c84f509da3a941d483b3175e11a4396899882e70044011850706ea057c283852f04c6091c0e3415f89d204ec776815f073100966f78651004903ae07584b1097a39f206eca3907ae375c333886c8007000c06e416f800607620b0c0030595005e001801682a7000c29a413f8006158a09cc003061504b60018ec881ff000c73540bb80063872058c825016205343fa40b188fa02c44dc823d06c626da058c0b11d4a193c0c78d94816310f402c8a7d0ece035457140af94722032056c92d07ee3a1c4a040a183a201544ab409f8cfe05da04dc82d0c96210a04cc5dd01270a9c3244053893a32a2019c2230126147c042843d08ce014c4d6893302ba1dbc54388d90c4a07ac2c780330309014e050851f010a0ba423380930ede014c04d849d16de18942d9820703ee0264268843d02ba088c307809f015a07ac4648082815b1ddc1da89128143024c3b78053013612745b786250b66134421e815d044634d404f81eb0ff5027e7868a028137147c049809b118a1dbc21e815d010a0ba43c3805b037631f40e589708137147c0428787076a183c4bf40998a0e13940eb405388ce27a411180930a3e021421e8a591306053c0ae8915010607ac019c0531a6a00cc46740938d4a024c04bce910a0e139429781e300020ce40e240938c1e0044283800107d63a32048c3af0375021644d8085011b21942388898810b3c34042808d137601645088a630172001c0fc814514fe081c1f085a912be16d424b80bf15050236046809108de279a048c08d012211bc5184091817613442d9865901221ccc27a4091811a07e469783b708de1f52046c08d13420da450f408d811a2ed44cd852e811b14140468adf014102364e4849b011a246c5fe8a50811b272424d826514a211a422e4085810a0d8402c408588de219203ac00d00b101ce27a864f0b561344420407181aa1c22037c115110901b60038ad08083089406f8127023205ba007c3f3094e2af2001c093001e193c27a84ed0d62118c0018093001e193c09684f509663a94037806d0e8e06e436740038126003c32784f91d4a000c02086eb0c1e1b7c1db867a80830104036c093001e193c27a84ed0d62183c03a846900b10106049800f0c9e13d427686b109f23a940088731075a397a001c093001e193c27a84ed0d6213e4752800300e201cc03680850de6010405c81450f9e0802042c093001e193c27a84ed0d621194049800f0c9e023427c80850c1e1c541d48718811b183c03ac093001e193c27c84f509da1de4358406d8126003c32784f509da1ac475286eb0c1e119436f8d9d0da9009678b8206801f1a1404c85b70b32000c049806f00e6396c00780250da639540e7842b032a01e2012c025001e02642db800300ea051403681cf05860b82036c099001e009403a85b71cb601b203ac3230b6e396c049837b0c0216ac0388075041a081c06884c1098612dc04681cf1b56143c0ba4025801e16dc72d809900061bdc012807d0da501b60a686c4804b16dc2cc8003012601bc0398e550122073c0a2842b00f1003e30085ab0b3201c403a806f00e602b4012806d028a081c261800f012206dc04f871e801f01c403a86d7001e1b72036c097004b16ac0968025028a081c26180ad0b3201bc039806d01361b72036c6010b3201c403a806f00e60f4c28781b70d05009604c8003015a009416282e10b3201bc03986ad1caa1a0a012c09906ee01b4012800300da10e40ce40ad8022026604c869c813f143c1e9409b836607ac364409980ea01c430088ef0d45025e0958092812301bc0398bf08007000c35b400f87ba0f4a001c00f0006024c05d809e801f000c049807100ea003c478862f0c6619442e685911d4a13d4606829f1b520244307873111de246a048c07500e60954730400f8006024c04880550dca003c0498003012201543728741012e13e4327860100e201d44778736812f024c1d4800e8123024c048864f1d4a183c3a640918c0216dc1f38003012601c403a8833015a2ca43728737147223bc274872e801f004439740038d6e000c049800f0c5e194475284f50e8e13b410f404181261194110871d075a1cc2007c0930006003c3588041084212cc26084f50c9e16dc3008463025a01c403a80730e8e3c7c37f873511de247439540418126000c00786b100ea01cc243849908c61d1c3708e79016204b4038807500e616dc30082330dfe090c39a88ef16761cac5b6873c801f01d403984890d81000e001800d800e008a001c0030c9e16dc78681ce80073c3400180ff00e201d403780731982178c681400381fe04fc020809309ea13b4358800f034610d40018de508c1000e0d4800d00060264038807519fa34040b98d050b0a05e40a9400f812613d427686b10122026c04b809900e201d4057826708fe058467e8d051a0205e400783a31a0d010604984f509da1ac40208139027e3cec71c81bd015e03fc4d581619bca)) (q (ReplayFast.packedGroup 6 0x390c31285b31e4220ec02c846d10d2390c31285b3029608341eb8f15109a020c6e580e50eb502b6236886880b321bc02c80ad01f6038c26e8c490046193c058853681f7209443780fb025e21a207dc007015b040412a801100b202b4434810104aa21bc011864f0b562094305880d0f4a034407d820c820321bc02c810109ba3124011864f0a6e21b424c880c820302b400c8868815b016443784dd1892008c32880ad0a5a02c624a886c815b055c4374059820221a443784dd1892008c3288107015a02c40ac852d093601641b1886080b321a402c880d10de1a54412884d02de20ec06080151d6105be275816e82b321bc4348157904a04be49a87f48163040437340ad82020164438886f020221a40588867015a01f4437810110d202c43db818f11ee1fd44f789ba815b21bc080805910d2041c46a80230c9e16ac05640b181621d6a056c5ff0159041e011864f10d232bc412410182022094054800710de008c32785ab0fea38ac261842b10e2219425a88668203006440640fb82921fd2063c60f01f6031c12a81010a02041c56c88328203183c07d843d018e008c32785ab04aa137429b84950ada20cc400814d1912081c42381f704c62ae207dc00d0c1e221c44e882f184a3d3a063c4f10152031c2978bb5133611ca063c00d0c1e095426e80fb0046193c06388a90d5e140429b87a31df1031e07d80230c9e183c12a84dd018e03ec080860f04aa222c3b887f8820303ec011864f0be618742348059080a2e6444b40fb8c1e11a402c856504aa008c327861d0be603ec080812f055210141c384bf13a21112097c60f0cca09544428429027a3a4443941018c1e20b441480230c9e187433282a904c212fc222813d028a3a4409540fb910e20bc011864f0c0216dc332843108d2016407d8817062a123c4738845030e0c0c329824908fe0fb4080889281f7008c32785f301f61e8c43c412189ba14dc083c50d0a0203ac41940f595ee318459488be819f31842fc8536817f137429b80eb0bf102ae2118427164502a600c80f4813f041c3a84095893238ac419405d9a1a0fa404a82c303b9013e2b880c8808314f40f4402d908e1264404402190661264403401d8496000409740198012001c0cf8040801302a4003803108da0074004804102ae05640a2846300420064181802d116220d42638a4309c6013c2d785b30b06144402e809f15aa125c593409f916a120c0678a4e80bb290452284831449013e27184d1148229145128483092e05c2016c303028a038432785ab0c020324016820709a2130c25b80731802212a016c4dd14860994419882100ba14da010c02101561c8404f8269005a137405f81f71e7d00b645887050e9e1d2c37880cf0e1d00660548007006211b400e80090082051423181a900220954741802d03ee006416980bf117222c47418255148620d410385af0b6615fc28881950242013a05fca4301c2193c2d58537040e20cc410805d892e21ec4ea89a9007b128c01e404f89de115c22d8427009e20cc52f805d148100b623180090082055c00087970152007423680311e7e3ba401640a98082142c0d1401d8f9e01042278007003a11b40188041028a11bc05480bf1092217445c8f1d030e31d205fc46d106a02a601880a908c601040ab844b02b2051423780bf1042060c4d389b5076623dc4d64183904a0ecc41b866d105502fe070864f0b56139c10381f706a902a623680310082112c0a28463000e20b442180c90b5216cc2da8659017e03840fc8a5d163e103478f4009815200241218c0303050026054800909ce37ac5a24183808202a42258493091d02a6020844f000e00740ce8007006201040a281af0012112c0ab815908c6139c000801104aa0094054818303ee1c9c4ac41838046193c2db85ab040e20cc0c189b1094611ec78f89a2835f002402081a38896055c0ac84e70345067600480410896055c0ac84e7033a068e5548792833b11b40ce8834833f113c00e419d88da2124236803110ba11b4020814508c622c42278007033a2c74067801d163d033e27780ce833b11b4020814509a216a46cf84631162001c0f088b9116a27ec44c4041808200242738001067229a2020c0b908da00c400380110081065648484971249060e55e882d07e226b401e89a08153008c32785ab106e0196268884a806311bc0cf8245000e060c3ca80650cd200c4054834d15122d140d3403188de001c2c98031175901960c18795033e091400384e7001237ac19c8b4500ca0712018c46f048a001c273859306de282c0628e3d041e00c43cd8b448307113c6b04177848a139c0958e9b00120ce20bac1af030505ce281866e82c70f5c7468aba80a7053c02940f5968a37a43df8f550a5e38d40f18e90804b008c32784dd0a6e342c6794023804a13d407a863d004a008c27c8ea508d219943b384e906ea2f7c7798e190d1103d6011836302e605d40128ea50046001c27c816304b205dc5378aa101ea2eba0bbc3ad15622bd4295861482c7001c0088dad02c604aa0bac0250046001c27c8ea510d20ee43f3417388d20094070c63d09e9009630780238046391427c8ea5004a08ec3ad83b7152100960ba84f509da3a94174846902ed008e27c84f509623a9426e802302e600440ba822101e205140ca83b3105a263c5628347004a) (ReplayFast.packedGroup 6 0x44e786810b848e040204dc09b123e20b2083c3e701b904161ed860c8017002c6f5410180161f8a07dc00b1b7903de005814281e3002c33140ef8016369a073c00b13d90396005816481c7002c51c40dd80163772066c00b0275032e005851c817b002c26d40b5907e035441040af8c9e16ac027408d91861f4a043c00b0422136a042ca29168901d604587f880e30ecc47b406789ba27342cf8b6280c70ed4002406185520012019c0330ec1017632c85bf0c9e16dc7968ebb178a3c7a019c05d00c600ca02ec82b00c2017400280670af604ac0f9887480cf002c030805d010a2d44409803308161ccc4418e6d0b720f5c51c88da80c3023402ec05d0066102c41588990e660ee4279864f0be60184038888317d2130c1c582a900c7001c449406188fa00ca02ec46d112600cc41587fb08fa220c1d78060806720ac03a805d08da224c3fd814d1122019c3b081150066226c27f80630c061eac1068841092a12742d58897010e204a031c89100ce1d8408a805d0ff611b44498033113613fc031812701a201c42388005076a016c08f8c7103e221d2043c5c7020900ce019805c80eb0f5c7b8825480cf018c429405d80c6214c4488899105601740338255110639b43b0406791260154008881280bb019c420805d0856247402e882b04aa220c03a8019102501d6005842b08de0014054889b18d6195c2ce83b30cb216fc0598bd101ae034c350864f0be616ac28481ff02da136c1b887fb070e38ac13989e1054207ec088824d02a5017603389eb0046193c03a8841003203dc0068ae700ba14dc44b8499102501fe00c816880bb09542a082c30f4a021c022805c80eb019c420882b1e1a01fc287807480ff2b9c011864f13d614dc4498495112d019e4158067028a01fa056c5b30cb2008a033c06700ff13442d9865900462262033c89900ce28cc21e80f108de118c12a80c7000a038444d83b302da19641258131081e28542ef85bf0d4222541378111022e128c0e984a1027d007e005801e80e71efc03f4063815a20ac46a82231132391444d84eb00c601ca056c82b11aa088c44c8e45113613ac039814502ee28ca03fc42b06ea0fa461b869280eb224c7c0844080e303544414063902605243fd4061829a06ea019c0330fbd01660a58f3c80932c945668da315a50106005812b0a160122005c00b0602002c223804116f21464102800a80830f3c005c071042a2d1c5fb804100e2016417480611832018c005407180820d9c02c84cd09ca3cfc28c827d00820dac092406386921f22030c063042a304202cc519008211a45d1807103820d9c10b8c1500b20182031c2f9008301041d1806300ea0d8c03f406380c613a427289b280eb02d4031cb5300820e8c00284e709d201d4031407f800a139c27480638592018a03ac4e709d2145c33e804106c61e8c6dc4041899601041d2406384be0bc41778c2a808301040578f89000a018c06684e709d201d42058363059202b4178818b00fe2dfa056c0bd009a31440e9834b042a308c085852307fa04e203ac041019a3e2403180af069e01d427384e5125501d627284e905ce114c4d980bd009a31440b08215184501067c48005019a139c28c84e9180a0bbc0568bff05920a2c0898bb906c6010403a40af989a30247c48005019a139c27482f105de30d462082c9066e0d3c089845f06460d8c5b88bc7015e038a03fc4e901bd018e7c480630a2e139420f807e80c7033406e8bf709ce13a460a80cb000a0bc41778c0f18220b241a7811306460d8c031845f177a14cc071c11d01cd032e06583670251037606e83670c3e2aaa06ec4e709ca13a4002807f06c60b2460a82f1181d03365a980b59686146427284e903162cc476e8b8f165a072459c81b1131a03bc1b38004815f02bc05a8b3902fa2eca05ac17f167902be5a18bb902f62f3a038c4e70a3204dc03840ad96860bc45fd4075800a13a42b289bc80e324040ae4063981e0cdc5b4406189ce13940ae80b480b3139c27480158f960154129400580b2119c4358c49015e03ec0d4806109de018c1358015084e128c03889bb01ca21a44698495000a2bf432f85250f4e0f14262810b026901c600a80af0fea03943b88868802b0054436406380c213bc00a80fb015e0164236886911a6108c03880751066125451380630f4e061c066407580b21fd423688690ee221b2038c061002a128c43640638e361e9a030c059015a01d44e284e3002a2a840578c49092a01842984015802a038a030c57d1dea1fd200ac06300c20054426406180c22134031c22300b1018602c846d10d2142407d80af189220943fa80611966000424d806310c10186412826b00b211b4434814d00c20c943ad812701be063c7958cda80c301642368869015e3124659849b01f629940308a610eb61f0c08a80710c26105a00ac015000203ea00ac05908da21a421184ef01f601d4057805908da21a40a28c491666126c469850909ca209443080dd00c614e441d886310ca005412581f906e62c1a07dc7f501ca21a407d892d015e312401b40fb80b211b40578c4910d2062440640e588da0162071c07510e102be05788248163143c5cd8389189619cc0bc85d3162102be057883b00b211b443481f90fea143c77a814d16e502be05883d700b2139405740b1904a016423688690fea)))) (q (q (ReplayFast.packedGroup 6 0xc40144009812600a4012802d00120082016c0930052009401a80750012008c32785ab005a3c8440d84631016207c01e8818806b00940338029012601d403f80190a1e008c32c85bf0cae16743268d9f0c9e17cc2d5846f000a00cc1d68a2317ae00d415084630042034c0408499012a216c35a88b7114207ec05989e102da093412781528103206c40f881513f6206203fc02900320094040807f10221264445408183fe00a400c850b004a008c32785ab017224e44b18145041a03445cb842f0102146c0d0402580ce00a401280b9028a150401181210c9d009604980250052019c03f825480cf001c0144049903620cc7908846805300540148093115a15b46858a8b06c62b22014c093005200544564029805200544544029813200a411b814501260d8c752864f0c3a00545458049017d00a604c8ea50ca20054071801f07ae00a4019814500ce3be407540a1802a227204cc015113a3a943268d9f0ca2005404c80a1108a090c0ff803302d635b2050cea50c9e16ac00a882f1d4200446124099802a2b246854049802a167c0248e87144228ea049c00d018e141c049836302560c3c0ae4093801a3c3404980230c9e16ac0638011009d024e06380110046194426e803302e600340638e4512d20fa40894075812600344028093003200cc04c8075014202bc1d980050af61fe2057c8f700e9028603a809309d613fc74a8303168a200429d87ec813301d420588fd0fda359c3fb408b811600ca03ac075012700543ff4075800e1ff202ac3eb0195005605080750046193c30e8093028a368c2d580550132271c55684d1002a287204cc4a50046193c02a84dd09361e4409840758046193c30e8093028a031c02a812f00ea02bc4ea40758046193c03a8093028a18746d180b5025e033c2db8055015e20cc00a899d0db211141b38098802b199c00a40af8046193c30e8145025e368c00a85ab00aa1344103887d107a07dc05740cf80aa213a05ac0230c9e1874049814500ea0154067812f109e015404981450046193c30e80cf025e031c44084eb00aa024c0a280230c9e1874067812f1b46005432c85bf0cae16742d580b5104e081c3cf8d9510fa1a5c43b81fd03f60abc151838501823d44059824910f607d42f68271001e074c0888152816b209c011864f0b5602d2067c0230c9e024c0a284a500aa22143c1887281270154095407580aa0434011864f0b56015421e814500ea024c24d8128812701544e388d509a2287203ac14500aa008c3278075000a024c15688d5104e008c32785ab00aa02d6268883c812718743cf84450892108c24d8469139d01d600a82450046193c2f985ab0c3a0154086814500ea039c46a83d70126111405a84bf1a59024e04984d115c102d630e879f0892126c4e340758046193c30e805503221e7c154861d1b462bec3cf4055802a1374011864f0be60d84002807500aa142c12180b50142031c07785650066101406784951115033e6038ee10a6d02d600a805507ae038a02ac0a10046193c2d58055016a13440a685f306c200140198405018e2444011864f00aa02d42d580cf09a2053403a8a3502462002067c0550046193c2d580b509a205340508c2e816b005400880230c9e17cc1b080050066101403a8a35018e28b4517849511b61f12057c0fd169101d600a801100e90286008801480eb0d8c12a8361000a031c23a80550046193c30085f30b56005421e84f108e6239c218830300661014442888f0142053403a40a1910a081c26181f707a63004079806516922bd2044c0b50ead017673b888480ab0174019801500aa01f4063882d106e3e0c47b405d80ba0154284801507ce03bc07183ee80bb01542848015020e20b41228539006601742d288f680bb20b472280230c9e17cc4f18661087d015602e8833092a008c3288055006501764198495002a0f9c07180230c9e137400880ce80ab13740b9882c80833a7c0194015802a10f4020805506c61652020c43d1c3e201c00a88d50046193c2d584d110110056020840b00aa201c020805d0046193c05085050f06022400a824707d20404205805510161a040b7881e81430054020840b00aa202202ec0410816015400a88090082102c02a80c7103e01042058055002a008c32784dd018e1e0412a8537092a201c011864f0b560104205805503f213445af805d1015010600a8041048e02841f380af087a039c2b640af802a008c3268d9f0c9e02bc07a814f0c1e13743c085370b6e00cc40481f91016207c1e0823081eb02841f38015048e008c327861d01ea3034073883281eb0054011864f09ba0a7c6d680ce815f028400a82470046193c2db85ab0c3a368c22184c1040e20cc07d882110461b6441b40a180461944044849b09ba04da044c12b028a1294011864f0b56187400a80890886130410384bb125d022624e8f5d0b91010621e8015015e008a00ac0f500aa0054020850f011101061ec8032802b10f407a8055023e00cc05080230cae1674786813516c200541d980050af6010209ac953026a1e3a08fc0f5023d04d61db8b0881eb3c3423e843d026a03d424e88110ea639b4403413796c600ca09ac0f5004904c649b8536825f126c20a4129818e00cc011865109ba2d8c0128a7b126e0f6c49a8902823f015440a411d8ee620d208bc22b110d) (q (ReplayFast.packedGroup 6 0x2c033807300e200d424f806316ee2e1a048c46f00fb00441ba8f710a260f5c1f2803307d2140c03e822309f6057c0938091001611c40e5809701260254416857112ce32a2049c94d0d86024a04bc7550da20864654409589be140c03181151a2231c43b1805b07e208b45f740938a062ccc210808681233dc403e84710396144c1ba801102be13ec11183e5042e049c4ab8b010ffd01f67b883e90022024c067802500ce053c019850307ae1eac3f0807c81173d842d44085893a034a03fcded0446022a03ec4df036901e6067814d00490016179800480ef0b54002406d85da0012032c2ef0009015e02b800480bb0bc4002405b80b6001202ac3af0009010e1d380048063138c05f402f805e11f403f402f812a0d8c03f402d801600d2006c2a70009002e016852f04c6002c722810a8017010c016800d07ae002c238800f0062033a013c4d10081002e28d8507005e18c401980050a5e0d7c021802d001a009c307800a805f14bc30783eb0a0e009c021800d005e135c2ed814116a900be1ba850701e1002e05a80cf0156002c0174043805a04f45da8f0d1d2203da01ec49d00cd00b60218019007a00b2021c60f0a0e00440008054807b00643078507002200047468be7012e0faa018c0b31bad00b6013836108e5009e23180270a5e00b423380090146009c231802d08ce00c4246860f08d239a406280cf001e096c6eb40318c1e01f2016c0270c1e00b43908bb5006100b6234803d004e1234307802d0cd23d6a016c4670166009c049815d0a5e31e400280cf005a016c063402d84c600b201ec2150a5d00b60168023097200f2018c467001e033c0428dd6804f119c23180cf06b214bc1b28b851eda003c21285010c1e04f47488079176e019430c803300ba0f642c040098022090c01381c104c600c401380090086006405780cf01c2033c7b680b5084605140f24043828a00c40078019019e01cc4b9801480630d840188019019d00c60028033004e0024018800f1eda02d42118043002a385c0a284450c4616245e0807080870aa400a402f887a3a0c28182550a5a15a42fa82a9005e2212018c009002a095425540278332003c2808009004e00140188019019e02b4212807d00e60a9c2b440318012009c0028199006601fc00785010032035c0678e5d092a14b42fa8071005f033c5e08014804f0d8423480b50332006472e80cf030e002403e8263001e12542808075004e1e240a680b88013001c00f80cf015200cc0178199001100be07180071b62090c06c40098a0600240368026804300841b18021008601dc01880a1059200bc50580c3083a037404e8312805f00845f0802e8043010c03b80050062033c12280c71366017c19080cb0116037c632805b0046008404882a9028a33e474d833b0591010e03b804281c3126c039407786ce0d6c1b58be100ee049450540d78032003c06783e90e2201fc5fa40d3800e033a004c0090239026e004809a819f002445540ab801202aa064c00902c501b6004806c818f00243b540bf8012086a05ec009023102e600480ec816b002445840b38012238a057c00915d502b60048ad08153002466c40a180121b8a04cc00911e502560048aba81270024209408b80123dfa042c0090e8902060048ebc80ff002452b407d8012131a03cc0090e8501d6004880280e7002443f40718012228a033c0091039019600486cc80bb0024374404f80122522024c00910b901060048848807b00244764035801222e2016c009121100a600488cc804b002441a402380122372010c009121d0056004888c801f002445a400b8012003407c4009801e002c0108009002a008c03e864f0b5600940958145184a0832012c009001601f400a8c250046193c2f9807d0002142400a80ef00661f2c5eb888680430054417800f8032002e00a800b105e11bc00580090152001c4168837006601c4002400b80ea003c00580210292005461280ad041900860078015102d002e007815d025615ec278800b08e5003e0108075001e0524004842b0152001c011864f0b56081c06484c3006612d40324021800e0024054800f004210ac2378033000a24742b2825500ea0524011864f0b56081c0fd81fd096e130410686590b7e195c2ce86550afe16342f9800b004a217c45986bf111e22940f589e104e6035c51180b3030206140ed81110542054c1768b4108ad009603a81490046193c2d582070986083400484b500b900860cd8008801f0084007800911aa0c5c039800f1c8a002401180070856207c40a808b1021003e0038021001210ac23780a9001e01e47078072801f13c412a88391022002c07086570b3a0c8c0048475002a207c40c880b0d022054685800f01660104290824d049e04b2010c12b0012383c042400b804a0d8c012800911ce0084284800100150086004803300423db40ff81f709b2008c32785ab08c601d402780e508d214bc00283b311ee00544ca8e2b13f1009601081f70046193c2d58463025600540a2823880430024010843108c614245cb80bd06e200941b180a0804b00242188033018e008c2318015096a22b2010c0090a1210c405e80090862239c1148298801300a42318033004619346cf8067012601d401080810012008c32785ab0ca21374024849902e603240a4882c8013235400440218012) (ReplayFast.packedGroup 6 0x114c65a815d1d2e004e038807c801b00340118026801b004408b4003802a000400484530006001c015815d001a32d469f400d88aa01c469540038012000c74b805b08a632d4012400380123a5c2298cb5004a015c000800702ba128c00180430019000e0268001000e057425384a90a46000c69f804b049e03fc7478d7500e2356a001c04d08aa01c46ae80491a8e000c68b400d88a6360c69c84551ad6355c39d8ba31ac500060048453196a129c251800900023a5c0098015001a016c00d8025994211540388c8480370154037805b000e06a400d80111051006e029814d00e50036251800900023a5c0098015035201c400680550036009422a84fd004e237c07480431931009e00888d6804b0094074805d00ca33ac7b28d58804b010c640401b8a3e0044012400d8012000425484a700e2003422a80511d2e004c00a81a9190a015c6a380bb04a2010c6ab400d800212a425384a300123a5c0098015035232840268057003600346ad401b80da360c6b982510175003611381a90a3e13f46b281931ae602ec128803f1b05000600480070002199c4224001803600540048a09091e004c284851f00220004013800d0062017c1eb8047073e00a4468899f00b601541d0401b8012004c00a845300360ffc5d1819900220004013805f07ae010c018802911a2267c02d8055190a0e8422a83a3194100c6030883e805300a402a8c530bee15f444f87f08053108c472808911f5006e0cb848b0035004e00986670ead004e0cb80130037001c00089008027061c3aa82270ea2001c009824b1e3a079c62d80111849004e00380750079002600a84a31002001c00984a31066002401484230036013c018853f01aa01ba014c15d1066004403d401b80b620cc041881a8027128c3b4400989461da425188010012010c25180288013004c251800900b601c403f400989fe00d400488ea802701a403580130076006c05381c319ee038c0d3407f8102115403f8c848103010c251845300fe0e846508357002237cc75a8c6480ff004402a84a3111500a60088e970052222a03ecc7308aa31ea03dc05b15d2264402a80d50292339c2238c7c80eb108c0a684d10b5e15f403a844480a71ee478e8f3902ea07b408781d48013001c49088330ea2038c1eb801100122434483806100aa06b400f80528053016c01440798a1e0e041bf81ef041101d6008801500c20112039c011110d0036043800c80e3085c006406d84260032021c215001900de03680370352037c003801500861fe402a815d1c3e339a021c1a9000e0574021803701be07ac70f8ce280db00543af87510eaa00dc0038149041a16bc2be876500c22fca021c039008600dc0178149002a08342d88589008a01545eb8032806f01b40108c29000e00dc04f81eb035230941018e430c4a16fc2c78bdc806f027c00580070cc2309427f81551b9600dc211875f049e0f7c0dc83e3023501be0088044803b0044164400f803a003a036c01d00f5019e00e85fc80c700744ab4053803a0df2027c01d1979012e00e86c28093007437e4047803a2caa022c01d10a1010e00e87f28083007442b403f803a09a201ec01d0f5d00e600e8758806b007447a4031803a2542017c01d1045001602a8061000900b602a8063110900a602a8c9a804f00040734025803a092442880c1190d008e008808c800f11b4003402188ce001a00ec223000d00663c28006802b11c4003400f90a201bc3af400d9b92001a004c49b0011001e0088006801300345424007804a01d40048021000e05240334007800e0024010802304aa003c4af8040800f01d40038079002a00940078007019e002403f820d0b5e15f477a80b508d200bc030820a802f07f400b4009809200240128067001600d401180388013002c0048099004a00bc0078041003a00d2007c029001e006407080ce801f002c01a8031004a07e41b18227005a033c24a800f0a1e00f401380b51eda239c0c383030066026c11783f10b7616f42c886751cce0f3201ec031005200841258048804f13bc012802900420d8c0188227005a033c24a849d007a14a433886750b5616dc2df80270ca601241378f2d028e053430b403d80660fc40384031805a033c24e80310046013a018c00b00120102014c029005b0064019802d08de019c24c800f000e00540388043006100e6020827b00e900c61b98b3f06062d12004c0190012020401780cf001e12540128cb300e9002600480c0804723540114029807a033a011c025005e019c005803509fe008c02980ce804707fc0128067009201d400580350046092479f816703d6138c0178029001e126472b858d030100a601281ff00ce012403a800b006a008c1248f3f0856118c53a402389fe138c0178dd1065a278425b80850b8a01c46cf82f70065004603e846d00fa0044011802900620afc16182bb1e8e11f404780a500720c7c0c64039839a01f2018cb550046036a014c07d00220dd42848109019a056a011c07d08de01f416380390022002c05788d5008e008c01f8b54804700bc163801b018e0b8400781a5195a012c068802300b606ac0334023805212640188022807301f40398ef3012600e40228091017a049c1638463044a3464637810300da346a049c07300fa0b1c5aa407380fa036c5ac8bdf018e0244008802f017a))) (q (q (ReplayFast.packedGroup 4 0x3c00184ff10e6126c65981050065003e00880090ff1000e00880090ff200440048045001a00042778005029a275c0018011107e1d7c00f8033110a003c30880150059000e0048002801b0024005800c8013001400b800b1da2004400084ef09fe001400b80d50026053401c800913ae0f8c044875d0a16090c07782551bae199c7594017800a004c00a842300c223ea009c0050ea2035400c80170a1e00540308d970c46162400984c30715006600a8054802f00143a8800b100a005406a800109de108c030805518a617dc2f8857d0afe367c222845708b2054403b838f002e149a009c061071601e41c740058fde0064002800b106d00160088015004200bc3aa805b000a006c49889dd0026390a00dc005002a1d5402d802f00c2201c5f980139c820162002c0211062004400a802f00260014124824b10520184353883301822082002c011002a00045cd86730b9e1d5402d80051051004e00084ef005e004c12580b080270f5c0718820801b00444474009802200dc62e4003802200dc408400188a600240008003002a001c74b815d196a00343a8802b0026057402e80651a760a045d183ff06560072006c4530012000400a8003196a001c0ae8055001a006c074805d00ca339469d801111f1006e0008009000600540038055001a) (ReplayFast.packedGroup 2 0x1d42000c0010006001c02040018022000400680070006309406f861f113a221c03183ab19c10006008800d000e002c00280090006309444388ad0002006400788450496022c750400f8022221c28582430066199c00f80c9095e25ea006c00700061d92004c003000e205c008803680070044004800d000a)) (q (ReplayFast.packedGroup 1 0x844448a130d3e21ec61480b68013000400440038002000c004c021114d000e010836300220954000888900c2001461480df0c3e019c0998ce100aa) (ReplayFast.packedGroup 0 0xa80070022002400180050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24737 : (runProg 6 (evenMask 217) (s24737,get4 s24737 0) p24737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h75 h78 h84 h90 h91 h104 h107 h108 h109 h116 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s24737 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4917 u14 14) u78 78) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5417 u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u107 Z2432 107),(R Z6508 u88 88),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3735⟩,⟨⟨(R Z269 u14 14),(R (R Z5011 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1658 u88 88) u128 128),(R Z5681 u109 109),(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨Z2735,Z6809,Z2735,Z2735⟩,(R (R Z4053 u14 14) u78 78)⟩,⟨⟨(R u7 Z707 7),(R Z5134 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u116 (R u104 Z1863 104) 116),(R Z5822 u109 109),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7326,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4405⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5286 u109 109),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2143,Z6160,Z2143,Z2143⟩,⟨Z3491,(R (R (R Z7765 u28 28) u108 108) u119 119),Z3491,Z3491⟩,(R Z4772 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4938 u14 14) u78 78) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5536,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2507,Z6580,Z2507,Z2507⟩,Z3780⟩,⟨⟨(R u7 Z316 7),(R (R Z5038 u14 14) u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1714,Z5704,Z1714,Z1714⟩,⟨(R Z2795 u56 56),(R Z6865 u108 108),(R Z2795 u56 56),(R Z2795 u56 56)⟩,(R (R (R Z4089 u14 14) u78 78) u109 109)⟩,⟨⟨Z804,(R Z5179 u84 84),Z804,Z804⟩,⟨(R Z1923 u109 109),Z5856,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z3229,(R Z7457 u108 108),Z3229,Z3229⟩,(R Z4524 u109 109)⟩,⟨⟨Z1072,(R (R Z5332 u90 90) u109 109),Z1072,Z1072⟩,⟨(R u107 (R u75 Z2230 75) 107),Z6304,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,Z3545,(R (R Z4795 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4971 u14 14) u78 78) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u126 Z1530 126),Z5582,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2581 u52 52),Z6642,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3824⟩,⟨⟨(R u71 Z361 71),(R Z5062 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1753,Z5734,Z1753,Z1753⟩,⟨(R u57 Z2946 57),Z6920,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4119 u14 14) u78 78)⟩,⟨⟨(R u65 Z854 65),Z5223,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),Z5984,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3337,(R Z7568 u28 28),Z3337,Z3337⟩,Z4659⟩,⟨⟨(R (R Z1124 u88 88) u118 118),(R Z5358 u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2299,Z6368,Z2299,Z2299⟩,Z3610,(R Z4849 u76 76)⟩⟩,⟨⟨⟨Z164,(R (R Z4991 u14 14) u78 78),Z164,Z164⟩,⟨(R u91 Z1590 91),Z5653,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2665 u119 119) u123 123),(R Z6738 u28 28),(R (R Z2665 u119 119) u123 123),(R (R Z2665 u119 119) u123 123)⟩,Z3874⟩,⟨⟨(R (R (R Z490 u73 73) u76 76) u90 90),(R Z5103 u84 84),(R (R (R Z490 u73 73) u76 76) u90 90),(R (R (R Z490 u73 73) u76 76) u90 90)⟩,⟨(R Z1791 u43 43),Z5768,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7078 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4231⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5257,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6048,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨Z3388,(R (R Z7648 u28 28) u108 108),Z3388,Z3388⟩,(R (R (R (R Z4743 u14 14) u76 76) u78 78) u109 109)⟩,⟨⟨(R u71 Z1167 71),(R Z5380 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 Z2362 62),Z6440,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3647,(R Z4885 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4923 u14 14) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5517,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z6522 u88 88),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,Z3741⟩,⟨⟨(R Z295 u78 78),(R (R Z5016 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u1 Z1672 1),Z5687,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2745,(R Z6819 u28 28),Z2745,Z2745⟩,(R (R Z4065 u14 14) u78 78)⟩,⟨⟨(R u7 Z720 7),(R Z5146 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1885,(R Z5828 u109 109),Z1885,Z1885⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7379 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4420⟩,⟨⟨Z1032,Z5292,Z1032,Z1032⟩,⟨Z2159,Z6244,Z2159,Z2159⟩,⟨Z3505,(R Z7816 u119 119),Z3505,Z3505⟩,(R Z4777 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1458,Z5544,Z1458,Z1458⟩,⟨(R u121 Z2535 121),(R Z6600 u119 119),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3789⟩,⟨⟨(R u71 Z322 71),(R (R Z5043 u14 14) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1726,Z5711,Z1726,Z1726⟩,⟨Z2843,Z6885,Z2843,Z2843⟩,(R (R Z4095 u14 14) u78 78)⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z5192 u84 84),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R Z1945 u40 40),Z5906,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z3234 u64 64),Z7494,(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4548⟩,⟨⟨Z1076,(R Z5341 u90 90),Z1076,Z1076⟩,⟨Z2254,Z6316,Z2254,Z2254⟩,Z3563,(R Z4816 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4977 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1553,Z5588,Z1553,Z1553⟩,⟨(R Z2586 u52 52),Z6664,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3837⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5067 u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1759,Z5739,Z1759,Z1759⟩,⟨(R u121 Z2951 121),(R Z6955 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4159 u84 84) u109 109)⟩,⟨⟨Z875,Z5233,Z875,Z875⟩,⟨(R u7 Z1996 7),(R Z5992 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3353,(R Z7588 u28 28),Z3353,Z3353⟩,Z4704⟩,⟨⟨(R (R Z1128 u88 88) u118 118),(R (R Z5365 u90 90) u109 109),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2310,Z6392,Z2310,Z2310⟩,Z3616,(R Z4861 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4996 u14 14) u78 78),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R Z1603 u79 79),Z5658,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6779,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3878⟩,⟨⟨Z561,(R Z5110 u84 84),Z561,Z561⟩,⟨Z1818,Z5775,Z1818,Z1818⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7097 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4248⟩,⟨⟨Z921,Z5262,Z921,Z921⟩,⟨(R u104 Z2074 104),(R Z6062 u28 28),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3417,(R (R (R Z7696 u28 28) u88 88) u119 119),Z3417,Z3417⟩,(R (R (R Z4747 u14 14) u76 76) u78 78)⟩,⟨⟨Z1187,(R (R Z5392 u90 90) u109 109),Z1187,Z1187⟩,⟨(R u126 Z2391 126),Z6460,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3663,(R Z4899 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4927 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 (R u75 Z1370 75) 91),(R Z5524 u109 109),(R u91 (R u75 Z1370 75) 91),(R u91 (R u75 Z1370 75) 91)⟩,⟨Z2461,(R Z6542 u28 28),Z2461,Z2461⟩,Z3758⟩,⟨⟨(R u7 Z302 7),(R (R (R Z5029 u14 14) u78 78) u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u65 Z1695 65),Z5692,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2769 u118 118) u119 119),(R Z6840 u28 28),(R (R Z2769 u118 118) u119 119),(R (R Z2769 u118 118) u119 119)⟩,(R (R Z4071 u14 14) u78 78)⟩,⟨⟨Z768,(R Z5156 u84 84),Z768,Z768⟩,⟨Z1895,(R Z5837 u109 109),Z1895,Z1895⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7407 u108 108),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,Z4465⟩,⟨⟨Z1051,Z5299,Z1051,Z1051⟩,⟨Z2171,(R Z6256 u28 28),Z2171,Z2171⟩,⟨Z3519,(R Z7827 u108 108),Z3519,Z3519⟩,(R (R Z4785 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1470 u30 30),(R Z5560 u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2544 121),(R Z6614 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3806⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R Z5049 u14 14) u78 78),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨Z1734,Z5716,Z1734,Z1734⟩,⟨(R u57 Z2938 57),(R Z6890 u88 88),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4103 u14 14) u78 78)⟩,⟨⟨(R u1 Z821 1),(R Z5198 u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1957,Z5958,Z1957,Z1957⟩,⟨(R (R Z3260 u123 123) u128 128),(R Z7514 u88 88),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩,Z4587⟩,⟨⟨Z1088,(R Z5347 u90 90),Z1088,Z1088⟩,⟨Z2258,(R Z6348 u119 119),Z2258,Z2258⟩,Z3569,(R Z4838 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4981 u14 14) u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1569,(R Z5609 u109 109),Z1569,Z1569⟩,⟨(R Z2611 u118 118),(R (R Z6698 u108 108) u119 119),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3860⟩,⟨⟨Z440,(R (R Z5074 u84 84) u90 90),Z440,Z440⟩,⟨Z1764,Z5748,Z1764,Z1764⟩,⟨(R u121 Z2959 121),(R (R Z6997 u28 28) u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4197⟩,⟨⟨Z884,Z5243,Z884,Z884⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6008,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3372,(R (R Z7593 u28 28) u108 108),Z3372,Z3372⟩,(R (R (R (R Z4733 u14 14) u76 76) u78 78) u84 84)⟩,⟨⟨(R u7 Z1137 7),(R Z5369 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2319,(R Z6408 u88 88),Z2319,Z2319⟩,Z3632,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5001 u14 14) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5664 u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6789 u108 108),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3882⟩,⟨⟨(R Z572 u28 28),(R (R Z5119 u84 84) u109 109),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1833,Z5782,Z1833,Z1833⟩,⟨Z3071,(R (R Z7124 u88 88) u108 108),Z3071,Z3071⟩,(R Z4308 u90 90)⟩,⟨⟨(R Z942 u27 27),(R Z5269 u109 109),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2083,Z6090,Z2083,Z2083⟩,⟨Z3443,(R Z7712 u88 88),Z3443,Z3443⟩,(R (R (R Z4752 u76 76) u84 84) u90 90)⟩,⟨⟨(R Z1205 u56 56),(R Z5398 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2404,(R Z6480 u108 108),Z2404,Z2404⟩,Z3707,(R (R (R Z4907 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4932 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z1378 91),Z5530,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u104 Z2482 104),(R (R Z6566 u28 28) u119 119),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3763⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5034 u14 14) u78 78) u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u65 Z1703 65),Z5698,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2781 62),Z6849,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4079 u14 14) u78 78)⟩,⟨⟨(R Z779 u14 14),(R (R Z5170 u84 84) u109 109),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1919 u109 109),Z5845,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 Z3206 126),(R Z7445 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4487⟩,⟨⟨Z1058,Z5308,Z1058,Z1058⟩,⟨(R Z2186 u108 108),Z6272,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3528,(R (R (R Z4791 u76 76) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4966 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1495,(R Z5565 u109 109),Z1495,Z1495⟩,⟨(R u121 Z2551 121),(R Z6628 u119 119),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3817⟩,⟨⟨(R u7 Z337 7),(R (R Z5056 u14 14) u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1743,(R Z5728 u109 109),Z1743,Z1743⟩,⟨(R u57 Z2942 57),Z6895,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4108 u14 14) u78 78)⟩,⟨⟨(R u65 Z843 65),(R Z5204 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1965 104),Z5974,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3325,(R Z7535 u108 108),Z3325,Z3325⟩,(R Z4636 u109 109)⟩,⟨⟨(R Z1102 u30 30),(R Z5353 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2262,(R Z6358 u88 88),Z2262,Z2262⟩,Z3593,(R Z4843 u76 76)⟩⟩,⟨⟨⟨Z160,(R (R Z4986 u14 14) u78 78),Z160,Z160⟩,⟨Z1581,(R Z5627 u109 109),Z1581,Z1581⟩,⟨(R Z2635 u52 52),Z6717,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3864⟩,⟨⟨(R Z462 u14 14),(R (R (R Z5080 u84 84) u90 90) u109 109),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1787 u43 43),(R Z5762 u109 109),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2963 121),(R Z7064 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4212⟩,⟨⟨Z909,Z5251,Z909,Z909⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z6028 u119 119),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨Z3382,Z7605,Z3382,Z3382⟩,(R (R (R Z4738 u14 14) u76 76) u78 78)⟩,⟨⟨(R u7 Z1145 7),(R Z5375 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 Z2351 62),Z6420,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3641,(R (R Z4881 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5006 u14 14) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1644,Z5668,Z1644,Z1644⟩,⟨Z2722,(R Z6796 u28 28),Z2722,Z2722⟩,(R (R (R Z3976 u14 14) u76 76) u78 78)⟩,⟨⟨(R Z621 u14 14),(R Z5128 u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u116 (R u104 Z1850 104) 116),(R Z5817 u109 109),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7148 u108 108),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,Z4383⟩,⟨⟨Z971,Z5273,Z971,Z971⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6114,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3469,(R (R Z7747 u28 28) u119 119),Z3469,Z3469⟩,(R (R Z4761 u76 76) u84 84)⟩,⟨⟨(R u57 Z1242 57),(R Z5407 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2423 u43 43),(R Z6500 u88 88),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3713,(R (R (R Z4911 u14 14) u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u121 Z1279 121),(R Z5513 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2433 107),(R Z6512 u88 88),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3737⟩,⟨⟨Z270,(R (R (R Z5013 u14 14) u78 78) u109 109),Z270,Z270⟩,⟨Z1659,(R Z5683 u109 109),Z1659,Z1659⟩,⟨Z2740,Z6811,Z2740,Z2740⟩,(R (R Z4055 u14 14) u78 78)⟩,⟨⟨(R u7 Z713 7),(R Z5138 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1871,(R Z5824 u109 109),Z1871,Z1871⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7337,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4407⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5287 u109 109),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2149,(R Z6168 u119 119),Z2149,Z2149⟩,⟨Z3498,(R Z7778 u108 108),Z3498,Z3498⟩,(R Z4773 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1427 91),Z5538,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2509 57),(R Z6586 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3782⟩,⟨⟨(R u7 Z317 7),(R (R Z5040 u14 14) u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1720,Z5707,Z1720,Z1720⟩,⟨Z2836,(R Z6868 u119 119),Z2836,Z2836⟩,(R (R (R Z4091 u14 14) u78 78) u109 109)⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u79 79),(R Z5181 u84 84),(R (R (R Z805 u76 76) u78 78) u79 79),(R (R (R Z805 u76 76) u78 78) u79 79)⟩,⟨Z1924,Z5858,Z1924,Z1924⟩,⟨Z3231,Z7468,Z3231,Z3231⟩,Z4528⟩,⟨⟨Z1073,(R Z5335 u90 90),Z1073,Z1073⟩,⟨(R u107 (R u75 Z2233 75) 107),(R Z6308 u88 88),(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,Z3546,(R (R Z4797 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4972 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u126 Z1535 126),Z5583,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2582 u52 52),Z6644,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3830⟩,⟨⟨(R u71 Z362 71),(R Z5063 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1755,Z5736,Z1755,Z1755⟩,⟨(R u57 Z2947 57),Z6926,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4120 u14 14) u78 78)⟩,⟨⟨(R u65 Z856 65),Z5224,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),(R Z5986 u88 88),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3341,(R (R Z7578 u28 28) u88 88),Z3341,Z3341⟩,Z4668⟩,⟨⟨(R (R Z1125 u88 88) u118 118),(R Z5361 u90 90),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2304,Z6380,Z2304,Z2304⟩,Z3613,(R Z4852 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4992 u14 14) u78 78),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u91 Z1592 91),(R Z5655 u109 109),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6739,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3875⟩,⟨⟨(R (R (R Z491 u73 73) u78 78) u90 90),(R Z5104 u84 84),(R (R (R Z491 u73 73) u78 78) u90 90),(R (R (R Z491 u73 73) u78 78) u90 90)⟩,⟨(R u107 Z1799 107),Z5769,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7084 u88 88),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4232⟩,⟨⟨(R Z915 u90 90),Z5258,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6052,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z3390,(R Z7656 u108 108),Z3390,Z3390⟩,(R (R (R Z4744 u14 14) u76 76) u78 78)⟩,⟨⟨(R u71 Z1169 71),(R Z5381 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 Z2365 62),(R Z6448 u119 119),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3649,(R Z4887 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4924 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1312 u28 28),Z5520,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2454,(R Z6524 u88 88),Z2454,Z2454⟩,Z3754⟩,⟨⟨Z296,(R (R Z5017 u14 14) u78 78),Z296,Z296⟩,⟨(R u65 Z1689 65),Z5688,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2764,(R (R Z6829 u28 28) u88 88),Z2764,Z2764⟩,(R (R Z4067 u14 14) u78 78)⟩,⟨⟨(R u7 Z725 7),(R Z5151 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1888,(R Z5830 u109 109),Z1888,Z1888⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7398,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4432⟩,⟨⟨Z1044,Z5294,Z1044,Z1044⟩,⟨Z2160,Z6246,Z2160,Z2160⟩,⟨Z3509,(R Z7819 u108 108),Z3509,Z3509⟩,(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z4944 u14 14) u78 78) u90 90) u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1459,Z5546,Z1459,Z1459⟩,⟨(R u121 Z2538 121),Z6602,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3801⟩,⟨⟨(R u71 Z325 71),(R (R Z5045 u14 14) u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1727,Z5712,Z1727,Z1727⟩,⟨(R Z2850 u56 56),Z6886,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4096 u14 14) u78 78)⟩,⟨⟨Z811,(R Z5195 u90 90),Z811,Z811⟩,⟨(R u104 Z1951 104),Z5942,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z3235 u64 64),(R Z7497 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩,Z4567⟩,⟨⟨Z1077,(R Z5342 u90 90),Z1077,Z1077⟩,⟨Z2255,Z6324,Z2255,Z2255⟩,Z3564,(R Z4821 u76 76)⟩⟩,⟨⟨⟨Z87,(R (R Z4978 u14 14) u78 78),Z87,Z87⟩,⟨Z1557,Z5592,Z1557,Z1557⟩,⟨(R u116 Z2590 116),(R Z6672 u119 119),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3854⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5068 u84 84),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1760,Z5741,Z1760,Z1760⟩,⟨(R u121 Z2952 121),(R Z6961 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4171 u84 84)⟩,⟨⟨Z877,Z5234,Z877,Z877⟩,⟨(R u7 Z1997 7),Z5996,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3355,(R Z7589 u28 28),Z3355,Z3355⟩,Z4716⟩,⟨⟨Z1129,(R Z5366 u90 90),Z1129,Z1129⟩,⟨Z2313,(R Z6400 u119 119),Z2313,Z2313⟩,Z3618,(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z4997 u14 14) u78 78),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1606,Z5659,Z1606,Z1606⟩,⟨(R u116 Z2700 116),Z6780,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3879⟩,⟨⟨Z564,(R Z5111 u84 84),Z564,Z564⟩,⟨Z1820,Z5777,Z1820,Z1820⟩,⟨(R u57 Z3019 57),Z7100,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4251⟩,⟨⟨Z924,Z5264,Z924,Z924⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6068,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3437,(R (R Z7701 u88 88) u108 108),Z3437,Z3437⟩,(R (R (R Z4749 u14 14) u76 76) u78 78)⟩,⟨⟨Z1193,(R (R Z5395 u90 90) u109 109),Z1193,Z1193⟩,⟨(R (R Z2396 u78 78) u109 109),Z6464,(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,Z3668,(R Z4903 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4929 u14 14) u78 78) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z1372 91),Z5525,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6544 u28 28),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3759⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5030 u14 14) u78 78) u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u65 Z1698 65),Z5693,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2771 u119 119),(R Z6841 u28 28),(R Z2771 u119 119),(R Z2771 u119 119)⟩,(R (R Z4072 u14 14) u78 78)⟩,⟨⟨Z775,(R (R Z5165 u84 84) u109 109),Z775,Z775⟩,⟨Z1897,Z5838,Z1897,Z1897⟩,⟨(R u126 Z3198 126),(R Z7412 u88 88),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4472⟩,⟨⟨Z1053,Z5301,Z1053,Z1053⟩,⟨Z2180,Z6260,Z2180,Z2180⟩,⟨Z3522,(R (R Z7829 u108 108) u119 119),Z3522,Z3522⟩,(R (R Z4787 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4948 u14 14) u78 78) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1471 u30 30),(R Z5561 u109 109),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2547 121),(R Z6616 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3808⟩,⟨⟨Z334,(R (R Z5050 u14 14) u78 78),Z334,Z334⟩,⟨Z1735,(R Z5725 u109 109),Z1735,Z1735⟩,⟨(R u57 Z2939 57),(R Z6891 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4104 u14 14) u78 78)⟩,⟨⟨(R u1 Z823 1),(R (R Z5200 u90 90) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1959,Z5960,Z1959,Z1959⟩,⟨Z3318,(R Z7515 u88 88),Z3318,Z3318⟩,(R Z4624 u109 109)⟩,⟨⟨(R Z1097 u30 30),(R Z5348 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2259,Z6350,Z2259,Z2259⟩,Z3570,(R Z4839 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4983 u14 14) u78 78) u109 109),Z141,Z141⟩,⟨(R Z1574 u27 27),Z5610,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2613,(R (R Z6700 u108 108) u119 119),Z2613,Z2613⟩,Z3861⟩,⟨⟨Z450,(R (R Z5075 u84 84) u90 90),Z450,Z450⟩,⟨Z1765,Z5749,Z1765,Z1765⟩,⟨(R u121 Z2960 121),(R (R Z7000 u28 28) u119 119),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4199⟩,⟨⟨Z887,Z5246,Z887,Z887⟩,⟨(R u71 Z2016 71),(R Z6014 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3373,(R Z7594 u28 28),Z3373,Z3373⟩,(R (R (R Z4734 u14 14) u76 76) u78 78)⟩,⟨⟨(R u7 Z1139 7),(R Z5371 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2320,(R Z6410 u28 28),Z2320,Z2320⟩,Z3633,(R Z4867 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5002 u14 14) u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5665,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6793,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3883⟩,⟨⟨Z599,(R Z5121 u84 84),Z599,Z599⟩,⟨(R (R Z1844 u40 40) u52 52),Z5784,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7129 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4311 u90 90)⟩,⟨⟨(R Z943 u27 27),Z5270,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u57 Z2089 57),Z6092,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3445,(R (R Z7714 u88 88) u108 108),Z3445,Z3445⟩,(R (R Z4756 u76 76) u84 84)⟩,⟨⟨(R Z1206 u56 56),(R Z5401 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2409,Z6484,Z2409,Z2409⟩,Z3708,(R (R (R Z4908 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4933 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 (R u75 Z1379 75) 91),Z5531,(R u91 (R u75 Z1379 75) 91),(R u91 (R u75 Z1379 75) 91)⟩,⟨(R u104 Z2489 104),(R (R Z6568 u28 28) u119 119),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3775⟩,⟨⟨(R u7 Z310 7),(R (R (R Z5035 u14 14) u78 78) u109 109),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u65 Z1704 65),Z5700,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2789 62),(R Z6852 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4080 u14 14) u78 78)⟩,⟨⟨(R Z780 u14 14),(R (R Z5171 u84 84) u109 109),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1920,Z5846,Z1920,Z1920⟩,⟨(R u126 Z3209 126),(R Z7446 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4488⟩,⟨⟨Z1064,(R Z5328 u90 90),Z1064,Z1064⟩,⟨Z2187,Z6284,Z2187,Z2187⟩,Z3530,(R (R Z4792 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4967 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1496,Z5573,Z1496,Z1496⟩,⟨Z2556,Z6632,Z2556,Z2556⟩,Z3820⟩,⟨⟨(R u7 Z339 7),(R (R Z5057 u84 84) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1746,(R Z5730 u109 109),Z1746,Z1746⟩,⟨(R u57 Z2943 57),(R Z6897 u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4115 u14 14) u78 78)⟩,⟨⟨(R u65 Z845 65),(R Z5206 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1968,Z5976,Z1968,Z1968⟩,⟨Z3326,Z7539,Z3326,Z3326⟩,(R Z4645 u109 109)⟩,⟨⟨Z1107,(R (R Z5355 u90 90) u109 109),Z1107,Z1107⟩,⟨(R Z2264 u43 43),(R Z6360 u88 88),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3595,(R Z4845 u76 76)⟩⟩,⟨⟨⟨Z161,(R (R Z4987 u14 14) u78 78),Z161,Z161⟩,⟨Z1583,(R Z5631 u109 109),Z1583,Z1583⟩,⟨(R Z2638 u52 52),Z6719,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3866⟩,⟨⟨(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90),(R (R Z5081 u84 84) u90 90),(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90),(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90)⟩,⟨Z1788,(R Z5763 u109 109),Z1788,Z1788⟩,⟨(R (R u121 Z2964 121) u123 123),Z7068,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩,Z4216⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5252,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6030,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3384,(R Z7614 u108 108),Z3384,Z3384⟩,(R (R (R Z4739 u14 14) u76 76) u78 78)⟩,⟨⟨(R u7 Z1146 7),(R Z5376 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 Z2354 62),Z6424,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3642,(R (R Z4882 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5007 u14 14) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5670,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2723,Z6799,Z2723,Z2723⟩,(R Z3983 u76 76)⟩,⟨⟨Z625,(R (R Z5130 u84 84) u109 109),Z625,Z625⟩,⟨(R u104 Z1851 104),(R Z5818 u109 109),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z7154 u108 108),(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,(R Z4391 u109 109)⟩,⟨⟨Z973,Z5275,Z973,Z973⟩,⟨Z2136,Z6116,Z2136,Z2136⟩,⟨Z3470,(R (R Z7750 u28 28) u108 108),Z3470,Z3470⟩,(R (R Z4762 u76 76) u84 84)⟩,⟨⟨(R u57 Z1244 57),(R Z5410 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2425,(R Z6502 u88 88),Z2425,Z2425⟩,Z3715,(R (R (R (R Z4913 u14 14) u78 78) u84 84) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1296,Z5514,Z1296,Z1296⟩,⟨Z2435,(R (R Z6518 u88 88) u108 108),Z2435,Z2435⟩,Z3738⟩,⟨⟨Z285,(R (R Z5014 u14 14) u78 78),Z285,Z285⟩,⟨(R u1 Z1663 1),(R Z5685 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2741,(R Z6814 u108 108),Z2741,Z2741⟩,(R (R (R Z4059 u14 14) u78 78) u90 90)⟩,⟨⟨(R u7 Z714 7),(R Z5142 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1873,(R Z5826 u109 109),Z1873,Z1873⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7347 u88 88),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4416⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5288 u109 109),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2151,Z6236,Z2151,Z2151⟩,⟨Z3500,Z7797,Z3500,Z3500⟩,(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R Z4940 u14 14) u78 78) u90 90),(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5540,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2512 57),(R Z6588 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3783⟩,⟨⟨(R u71 Z318 71),(R (R Z5041 u14 14) u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1723,(R Z5709 u109 109),Z1723,Z1723⟩,⟨Z2839,(R Z6878 u108 108),Z2839,Z2839⟩,(R (R (R Z4092 u14 14) u78 78) u109 109)⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u79 79),(R Z5188 u84 84),(R (R (R Z806 u76 76) u78 78) u79 79),(R (R (R Z806 u76 76) u78 78) u79 79)⟩,⟨Z1930,Z5859,Z1930,Z1930⟩,⟨(R Z3232 u64 64),(R Z7470 u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4532⟩,⟨⟨Z1074,(R Z5336 u90 90),Z1074,Z1074⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z6310 u28 28),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3547,(R (R Z4798 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4973 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u126 Z1541 126),Z5586,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2584 u52 52),(R Z6652 u119 119),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3833⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5065 u84 84) u109 109),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1756,Z5737,Z1756,Z1756⟩,⟨(R u57 Z2948 57),(R Z6936 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4135 u84 84)⟩,⟨⟨Z864,(R Z5227 u109 109),Z864,Z864⟩,⟨(R u7 Z1993 7),(R Z5988 u88 88),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3351,(R Z7581 u88 88),Z3351,Z3351⟩,Z4688⟩,⟨⟨(R (R Z1126 u88 88) u118 118),(R Z5362 u90 90),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2306,(R Z6386 u108 108),Z2306,Z2306⟩,Z3614,(R Z4853 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R (R Z4994 u14 14) u78 78) u109 109),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1594,Z5656,Z1594,Z1594⟩,⟨(R u116 Z2695 116),(R Z6744 u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3876⟩,⟨⟨Z557,(R Z5105 u84 84),Z557,Z557⟩,⟨(R u107 Z1805 107),Z5772,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7088,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4239⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5260 u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6056,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z3413,(R Z7669 u108 108),Z3413,Z3413⟩,(R (R (R Z4745 u14 14) u76 76) u78 78)⟩,⟨⟨(R u71 Z1172 71),(R (R Z5390 u90 90) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2386 126),(R Z6452 u88 88),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3654,(R Z4888 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4925 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5521,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2455,(R (R Z6532 u88 88) u119 119),Z2455,Z2455⟩,Z3755⟩,⟨⟨(R Z297 u78 78),(R (R Z5019 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u65 Z1692 65),Z5689,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2766 u118 118) u119 119),(R Z6832 u88 88),(R (R Z2766 u118 118) u119 119),(R (R Z2766 u118 118) u119 119)⟩,(R (R Z4068 u14 14) u78 78)⟩,⟨⟨Z758,(R Z5153 u84 84),Z758,Z758⟩,⟨Z1893,(R Z5831 u109 109),Z1893,Z1893⟩,⟨(R u62 Z3181 62),(R Z7400 u88 88),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4452⟩,⟨⟨Z1046,Z5296,Z1046,Z1046⟩,⟨Z2161,Z6248,Z2161,Z2161⟩,⟨Z3512,Z7820,Z3512,Z3512⟩,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1461,Z5547,Z1461,Z1461⟩,⟨(R u121 Z2541 121),Z6604,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3803⟩,⟨⟨(R u71 Z326 71),(R (R Z5046 u14 14) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1729,Z5713,Z1729,Z1729⟩,⟨(R u57 Z2935 57),Z6887,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4099 u14 14) u78 78)⟩,⟨⟨(R u1 Z814 1),(R Z5196 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1952 104),Z5954,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R (R Z3258 u119 119) u123 123) u128 128),(R Z7508 u108 108),(R (R (R Z3258 u119 119) u123 123) u128 128),(R (R (R Z3258 u119 119) u123 123) u128 128)⟩,Z4572⟩,⟨⟨Z1079,(R (R Z5344 u90 90) u109 109),Z1079,Z1079⟩,⟨Z2256,Z6328,Z2256,Z2256⟩,Z3566,(R Z4828 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4979 u14 14) u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1562,Z5604,Z1562,Z1562⟩,⟨Z2596,(R Z6690 u108 108),Z2596,Z2596⟩,Z3858⟩,⟨⟨(R u1 Z392 1),(R Z5071 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1761,Z5742,Z1761,Z1761⟩,⟨(R u121 Z2953 121),(R Z6978 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4184 u84 84)⟩,⟨⟨Z879,Z5236,Z879,Z879⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6000,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3357,(R Z7590 u28 28),Z3357,Z3357⟩,Z4719⟩,⟨⟨(R u7 Z1132 7),(R Z5367 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2316,Z6404,Z2316,Z2316⟩,Z3619,(R Z4863 u76 76)⟩⟩,⟨⟨⟨Z194,(R (R Z4998 u14 14) u78 78),Z194,Z194⟩,⟨Z1614,Z5661,Z1614,Z1614⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6782 u88 88),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3880⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R Z5113 u84 84),(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨Z1822,Z5778,Z1822,Z1822⟩,⟨(R u57 Z3020 57),(R Z7114 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4264 u90 90)⟩,⟨⟨(R Z938 u27 27),Z5266,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6076,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3439,(R Z7705 u88 88),Z3439,Z3439⟩,(R (R (R Z4750 u14 14) u76 76) u78 78)⟩,⟨⟨Z1199,(R (R Z5396 u90 90) u109 109),Z1199,Z1199⟩,⟨Z2401,Z6468,Z2401,Z2401⟩,Z3670,(R (R (R Z4904 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4930 u14 14) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 (R u75 Z1373 75) 91),Z5526,(R u91 (R u75 Z1373 75) 91),(R u91 (R u75 Z1373 75) 91)⟩,⟨(R Z2477 u64 64),(R (R Z6554 u28 28) u108 108),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3760⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5031 u14 14) u78 78) u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u65 Z1700 65),Z5694,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2777 62),(R (R Z6844 u28 28) u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R Z4073 u14 14) u78 78)⟩,⟨⟨Z777,(R (R Z5167 u84 84) u109 109),Z777,Z777⟩,⟨Z1900,Z5841,Z1900,Z1900⟩,⟨(R u126 Z3199 126),(R Z7413 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4475⟩,⟨⟨Z1054,Z5302,Z1054,Z1054⟩,⟨(R Z2183 u108 108),Z6264,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3524,(R Z7837 u108 108),Z3524,Z3524⟩,(R (R Z4788 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1472 u30 30),(R Z5562 u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2548 121),Z6618,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3809⟩,⟨⟨(R u7 Z335 7),(R (R Z5052 u14 14) u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1736,(R Z5726 u109 109),Z1736,Z1736⟩,⟨(R u57 Z2940 57),Z6893,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4105 u14 14) u78 78)⟩,⟨⟨(R u1 Z828 1),(R Z5201 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 Z1961 104),Z5968,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3319,(R (R Z7518 u88 88) u108 108),Z3319,Z3319⟩,(R Z4627 u109 109)⟩,⟨⟨(R Z1098 u30 30),(R Z5351 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2260,Z6352,Z2260,Z2260⟩,Z3589,(R (R Z4841 u76 76) u109 109)⟩⟩,⟨⟨⟨Z156,(R (R Z4984 u14 14) u78 78),Z156,Z156⟩,⟨(R Z1579 u27 27),Z5615,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2632,(R Z6708 u119 119),Z2632,Z2632⟩,Z3862⟩,⟨⟨Z456,(R (R Z5076 u84 84) u90 90),Z456,Z456⟩,⟨Z1768,Z5752,Z1768,Z1768⟩,⟨(R u121 Z2961 121),Z7016,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4207⟩,⟨⟨Z889,Z5247,Z889,Z889⟩,⟨(R u71 Z2018 71),(R Z6016 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3375,(R (R Z7596 u28 28) u119 119),Z3375,Z3375⟩,(R (R (R (R Z4735 u14 14) u76 76) u78 78) u90 90)⟩,⟨⟨(R u7 Z1141 7),(R Z5372 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2321,(R Z6412 u28 28),Z2321,Z2321⟩,Z3635,(R (R Z4877 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5004 u14 14) u78 78) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1635,Z5666,Z1635,Z1635⟩,⟨Z2719,Z6794,Z2719,Z2719⟩,Z3886⟩,⟨⟨Z615,(R Z5123 u84 84),Z615,Z615⟩,⟨(R u104 Z1845 104),Z5785,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7133 u28 28) u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,Z4372⟩,⟨⟨(R u91 Z961 91),Z5271,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6100 u119 119),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3446,(R Z7741 u28 28),Z3446,Z3446⟩,(R (R Z4758 u76 76) u84 84)⟩,⟨⟨(R Z1207 u56 56),(R Z5402 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2415,(R Z6492 u119 119),Z2415,Z2415⟩,Z3710,(R (R (R Z4909 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4935 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 (R u75 Z1381 75) 91),Z5532,(R u91 (R u75 Z1381 75) 91),(R u91 (R u75 Z1381 75) 91)⟩,⟨(R u104 Z2495 104),Z6572,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3776⟩,⟨⟨(R u7 Z314 7),(R (R Z5036 u14 14) u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1706,Z5701,Z1706,Z1706⟩,⟨(R u62 Z2790 62),Z6856,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4083 u14 14) u78 78)⟩,⟨⟨(R Z782 u14 14),(R Z5172 u84 84),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R Z1921 u109 109),Z5848,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z7447 u28 28),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,Z4511⟩,⟨⟨Z1067,(R Z5329 u90 90),Z1067,Z1067⟩,⟨(R Z2188 u108 108),(R Z6292 u119 119),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3531,(R (R Z4793 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4968 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1498,Z5577,Z1498,Z1498⟩,⟨Z2560,(R Z6638 u108 108),Z2560,Z2560⟩,Z3822⟩,⟨⟨(R u7 Z340 7),(R Z5060 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1749,(R Z5731 u109 109),Z1749,Z1749⟩,⟨(R u57 Z2944 57),Z6898,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4116 u14 14) u78 78)⟩,⟨⟨(R u65 Z847 65),(R Z5207 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1975 u118 118),Z5978,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3331,Z7546,Z3331,Z3331⟩,Z4651⟩,⟨⟨Z1108,(R Z5356 u90 90),Z1108,Z1108⟩,⟨(R Z2266 u43 43),(R Z6362 u28 28),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3596,(R Z4847 u76 76)⟩⟩,⟨⟨⟨Z162,(R (R Z4989 u14 14) u78 78),Z162,Z162⟩,⟨(R u91 Z1584 91),Z5636,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2642 116),(R Z6720 u88 88),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3868⟩,⟨⟨(R (R (R Z488 u73 73) u76 76) u78 78),(R (R Z5086 u84 84) u90 90),(R (R (R Z488 u73 73) u76 76) u78 78),(R (R (R Z488 u73 73) u76 76) u78 78)⟩,⟨(R Z1789 u43 43),(R Z5766 u109 109),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7072 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4223 u109 109)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5254,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6032,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3385,(R Z7627 u108 108),Z3385,Z3385⟩,(R (R (R Z4740 u14 14) u76 76) u78 78)⟩,⟨⟨(R u7 Z1148 7),(R Z5377 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 Z2356 62),Z6428,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3644,(R Z4883 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5008 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1656 u88 88) u128 128),Z5671,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2729,(R Z6802 u108 108),Z2729,Z2729⟩,(R Z4004 u76 76)⟩,⟨⟨(R (R (R (R Z647 u73 73) u78 78) u79 79) u109 109),(R Z5132 u84 84),(R (R (R (R Z647 u73 73) u78 78) u79 79) u109 109),(R (R (R (R Z647 u73 73) u78 78) u79 79) u109 109)⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z5819 u109 109),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨Z3124,Z7314,Z3124,Z3124⟩,(R Z4392 u109 109)⟩,⟨⟨Z976,Z5276,Z976,Z976⟩,⟨Z2140,(R Z6128 u88 88),Z2140,Z2140⟩,⟨Z3472,(R (R Z7753 u28 28) u119 119),Z3472,Z3472⟩,(R (R Z4766 u76 76) u84 84)⟩,⟨⟨(R u57 Z1245 57),(R Z5411 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2426 u43 43),(R Z6504 u88 88),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3729,(R (R (R Z4914 u14 14) u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5516,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2444 107),(R (R Z6520 u88 88) u108 108),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3739⟩,⟨⟨(R Z294 u78 78),(R (R Z5015 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u1 Z1666 1),(R Z5686 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2744,(R Z6818 u88 88),Z2744,Z2744⟩,(R (R (R Z4060 u14 14) u78 78) u90 90)⟩,⟨⟨(R u7 Z719 7),(R Z5144 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1879,(R Z5827 u109 109),Z1879,Z1879⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7377,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4419⟩,⟨⟨Z1023,(R Z5291 u109 109),Z1023,Z1023⟩,⟨Z2157,Z6240,Z2157,Z2157⟩,⟨Z3501,(R Z7799 u108 108),Z3501,Z3501⟩,(R (R Z4776 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4941 u14 14) u78 78) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1447,(R Z5543 u109 109),Z1447,Z1447⟩,⟨(R u57 Z2518 57),Z6592,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3787⟩,⟨⟨(R u71 Z321 71),(R (R Z5042 u14 14) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1724,Z5710,Z1724,Z1724⟩,⟨Z2842,(R (R Z6880 u108 108) u119 119),Z2842,Z2842⟩,(R (R Z4093 u14 14) u78 78)⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u79 79),(R Z5189 u84 84),(R (R (R Z807 u76 76) u78 78) u79 79),(R (R (R Z807 u76 76) u78 78) u79 79)⟩,⟨Z1931,Z5871,Z1931,Z1931⟩,⟨(R Z3233 u64 64),(R Z7491 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4540⟩,⟨⟨Z1075,(R Z5340 u90 90),Z1075,Z1075⟩,⟨Z2253,(R Z6311 u28 28),Z2253,Z2253⟩,Z3550,(R Z4814 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4975 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5587,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2585,(R Z6660 u108 108),Z2585,Z2585⟩,Z3835⟩,⟨⟨(R u71 Z365 71),(R Z5066 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1758,Z5738,Z1758,Z1758⟩,⟨(R u121 Z2950 121),Z6939,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4152 u84 84)⟩,⟨⟨Z873,Z5231,Z873,Z873⟩,⟨(R u7 Z1995 7),(R Z5990 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3352,(R (R Z7584 u88 88) u108 108),Z3352,Z3352⟩,Z4691⟩,⟨⟨(R Z1127 u118 118),(R Z5363 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2308,Z6390,Z2308,Z2308⟩,Z3615,(R Z4857 u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4995 u14 14) u78 78),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u91 Z1597 91),Z5657,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6769 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3877⟩,⟨⟨Z559,(R (R Z5107 u84 84) u109 109),Z559,Z559⟩,⟨(R Z1814 u67 67),Z5773,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7091 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4240⟩,⟨⟨Z917,Z5261,Z917,Z917⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z6060 u88 88),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3415,(R (R (R Z7693 u28 28) u88 88) u108 108),Z3415,Z3415⟩,(R (R (R Z4746 u14 14) u76 76) u78 78)⟩,⟨⟨(R (R Z1177 u88 88) u119 119),(R (R Z5391 u90 90) u109 109),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R u126 Z2388 126),(R Z6456 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3661,(R Z4893 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4926 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u91 Z1368 91),Z5522,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2458,(R Z6538 u28 28),Z2458,Z2458⟩,Z3756⟩,⟨⟨(R Z298 u78 78),(R (R Z5020 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u65 Z1694 65),Z5691,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2767 u118 118) u119 119),(R Z6839 u28 28),(R (R Z2767 u118 118) u119 119),(R (R Z2767 u118 118) u119 119)⟩,(R (R Z4069 u14 14) u78 78)⟩,⟨⟨Z764,(R Z5155 u84 84),Z764,Z764⟩,⟨Z1894,(R Z5834 u109 109),Z1894,Z1894⟩,⟨(R u62 Z3191 62),(R Z7401 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4464⟩,⟨⟨Z1049,Z5297,Z1049,Z1049⟩,⟨Z2162,(R Z6252 u88 88),Z2162,Z2162⟩,⟨Z3515,(R Z7822 u119 119),Z3515,Z3515⟩,(R Z4783 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1469 u30 30),Z5550,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2542 121),Z6608,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3805⟩,⟨⟨(R u71 Z332 71),(R (R Z5047 u14 14) u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1732,Z5715,Z1732,Z1732⟩,⟨(R u57 Z2936 57),Z6888,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4100 u14 14) u78 78)⟩,⟨⟨(R u1 Z817 1),(R Z5197 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1954 104),Z5956,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R Z3259 u119 119) u123 123) u128 128),(R (R Z7512 u28 28) u88 88),(R (R (R Z3259 u119 119) u123 123) u128 128),(R (R (R Z3259 u119 119) u123 123) u128 128)⟩,Z4575⟩,⟨⟨Z1082,(R Z5346 u90 90),Z1082,Z1082⟩,⟨Z2257,Z6340,Z2257,Z2257⟩,Z3568,(R Z4832 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4980 u14 14) u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1563,Z5606,Z1563,Z1563⟩,⟨(R u116 Z2602 116),(R Z6692 u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3859⟩,⟨⟨(R u1 Z395 1),(R Z5072 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1762,Z5746,Z1762,Z1762⟩,⟨(R u121 Z2958 121),(R (R Z6988 u88 88) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4187 u84 84)⟩,⟨⟨Z882,Z5241,Z882,Z882⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6004,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3359,(R Z7591 u28 28),Z3359,Z3359⟩,Z4732⟩,⟨⟨(R u7 Z1135 7),(R Z5368 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2318,(R Z6406 u88 88),Z2318,Z2318⟩,Z3620,(R Z4864 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5000 u14 14) u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5662,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6783 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3881⟩,⟨⟨(R (R Z571 u11 11) u28 28),(R Z5114 u84 84),(R (R Z571 u11 11) u28 28),(R (R Z571 u11 11) u28 28)⟩,⟨Z1827,Z5781,Z1827,Z1827⟩,⟨(R u57 Z3029 57),(R (R Z7118 u28 28) u88 88),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4291 u90 90)⟩,⟨⟨Z940,Z5267,Z940,Z940⟩,⟨(R u104 Z2078 104),Z6080,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3441,(R (R Z7708 u88 88) u108 108),Z3441,Z3441⟩,(R (R Z4751 u76 76) u84 84)⟩,⟨⟨Z1203,(R Z5397 u90 90),Z1203,Z1203⟩,⟨Z2403,Z6472,Z2403,Z2403⟩,Z3677,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4931 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 (R u75 Z1375 75) 91),Z5527,(R u91 (R u75 Z1375 75) 91),(R u91 (R u75 Z1375 75) 91)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6560 u28 28),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3762⟩,⟨⟨(R u7 Z308 7),(R (R (R Z5032 u14 14) u78 78) u109 109),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u65 Z1701 65),Z5696,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2780 62),(R (R Z6847 u28 28) u119 119),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z4077 u14 14) u78 78)⟩,⟨⟨Z778,(R (R Z5168 u84 84) u109 109),Z778,Z778⟩,⟨Z1903,Z5842,Z1903,Z1903⟩,⟨(R u126 Z3205 126),(R Z7419 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4476⟩,⟨⟨Z1056,Z5306,Z1056,Z1056⟩,⟨(R Z2185 u108 108),Z6268,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3525,(R (R Z7839 u108 108) u119 119),Z3525,Z3525⟩,(R (R Z4789 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1484,(R Z5564 u109 109),Z1484,Z1484⟩,⟨(R u121 Z2550 121),Z6620,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3811⟩,⟨⟨(R u7 Z336 7),(R (R Z5053 u14 14) u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1740,(R Z5727 u109 109),Z1740,Z1740⟩,⟨(R u57 Z2941 57),Z6894,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4107 u14 14) u78 78)⟩,⟨⟨(R u65 Z840 65),(R Z5202 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1963 104),Z5972,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3322,(R (R Z7530 u28 28) u119 119),Z3322,Z3322⟩,(R Z4635 u109 109)⟩,⟨⟨(R Z1101 u30 30),(R Z5352 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2261,Z6356,Z2261,Z2261⟩,Z3591,(R Z4842 u76 76)⟩⟩,⟨⟨⟨Z159,(R (R Z4985 u14 14) u78 78),Z159,Z159⟩,⟨(R u91 Z1580 91),Z5616,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2634 u52 52),Z6713,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3863⟩,⟨⟨Z460,(R (R Z5078 u84 84) u90 90),Z460,Z460⟩,⟨Z1771,(R Z5761 u109 109),Z1771,Z1771⟩,⟨(R u121 Z2962 121),(R Z7018 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4211⟩,⟨⟨Z897,Z5248,Z897,Z897⟩,⟨(R u71 Z2021 71),Z6020,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3378,(R Z7601 u108 108),Z3378,Z3378⟩,(R (R (R Z4737 u14 14) u76 76) u78 78)⟩,⟨⟨(R u7 Z1143 7),(R (R Z5374 u90 90) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2348,Z6416,Z2348,Z2348⟩,Z3637,(R (R Z4879 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5005 u14 14) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1638,Z5667,Z1638,Z1638⟩,⟨Z2720,(R Z6795 u88 88),Z2720,Z2720⟩,(R (R (R Z3975 u14 14) u76 76) u78 78)⟩,⟨⟨(R Z620 u14 14),(R Z5127 u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u116 Z1847 116),Z5788,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7141 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4379⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5272,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u121 Z2117 121),Z6108,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3447,(R (R Z7744 u28 28) u108 108),Z3447,Z3447⟩,(R (R (R Z4760 u76 76) u84 84) u109 109)⟩,⟨⟨Z1235,(R Z5406 u90 90),Z1235,Z1235⟩,⟨Z2417,(R (R Z6494 u28 28) u88 88),Z2417,Z2417⟩,Z3712,(R (R (R Z4910 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4936 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 (R u75 Z1384 75) 91),(R Z5534 u109 109),(R u91 (R u75 Z1384 75) 91),(R u91 (R u75 Z1384 75) 91)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6576,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3778⟩,⟨⟨(R u7 Z315 7),(R (R Z5037 u14 14) u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1712,Z5703,Z1712,Z1712⟩,⟨(R u62 Z2792 62),Z6863,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4084 u14 14) u78 78)⟩,⟨⟨Z783,(R Z5176 u84 84),Z783,Z783⟩,⟨(R Z1922 u109 109),Z5852,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z3211,(R (R Z7449 u28 28) u108 108),Z3211,Z3211⟩,(R Z4523 u109 109)⟩,⟨⟨Z1070,(R Z5330 u90 90),Z1070,Z1070⟩,⟨(R u107 (R u75 Z2228 75) 107),Z6300,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,Z3534,(R (R Z4794 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4969 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1499,Z5579,Z1499,Z1499⟩,⟨Z2579,(R Z6640 u108 108),Z2579,Z2579⟩,Z3823⟩,⟨⟨(R u7 Z342 7),(R Z5061 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1752,Z5733,Z1752,Z1752⟩,⟨(R u57 Z2945 57),(R Z6900 u119 119),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4117 u14 14) u78 78)⟩,⟨⟨(R u65 Z849 65),Z5222,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1977,Z5980,Z1977,Z1977⟩,⟨Z3333,(R Z7548 u108 108),Z3333,Z3333⟩,Z4656⟩,⟨⟨Z1119,(R Z5357 u90 90),Z1119,Z1119⟩,⟨(R Z2267 u43 43),(R Z6364 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3608,(R Z4848 u76 76)⟩⟩,⟨⟨⟨Z163,(R (R Z4990 u14 14) u78 78),Z163,Z163⟩,⟨(R u91 Z1586 91),Z5648,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2649 116),Z6724,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3873⟩,⟨⟨(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90),(R (R Z5087 u84 84) u90 90),(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90),(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90)⟩,⟨(R Z1790 u43 43),(R Z5767 u109 109),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7073,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4227⟩,⟨⟨(R Z913 u84 84),Z5256,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z2067 104),Z6044,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3386,(R (R Z7639 u88 88) u108 108),Z3386,Z3386⟩,(R (R (R Z4741 u14 14) u76 76) u78 78)⟩,⟨⟨(R u7 Z1149 7),(R Z5378 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 Z2360 62),(R Z6436 u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3645,(R Z4884 u76 76)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z5010 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z5680 u109 109),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z2731,(R Z6808 u28 28),Z2731,Z2731⟩,(R Z4024 u76 76)⟩,⟨⟨(R (R (R Z651 u73 73) u79 79) u109 109),(R Z5133 u84 84),(R (R (R Z651 u73 73) u79 79) u109 109),(R (R (R Z651 u73 73) u79 79) u109 109)⟩,⟨(R u104 Z1857 104),(R Z5821 u109 109),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7322 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4399⟩,⟨⟨Z982,(R Z5285 u109 109),Z982,Z982⟩,⟨Z2141,Z6138,Z2141,Z2141⟩,⟨Z3489,(R (R Z7758 u28 28) u119 119),Z3489,Z3489⟩,(R (R Z4768 u76 76) u90 90)⟩,⟨⟨(R u121 (R u91 Z1274 91) 121),(R Z5414 u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2427 u43 43),(R Z6506 u88 88),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3733,(R (R (R Z4915 u14 14) u78 78) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24737 ok24737)
