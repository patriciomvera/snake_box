import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s35336 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008926172627337306) (lf 90117) (lf 90117)) (node (lf 100067236438178) (lf 9150485875051465343020) (lf 100067236438178) (lf 100067236438178)) (node (lf 99740291179273090748661770) (lf 134699570413580) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140754603163886) (lf 936849888569327652) (lf 140754603163886) (lf 140754603163886))) (node (node (lf 1155211) (lf 14227767336) (lf 1155211) (lf 1155211)) (node (lf 1369129474381414416) (lf 1035944469373550644) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 8265082710607389065360) (lf 1103496268921569316) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3260715)) (node (node (lf 12013756563) (lf 136352327729216) (lf 12013756563) (lf 12013756563)) (node (lf 9224218816401005428890) (lf 9371954898024021098554) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345375905) (lf 138001460543550) (lf 141302345375905) (lf 141302345375905)) (lf 3391835)) (node (node (lf 6375596059) (lf 116553870114856) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 1035947768177016922) (lf 5033746499) (lf 5033746499)) (node (lf 17114718415) (lf 6051198665889813790732) (lf 17114718415) (lf 17114718415)) (lf 12482723847))) (node (node (node (lf 1597579) (lf 10200973336) (lf 1597579) (lf 1597579)) (node (lf 10994736873683535806474) (lf 9371900847131911159852) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12248998395249496195084) (lf 1130517865612050452) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 3227907) (lf 7453367402570055188518) (lf 3227907) (lf 3227907))) (node (node (lf 918828891648401546) (lf 125355869110316) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12282388643) (lf 1117019159478976564) (lf 12282388643) (lf 12282388643)) (node (lf 2040033) (lf 1130514568285077542) (lf 2040033) (lf 2040033)) (lf 3424567)) (node (node (lf 1253523) (lf 136353133035596) (lf 1253523) (lf 1253523)) (node (lf 11732696719070832541726) (lf 1144019866924957760) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 6778560549) (lf 138002668585030) (lf 6778560549) (lf 6778560549)) (lf 3424615)) (node (node (lf 87046201075363972919787536) (lf 918844280247222312) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97926681115941660810297348) (lf 1144050653250650218) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 974899) (lf 7453232280287582666764) (lf 974899) (lf 974899)) (lf 15436177510))) (node (node (node (lf 10000343173) (lf 1026904284635398168) (lf 10000343173) (lf 10000343173)) (node (lf 3288703013) (lf 900819985864507444) (lf 3288703013) (lf 3288703013)) (node (lf 1695823) (lf 1103472079396962336) (lf 1695823) (lf 1695823)) (node (lf 3326217) (lf 130854232637510) (lf 3326217) (lf 3326217))) (node (node (lf 1695919) (lf 16643981364) (lf 1695919) (lf 1695919)) (node (lf 101717107957927) (lf 918834386655871030) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558295504352788506) (lf 138000118562858) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375425)) (node (node (lf 12416458905) (lf 126458870415456) (lf 12416458905) (lf 12416458905)) (node (lf 140200551833759) (lf 8265123241897275113548) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892581) (lf 6051162634893771505672) (lf 1892581) (lf 1892581)) (lf 3473779)) (node (node (lf 2886000675) (lf 1117012562409111592) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 1130507969201946632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121147447) (lf 6494019607249497178132) (lf 8121147447) (lf 8121147447)) (lf 954857688331354156))) (node (node (node (lf 22541666230281) (lf 9150503878454858579992) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702695) (lf 105560230330420) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 137999447474208) (lf 1712209) (lf 1712209)) (lf 3277083)) (node (node (lf 14026940557) (lf 112162668904506) (lf 14026940557) (lf 14026940557)) (node (lf 136352328261784) (lf 9150449853951027707962) (lf 136352328261784) (lf 136352328261784)) (node (lf 69825364451407) (lf 134702926594110) (lf 69825364451407) (lf 69825364451407)) (lf 3162443)) (node (node (lf 10404224882845061103626) (lf 837764092583575592) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691323553) (lf 1117004865827848268) (lf 106115691323553) (lf 106115691323553)) (node (lf 876645) (lf 6494019600652427411464) (lf 876645) (lf 876645)) (lf 3473791)) (node (node (lf 55528894341157) (lf 94565113954348) (lf 55528894341157) (lf 55528894341157)) (node (lf 1477224663142137864) (lf 1130491476795719692) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2056413) (lf 828752502127362080) (lf 2056413) (lf 2056413)) (lf 981886982677020730)))) (node (node (node (node (lf 286731) (lf 1144034160575987719) (lf 286731) (lf 286731)) (node (lf 1035927981531652258) (lf 8265060173910305767468) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410282221763) (lf 1130488178797658132) (lf 120410282221763) (lf 120410282221763)) (node (lf 17249067257) (lf 7674728330355460833316) (lf 17249067257) (lf 17249067257))) (node (node (lf 1155085) (lf 868392) (lf 1155085) (lf 1155085)) (node (lf 12953460911) (lf 119853881704500) (lf 12953460911) (lf 12953460911)) (node (lf 186922681647124) (lf 1103512761596231716) (lf 186922681647124) (lf 186922681647124)) (lf 3211569)) (node (node (lf 46732801122309) (lf 119860189937736) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953559213) (lf 9371981919621785370682) (lf 12953559213) (lf 12953559213)) (node (lf 7181475939) (lf 138001460740158) (lf 7181475939) (lf 7181475939)) (lf 3293535)) (node (node (lf 12819112095) (lf 139646432870440) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 1144034160576118874) (lf 15235326147) (lf 15235326147)) (node (lf 1144045712428351662) (lf 828743704692031500) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 12886040640))) (node (node (node (lf 873787397950750852) (lf 109961363914776) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 102815948431523) (lf 981879283881033772) (lf 102815948431523) (lf 102815948431523)) (node (lf 121509793849541) (lf 1130493676758532122) (lf 121509793849541) (lf 121509793849541)) (node (lf 3318163) (lf 101166881488944) (lf 3318163) (lf 3318163))) (node (node (lf 647175) (lf 139649520484396) (lf 647175) (lf 647175)) (node (lf 837769598262853778) (lf 1144050653250650164) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 2039961) (lf 137999850127398) (lf 2039961) (lf 2039961)) (lf 3359035)) (node (node (lf 1499295) (lf 125358553464916) (lf 1499295) (lf 1499295)) (node (lf 140200686117051) (lf 9150539933640156676168) (lf 140200686117051) (lf 140200686117051)) (node (lf 125909316706469) (lf 138004682096710) (lf 125909316706469) (lf 125909316706469)) (lf 3457387)) (node (node (lf 123708011454617) (lf 1144024264971190312) (lf 123708011454617) (lf 123708011454617)) (node (lf 125907840311491) (lf 1103469878763061256) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056437) (lf 855785093665898508) (lf 2056437) (lf 2056437)) (lf 16643981323))) (node (node (node (lf 11074117765) (lf 1008889885857579032) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059301) (lf 100062672109620) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449747535) (lf 1130496975696117792) (lf 7449747535) (lf 7449747535)) (node (lf 3326221) (lf 7674728344649111994430) (lf 3326221) (lf 3326221))) (node (node (lf 2214731789) (lf 109963377180726) (lf 2214731789) (lf 2214731789)) (node (lf 12416639143) (lf 8265123229802647207990) (lf 12416639143) (lf 12416639143)) (node (lf 1126020867820175514) (lf 1103486374122078256) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3522881)) (node (node (lf 1515673) (lf 126459138850916) (lf 1515673) (lf 1515673)) (node (lf 9371810785588751483038) (lf 9150566957436944203852) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16711999689) (lf 6051198663690790535176) (lf 16711999689) (lf 16711999689)) (lf 3424633)) (node (node (lf 15235063971) (lf 1035953265466703912) (lf 15235063971) (lf 15235063971)) (node (lf 43435608825923) (lf 137997836664840) (lf 43435608825923) (lf 43435608825923)) (node (lf 2039929) (lf 101165002440724) (lf 2039929) (lf 2039929)) (lf 100064886702132))) (node (node (node (lf 79791760605864921497911300) (lf 9371927857734559154200) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819226795) (lf 109958276907060) (lf 12819226795) (lf 12819226795)) (node (lf 12396576851988690042896) (lf 1130496975964553252) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3277089)) (node (node (lf 11879587985) (lf 125356808634426) (lf 11879587985) (lf 11879587985)) (node (lf 1414164371814629402) (lf 9371846811632964010042) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12913288357932668928030) (lf 16845832262) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3391821)) (node (node (lf 120407194820755) (lf 954857684640038952) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115557105825) (lf 9371927890719907987540) (lf 106115557105825) (lf 106115557105825)) (node (lf 827437) (lf 882806691161735176) (lf 827437) (lf 827437)) (lf 10200743947)) (node (node (lf 94569074278532) (lf 7822239236948668891180) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490495625) (lf 1130494775330652172) (lf 13490495625) (lf 13490495625)) (node (lf 2105533) (lf 882806692772347936) (lf 2105533) (lf 2105533)) (lf 102263910383674)))) (node (node (node (node (lf 548899) (lf 125351439925259) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 9150503889449974857772) (lf 26940786647049) (lf 26940786647049)) (node (lf 981896882577490058) (lf 1130494775867523092) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2105593) (lf 828759099599880230) (lf 2105593) (lf 2105593))) (node (node (lf 9887797121270329483274) (lf 100067101294636) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12953460881) (lf 1035951066443415604) (lf 12953460881) (lf 12953460881)) (node (lf 14832803989) (lf 134702523793446) (lf 14832803989) (lf 14832803989)) (lf 3375413)) (node (node (lf 117108257235077) (lf 136352864600136) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356244511) (lf 8265060184905422045248) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504023779) (lf 1103496271069052996) (lf 15504023779) (lf 15504023779)) (lf 3440993)) (node (node (lf 1318945) (lf 981886979388424232) (lf 1318945) (lf 1318945)) (node (lf 46734143692867) (lf 9150621011627589025888) (lf 46734143692867) (lf 46734143692867)) (node (lf 16040730801) (lf 7453151215494289850380) (lf 16040730801) (lf 16040730801)) (lf 14228217940))) (node (node (node (lf 2483101701) (lf 123155503644696) (lf 2483101701) (lf 2483101701)) (node (lf 837764100167843978) (lf 1026915280154820652) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724033677) (lf 138001058578458) (lf 114912724033677) (lf 114912724033677)) (node (lf 3514795) (lf 909831590682116158) (lf 3514795) (lf 3514795))) (node (node (lf 1302673) (lf 13422362676) (lf 1302673) (lf 1302673)) (node (lf 169328347742228) (lf 9150422830154240180278) (lf 169328347742228) (lf 169328347742228)) (node (lf 16711852185) (lf 134702523826218) (lf 16711852185) (lf 16711852185)) (lf 3506491)) (node (node (lf 153933775577108) (lf 139652204838996) (lf 153933775577108) (lf 153933775577108)) (node (lf 140200686117039) (lf 9371981927318366765128) (lf 140200686117039) (lf 140200686117039)) (node (lf 61029808136231) (lf 138002266046538) (lf 61029808136231) (lf 61029808136231)) (lf 3244399)) (node (node (lf 1008911880453079192) (lf 1117004865827602472) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 112713432342661) (lf 1103473177297993736) (lf 112713432342661) (lf 112713432342661)) (node (lf 2056371) (lf 936849886958714892) (lf 2056371) (lf 2056371)) (lf 94560953106443))) (node (node (node (lf 13221798021) (lf 8043618169236979400728) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511117) (lf 1026922976333217844) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 1130507970812559392) (lf 6375989319) (lf 6375989319)) (node (lf 3260687) (lf 1071964470836445252) (lf 3260687) (lf 3260687))) (node (node (lf 3288473609) (lf 123157516910646) (lf 3288473609) (lf 3288473609)) (node (lf 855785096552530086) (lf 1026920777712959542) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14832853197) (lf 134701986136112) (lf 14832853197) (lf 14832853197)) (lf 3227973)) (node (node (lf 12416393365) (lf 15435907174) (lf 12416393365) (lf 12416393365)) (node (lf 35738356162593) (lf 1008918473831350348) (lf 35738356162593) (lf 35738356162593)) (node (lf 136354878750920) (lf 828750301493461000) (lf 136354878750920) (lf 136354878750920)) (lf 3539321)) (node (node (lf 12013887651) (lf 139646433312808) (lf 12013887651) (lf 12013887651)) (node (lf 12027736542807803314182) (lf 134699301978120) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 25233924214) (lf 7453367392674450538516) (lf 25233924214) (lf 25233924214)) (lf 123154631229492))) (node (node (node (lf 109960827576452) (lf 1143997876692402200) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040583343) (lf 1008918473160097844) (lf 16040583343) (lf 16040583343)) (node (lf 14027448525) (lf 138001058660388) (lf 14027448525) (lf 14027448525)) (lf 3227943)) (node (node (lf 1204243) (lf 139650460008506) (lf 1204243) (lf 1204243)) (node (lf 105016045559963) (lf 918836585679126586) (lf 105016045559963) (lf 105016045559963)) (node (lf 193520556818512) (lf 138002669437008) (lf 193520556818512) (lf 193520556818512)) (lf 3244369)) (node (node (lf 981871590588432522) (lf 1035922479140667432) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9445602264933595545776) (lf 1144030862041235540) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 69826438324327) (lf 1071957875511640072) (lf 69826438324327) (lf 69826438324327)) (lf 11543085067)) (node (node (lf 125355869642884) (lf 7527109346167288709164) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027399305) (lf 1130507969470382092) (lf 14027399305) (lf 14027399305)) (node (lf 1153058959936684220) (lf 101165807943712) (lf 1153058959936684220) (lf 1153058959936684220)) (lf 1144019866924613643)))) (node (node (node (node (lf 1335429) (lf 139646433312779) (lf 1335429) (lf 1335429)) (node (lf 1333091880732491784) (lf 8412670155297269645356) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 44535388921869) (lf 138001058529300) (lf 44535388921869) (lf 44535388921869)) (node (lf 17248821441) (lf 909828290939273254) (lf 17248821441) (lf 17248821441))) (node (node (lf 112711552835717) (lf 112161729380396) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959857203) (lf 1035953265466703924) (lf 3959857203) (lf 3959857203)) (node (lf 1745097) (lf 1103489671985922086) (lf 1745097) (lf 1745097)) (lf 3506485)) (node (node (lf 954846693886673028) (lf 123158993305676) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216705591) (lf 954868681233039424) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007331) (lf 1103512763743715396) (lf 15504007331) (lf 15504007331)) (lf 3375461)) (node (node (lf 53330676293649) (lf 1116994970222805032) (lf 53330676293649) (lf 53330676293649)) (node (lf 46734143692805) (lf 9372063005305799114848) (lf 46734143692805) (lf 46734143692805)) (node (lf 17248690353) (lf 7453178237092054122508) (lf 17248690353) (lf 17248690353)) (lf 15033171979))) (node (node (node (lf 4630618117) (lf 136349643374616) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 9371981911925203976236) (lf 26941055131661) (lf 26941055131661)) (node (lf 936861435992506508) (lf 1130514567479771162) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3211529) (lf 909834889216999492) (lf 3211529) (lf 3211529))) (node (node (lf 1433739) (lf 15033172020) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578662) (lf 9150449851752004452406) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 1130511270018580522) (lf 52232909840411) (lf 52232909840411)) (lf 3244351)) (node (node (lf 10268876937) (lf 14630600794) (lf 10268876937) (lf 10268876937)) (node (lf 140200551866551) (lf 8486457149184428113996) (lf 140200551866551) (lf 140200551866551)) (node (lf 16040911075) (lf 138002668699728) (lf 16040911075) (lf 16040911075)) (lf 3482023)) (node (node (lf 1335331) (lf 1144030862041055272) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 1130500272620437512) (lf 125907840311429) (lf 125907840311429)) (node (lf 2007269) (lf 6493992585651732906004) (lf 2007269) (lf 2007269)) (lf 136348770959400))) (node (node (node (lf 581639) (lf 864774698452910104) (lf 581639) (lf 581639)) (node (lf 846773498580123788) (lf 918839882200645684) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027448523) (lf 137999447277600) (lf 14027448523) (lf 14027448523)) (lf 3490073)) (node (node (lf 5436219409) (lf 136351656640566) (lf 5436219409) (lf 5436219409)) (node (lf 136902151184537) (lf 9372062982216054931510) (lf 136902151184537) (lf 136902151184537)) (node (lf 1008927827197329612) (lf 1130517867491098672) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3260743)) (node (node (lf 12416393353) (lf 17046683754) (lf 12416393353) (lf 12416393353)) (node (lf 106115691421857) (lf 9371972922318135263308) (lf 106115691421857) (lf 106115691421857)) (node (lf 7181262891) (lf 7231862342004387381256) (lf 7181262891) (lf 7181262891)) (lf 3359103)) (node (node (lf 29140078370853) (lf 954857684640104492) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453701) (lf 1103463281961631756) (lf 44535120453701) (lf 44535120453701)) (node (lf 2089211) (lf 828752501724708890) (lf 2089211) (lf 2089211)) (lf 139646432870411))) (node (node (node (lf 106507) (lf 12482723880) (lf 106507) (lf 106507)) (node (lf 26941055115281) (lf 1117004865827602484) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085556881) (lf 134701180829732) (lf 123709085556881) (lf 123709085556881)) (lf 3457321)) (node (node (lf 10403094675) (lf 123158187999296) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 8486484160886587736122) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101304993) (lf 138004682702958) (lf 15101304993) (lf 15101304993)) (lf 3424597)) (node (node (lf 2214846491) (lf 100059182432296) (lf 2214846491) (lf 2214846491)) (node (lf 9445602263833815416992) (lf 1008926170412744794) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1648386740300103758) (lf 936823495592640520) (lf 1648386740300103758) (lf 1648386740300103758)) (lf 1138740)) (node (node (lf 10846928731713944436742) (lf 9371783753541599313964) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 50033081278531) (lf 137998105100300) (lf 50033081278531) (lf 50033081278531)) (node (lf 1720444884563640382) (lf 855785095276511268) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 112159515033676))))) (node (node (node (node (node (lf 155653) (lf 1026940568519524363) (lf 155653) (lf 155653)) (node (lf 126455515504802) (lf 9371846803936382615596) (lf 126455515504802) (lf 126455515504802)) (node (lf 99740291233317385788735498) (lf 137998105296908) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1153061709118554302) (lf 101166076379172) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1269899) (lf 14630469672) (lf 1269899) (lf 1269899)) (node (lf 1369129474381381648) (lf 116555346772020) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 6107603027) (lf 1130517866685792292) (lf 6107603027) (lf 6107603027)) (lf 3309867)) (node (node (lf 1220629) (lf 139650862661696) (lf 1220629) (lf 1220629)) (node (lf 9224227823600260169882) (lf 1026922976736215098) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214430625952) (lf 1130514569895690302) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3440987)) (node (node (lf 6375858207) (lf 123151745187880) (lf 6375858207) (lf 6375858207)) (node (lf 5570617411) (lf 9150621008329054142554) (lf 5570617411) (lf 5570617411)) (node (lf 17114718383) (lf 6124985642184786214924) (lf 17114718383) (lf 17114718383)) (lf 12482723851))) (node (node (node (lf 1335443) (lf 100065759117336) (lf 1335443) (lf 1335443)) (node (lf 10994736881380184383498) (lf 8265123224305089069100) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 114912724082885) (lf 137998642167828) (lf 114912724082885) (lf 114912724082885)) (node (lf 3252619) (lf 828759099868315690) (lf 3252619) (lf 3252619))) (node (node (lf 918828891447050372) (lf 126455380754476) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282388627) (lf 1144040757645852724) (lf 12282388627) (lf 12282388627)) (node (lf 1843353) (lf 1103496269055787046) (lf 1843353) (lf 1843353)) (lf 3473719)) (node (node (lf 1302681) (lf 139651667968076) (lf 1302681) (lf 1302681)) (node (lf 106115691405495) (lf 9372062987713613070400) (lf 106115691405495) (lf 106115691405495)) (node (lf 1603336999258325028) (lf 16442441798) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457383)) (node (node (lf 106113677910169) (lf 954873077803057192) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681115943860034904068) (lf 1130480481410842632) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 811091) (lf 828755799320117260) (lf 811091) (lf 811091)) (lf 868359))) (node (node (node (lf 11074084997) (lf 83569997578264) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 981884780365135924) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 1130493677161185312) (lf 5436465227) (lf 5436465227)) (node (lf 3178765) (lf 936859785516154954) (lf 3178765) (lf 3178765))) (node (node (lf 927837191354318986) (lf 17046683700) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12416639155) (lf 9150503894947532996662) (lf 12416639155) (lf 12416639155)) (node (lf 121510733373595) (lf 1130534359763107882) (lf 121510733373595) (lf 121510733373595)) (lf 3408193)) (node (node (lf 1319065) (lf 15033253984) (lf 1319065) (lf 1319065)) (node (lf 7084410014100092207262) (lf 8412697194487219961932) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16711999717) (lf 6272523563778688778248) (lf 16711999717) (lf 16711999717)) (lf 3252619)) (node (node (lf 11208532131) (lf 1144034160575987752) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 1103489669972656136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523800679) (lf 828759098391920660) (lf 8523800679) (lf 8523800679)) (lf 1026915279751708683))) (node (node (node (lf 40134926082057) (lf 8486457120597125791768) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819243183) (lf 1144019866924613684) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412361) (lf 1130534359092019232) (lf 53331750412361) (lf 53331750412361)) (lf 3293467)) (node (node (lf 10805715081) (lf 116560715481146) (lf 10805715081) (lf 10805715081)) (node (lf 1531963) (lf 9371810782835944980538) (lf 1531963) (lf 1531963)) (node (lf 69825364451359) (lf 138001461477438) (lf 69825364451359) (lf 69825364451359)) (lf 3195211)) (node (node (lf 10404368998033136959498) (lf 864785690750451752) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 141300197744801) (lf 1144026463994724428) (lf 141300197744801) (lf 141300197744801)) (node (lf 876621) (lf 7674611221371986198536) (lf 876621) (lf 876621)) (lf 3506559)) (node (node (lf 88255274378863047984037892) (lf 1116987273641361452) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399365) (lf 1103472078054785036) (lf 14027399365) (lf 14027399365)) (node (lf 2056381) (lf 7231862355198526914592) (lf 2056381) (lf 2056381)) (lf 1008908577555300359)))) (node (node (node (node (lf 548875) (lf 1144034161448697946) (lf 548875) (lf 548875)) (node (lf 26940786663461) (lf 8412634126500250615852) (lf 26940786663461) (lf 26940786663461)) (node (lf 8043708269824413548682) (lf 1130491477332590612) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2105599) (lf 882795693226885156) (lf 2105599) (lf 2105599))) (node (node (lf 9887652990688889487364) (lf 16643981352) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 106114751766673) (lf 1117012562409111604) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531270608053633044) (lf 1130534359360454692) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244337)) (node (node (lf 10182836929063844724740) (lf 125357748158536) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105565801365676) (lf 1116994970223198266) (lf 105565801365676) (lf 105565801365676)) (node (lf 7181492323) (lf 1130534361105285182) (lf 7181492323) (lf 7181492323)) (lf 3318163)) (node (node (lf 1302683) (lf 1026920777309929512) (lf 1302683) (lf 1302683)) (node (lf 15235375299) (lf 9372063002007264231514) (lf 15235375299) (lf 15235375299)) (node (lf 2105583) (lf 7010429357724455305228) (lf 2105583) (lf 2105583)) (lf 13690830859))) (node (node (node (lf 1089541) (lf 112160387203096) (lf 1089541) (lf 1089541)) (node (lf 6862972516324592599178) (lf 8412724198492798189612) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 1130494776270176282) (lf 112713566560397) (lf 112713566560397)) (node (lf 3350935) (lf 936849889374634032) (lf 3350935) (lf 3350935))) (node (node (lf 647199) (lf 12214255668) (lf 647199) (lf 647199)) (node (lf 169328347856932) (lf 8043618185729653817398) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101239497) (lf 1103512761730449446) (lf 15101239497) (lf 15101239497)) (lf 3391803)) (node (node (lf 100066162573458) (lf 126458065109076) (lf 100066162573458) (lf 100066162573458)) (node (lf 106115691372719) (lf 9150566955237920948296) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369543845) (lf 1103496271471706186) (lf 15369543845) (lf 15369543845)) (lf 3506539)) (node (node (lf 123708011454609) (lf 954875276826345512) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182403) (lf 1130491476527284232) (lf 125908377182403) (lf 125908377182403)) (node (lf 2007267) (lf 882806691430170636) (lf 2007267) (lf 2007267)) (lf 16644137080))) (node (node (node (lf 13221601413) (lf 1026904284635496472) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 1144014369366392884) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 1130500274231050272) (lf 5302214727) (lf 5302214727)) (node (lf 3162383) (lf 936853181466984510) (lf 3162383) (lf 3162383))) (node (node (lf 3288473613) (lf 112162400469046) (lf 3288473613) (lf 3288473613)) (node (lf 12819292339) (lf 9371927874227233570870) (lf 12819292339) (lf 12819292339)) (node (lf 137453651968154) (lf 1130507971886301232) (lf 137453651968154) (lf 137453651968154)) (lf 3547567)) (node (node (lf 88520954912905) (lf 15301689444) (lf 88520954912905) (lf 88520954912905)) (node (lf 9371810785588483047582) (lf 9371927886321861476428) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 2040037) (lf 6124985639985762959368) (lf 2040037) (lf 2040037)) (lf 3449251)) (node (node (lf 11476983971) (lf 1117018059967332392) (lf 11476983971) (lf 11476983971)) (node (lf 56630151028807) (lf 1130514566271811592) (lf 56630151028807) (lf 56630151028807)) (node (lf 25233924214) (lf 936849887495585812) (lf 25233924214) (lf 25233924214)) (lf 116553870114827))) (node (node (node (lf 79791760605869320014209030) (lf 1026904285038542872) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 16040452267) (lf 1117002666804314164) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502292496) (lf 1103478676735262756) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3195173)) (node (node (lf 14027071633) (lf 126456320278586) (lf 14027071633) (lf 14027071633)) (node (lf 1414164371814563866) (lf 7822338323837052616762) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12913288357382577569822) (lf 134703731900490) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3359055)) (node (node (lf 120409073901723) (lf 981879282806915112) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115288670369) (lf 1008922871877861460) (lf 106115288670369) (lf 106115288670369)) (node (lf 630829) (lf 101164197134344) (lf 630829) (lf 630829)) (lf 10201686040)) (node (node (lf 125355869642914) (lf 8412535047308448284716) (lf 125355869642914) (lf 125355869642914)) (node (lf 13490495625) (lf 1130496974353940492) (lf 13490495625) (lf 13490495625)) (node (lf 2007261) (lf 101165807747104) (lf 2007261) (lf 2007261)) (lf 1116994971498381370)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144039658134208523) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333091880732508196) (lf 9371864818334892130348) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 981897982089117834) (lf 1130496974890811412) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17249018049) (lf 855785095410728998) (lf 17249018049) (lf 17249018049))) (node (node (lf 95117487743109) (lf 102266124582956) (lf 95117487743109) (lf 95117487743109)) (node (lf 864788446912544912) (lf 123152416636980) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295802005) (lf 138001058676774) (lf 14295802005) (lf 14295802005)) (lf 3391797)) (node (node (lf 83572884127876) (lf 139651399532616) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823350956091) (lf 918839884214009920) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789635) (lf 1130517868833275972) (lf 15369789635) (lf 15369789635)) (lf 3490145)) (node (node (lf 53330676293663) (lf 1026922976333217832) (lf 53330676293663) (lf 53330676293663)) (node (lf 46734412161093) (lf 9371981940512506298464) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105553) (lf 7674512144379207122956) (lf 2105553) (lf 2105553)) (lf 14630469639))) (node (node (node (lf 4630585349) (lf 125354526933016) (lf 4630585349) (lf 4630585349)) (node (lf 837765199679471754) (lf 9150611975841031946284) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121510062301325) (lf 1130507970409906202) (lf 121510062301325) (lf 121510062301325)) (node (lf 3547567) (lf 936853188446388286) (lf 3547567) (lf 3547567))) (node (node (lf 1433745) (lf 13690830900) (lf 1433745) (lf 1433745)) (node (lf 1499191) (lf 8043645207327418089526) (lf 1499191) (lf 1499191)) (node (lf 1117015867118911640) (lf 138001058709546) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3522875)) (node (node (lf 153933775577096) (lf 123159932829786) (lf 153933775577096) (lf 153933775577096)) (node (lf 140200686117023) (lf 1117002666804592712) (lf 140200686117023) (lf 140200686117023)) (node (lf 13208400242012121219142) (lf 1103512764146368586) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3285391)) (node (node (lf 1008911880453079184) (lf 1026937269984591912) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377215173) (lf 1130494775062216712) (lf 125908377215173) (lf 125908377215173)) (node (lf 1859763) (lf 828750302298767380) (lf 1859763) (lf 1859763)) (lf 125353654517800))) (node (node (node (lf 7231862348606289805445) (lf 837753100688637976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460010125) (lf 1035930175722176564) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 1103489671583268896) (lf 7449731143) (lf 7449731143)) (node (lf 3293455) (lf 1071967769371164742) (lf 3293455) (lf 3293455))) (node (node (lf 5435957257) (lf 125356540198966) (lf 5435957257) (lf 5435957257)) (node (lf 106115288719513) (lf 9371981917422762115126) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305045) (lf 138000521019440) (lf 15101305045) (lf 15101305045)) (lf 3162439)) (node (node (lf 101715631349897) (lf 136354877866086) (lf 101715631349897) (lf 101715631349897)) (node (lf 175926223028272) (lf 9150593979034708475980) (lf 175926223028272) (lf 175926223028272)) (node (lf 7449960523) (lf 6272631650169745866760) (lf 7449960523) (lf 7449960523)) (lf 3187075)) (node (node (lf 15235113123) (lf 819749693805723692) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106405347334) (lf 137997836861448) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 3080313) (lf 7674728321559367811092) (lf 3080313) (lf 3080313)) (lf 125351036878859))) (node (node (node (lf 109961364447364) (lf 11543085096) (lf 109961364447364) (lf 109961364447364)) (node (lf 8781505959783715651750) (lf 1026932871938015284) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206735) (lf 1103486373316771876) (lf 15101206735) (lf 15101206735)) (lf 3260711)) (node (node (lf 1812111379) (lf 112163071557696) (lf 1812111379) (lf 1812111379)) (node (lf 103916399583387) (lf 9150503897146556252218) (lf 103916399583387) (lf 103916399583387)) (node (lf 193520556818464) (lf 16443179102) (lf 193520556818464) (lf 193520556818464)) (lf 3293521)) (node (node (lf 981886983751221386) (lf 94565113888808) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9445602264933595545760) (lf 9372062998708729348180) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61030076833871) (lf 7231979435594699227144) (lf 61030076833871) (lf 61030076833871)) (lf 11543863340)) (node (node (lf 1368103) (lf 8043618180232095678508) (lf 1368103) (lf 1368103)) (node (lf 1646729) (lf 1103489670241091596) (lf 1646729) (lf 1646729)) (node (lf 2089087) (lf 828753601907441700) (lf 2089087) (lf 2089087)) (lf 918844284475113544)))) (node (node (node (node (lf 1597573) (lf 1144050654123114616) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 8486457131592242069548) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 1130507970007253012) (lf 42336231399437) (lf 42336231399437)) (node (lf 3162371) (lf 936849888703545382) (lf 3162371) (lf 3162371))) (node (node (lf 774698310208405636) (lf 116559775957036) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3557187619) (lf 125351439925300) (lf 3557187619) (lf 3557187619)) (node (lf 2040021) (lf 1130511269750145062) (lf 2040021) (lf 2040021)) (lf 3522869)) (node (node (lf 116558232961156) (lf 125358016593996) (lf 116558232961156) (lf 116558232961156)) (node (lf 11732417495893935570974) (lf 8265123235300205346880) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1035953273856082082) (lf 1130534361507938372) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3457381)) (node (node (lf 10625612834976808763408) (lf 1144016568389681192) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 55531042086981) (lf 1117018059967381604) (lf 55531042086981) (lf 55531042086981)) (node (lf 140753461969072) (lf 828750301761896460) (lf 140753461969072) (lf 140753461969072)) (lf 15301640199))) (node (node (node (lf 2483200005) (lf 139648178307096) (lf 2483200005) (lf 2483200005)) (node (lf 3288703019) (lf 1116987273641803820) (lf 3288703019) (lf 3288703019)) (node (lf 990906280989769868) (lf 1130517866014703642) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3227913) (lf 936856486981271620) (lf 3227913) (lf 3227913))) (node (node (lf 1695883) (lf 15301640244) (lf 1695883) (lf 1695883)) (node (lf 1396180759832092722) (lf 9150485880549023481910) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 1558297154224275530) (lf 138000118366250) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3277119)) (node (node (lf 12416393365) (lf 136354072559706) (lf 12416393365) (lf 12416393365)) (node (lf 140200551866543) (lf 954875278302806092) (lf 140200551866543) (lf 140200551866543)) (node (lf 15504007335) (lf 1130534362313244752) (lf 15504007335) (lf 15504007335)) (lf 3359091)) (node (node (lf 2617548835) (lf 1026940568519524392) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 134702523547656) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007253) (lf 828752501322055700) (lf 2007253) (lf 2007253)) (lf 837764092583575559))) (node (node (node (lf 1122313) (lf 8043681219631762702360) (lf 1122313) (lf 1122313)) (node (lf 846771849111306380) (lf 981890277923356724) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040730831) (lf 1130514567882424352) (lf 16040730831) (lf 16040730831)) (lf 3522841)) (node (node (lf 9731940489) (lf 139650191573046) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261814) (lf 8043645209526441345082) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690034767) (lf 134701986332720) (lf 53332690034767) (lf 53332690034767)) (lf 3293511)) (node (node (lf 1269787) (lf 139654620758136) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 1035940071595622476) (lf 106115691389105) (lf 106115691389105)) (node (lf 61030076801067) (lf 738665110377365512) (lf 61030076801067) (lf 61030076801067)) (lf 3383707)) (node (node (lf 55528357437477) (lf 1008900880973856812) (lf 55528357437477) (lf 55528357437477)) (node (lf 40136939708425) (lf 1130484879725854732) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056411) (lf 828753601236353050) (lf 2056411) (lf 2056411)) (lf 981884780365135883))) (node (node (node (lf 221195) (lf 12885426216) (lf 221195) (lf 221195)) (node (lf 35737416572945) (lf 1144026463994478644) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027432081) (lf 137999715713060) (lf 14027432081) (lf 14027432081)) (lf 3162411)) (node (node (lf 12013707411) (lf 125357211287616) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 981886980462428218) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890896033) (lf 1103489673596534846) (lf 123709890896033) (lf 123709890896033)) (lf 3490133)) (node (node (lf 4228128799) (lf 105557411659816) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 9371954915616207143002) (lf 1597507) (lf 1597507)) (node (lf 1648386740300070990) (lf 8781587002582412951560) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 12214255623)) (node (node (lf 10847144904496058220550) (lf 8412580083304722071596) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 58829979639883) (lf 1130514566540247052) (lf 58829979639883) (lf 58829979639883)) (node (lf 1720444884563509310) (lf 882806693040783396) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1117004867103031372))))) (node (node (node (node (node (lf 286725) (lf 119853881704455) (lf 286725) (lf 286725)) (node (lf 126456052375714) (lf 7822338316140471222316) (lf 126456052375714) (lf 126456052375714)) (node (lf 113813212455107) (lf 1103512759985618956) (lf 113813212455107) (lf 113813212455107)) (node (lf 140754603163838) (lf 1071957877390688292) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 1400971) (lf 15033172008) (lf 1400971) (lf 1400971)) (node (lf 106114751783085) (lf 1144030862041055284) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 134701181026340) (lf 1744981) (lf 1744981)) (lf 3326251)) (node (node (lf 46732801122323) (lf 112163608428616) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953559227) (lf 9371972912422530613306) (lf 12953559227) (lf 12953559227)) (node (lf 1859683) (lf 1103496270666399806) (lf 1859683) (lf 1859683)) (lf 3490139)) (node (node (lf 10805829787) (lf 125351036878888) (lf 10805829787) (lf 10805829787)) (node (lf 6644359235) (lf 9371981937213971415130) (lf 6644359235) (lf 6644359235)) (node (lf 140203773452495) (lf 6272559594774731063308) (lf 140203773452495) (lf 140203773452495)) (lf 12483387450))) (node (node (node (lf 1597587) (lf 102264782405656) (lf 1597587) (lf 1597587)) (node (lf 10994736881380117200906) (lf 8412697176895033917484) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510062301387) (lf 1130534358286712852) (lf 121510062301387) (lf 121510062301387)) (node (lf 3260675) (lf 855785096081817648) (lf 3260675) (lf 3260675))) (node (node (lf 253969) (lf 11543593004) (lf 253969) (lf 253969)) (node (lf 12550824099) (lf 136347495776308) (lf 12550824099) (lf 12550824099)) (node (lf 2040009) (lf 1130517866820010022) (lf 2040009) (lf 2040009)) (lf 3506487)) (node (node (lf 1499289) (lf 119860995244116) (lf 1499289) (lf 1499289)) (node (lf 106115691405487) (lf 918844282260521032) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789637) (lf 16845094982) (lf 15369789637) (lf 15369789637)) (lf 3391851)) (node (node (lf 123708011454623) (lf 981894675969933352) (lf 123708011454623) (lf 123708011454623)) (node (lf 112713432342723) (lf 1130484879457419272) (lf 112713432342723) (lf 112713432342723)) (node (lf 679987) (lf 7453250294686092181516) (lf 679987) (lf 679987)) (lf 868363))) (node (node (node (lf 13221568645) (lf 774702702281457688) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511147) (lf 1008906378532012084) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436465223) (lf 1103473178908606496) (lf 5436465223) (lf 5436465223)) (node (lf 3195149) (lf 114361558089808) (lf 3195149) (lf 3195149))) (node (node (lf 1187857) (lf 102266795671606) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 8486457137089800208438) (lf 105015777091751) (lf 105015777091751)) (node (lf 137453719216330) (lf 134702523875376) (lf 137453719216330) (lf 137453719216330)) (lf 3440961)) (node (node (lf 12416393353) (lf 136354475212896) (lf 12416393353) (lf 12416393353)) (node (lf 9371810785588751548590) (lf 8486484170782192386124) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 2040039) (lf 6493884492663606050824) (lf 2040039) (lf 2040039)) (lf 3375481)) (node (node (lf 11476967587) (lf 1026943867054456872) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 1130511267736879112) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8523800631) (lf 855785094202769428) (lf 8523800631) (lf 8523800631)) (lf 94567328989228))) (node (node (node (lf 79790579942186610048679940) (lf 9371900836136794882072) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040468655) (lf 918844280247222324) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 1130494776941264932) (lf 53331750395977) (lf 53331750395977)) (lf 3178785)) (node (node (lf 11879456905) (lf 119859250413626) (lf 11879456905) (lf 11879456905)) (node (lf 34638576050203) (lf 8043681238323460374586) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393756454942) (lf 134703329247300) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293515)) (node (node (lf 10404369013426501148682) (lf 900814488306286632) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 106115557171377) (lf 9372062994310682837068) (lf 106115557171377) (lf 106115557171377)) (node (lf 876589) (lf 828759097586614280) (lf 876589) (lf 876589)) (lf 3539327)) (node (node (lf 125905692565667) (lf 1144008871808237612) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455598217) (lf 1130493675819008012) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105589) (lf 828753601639006240) (lf 2105589) (lf 2105589)) (lf 1026922976333217803)))) (node (node (node (node (lf 286739) (lf 1026943867054456843) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 8486421102795223040044) (lf 22542605918217) (lf 22542605918217)) (node (lf 927853687049044106) (lf 1103472078591655956) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17249067233) (lf 936838887815823396) (lf 17249067233) (lf 17249067233))) (node (node (lf 9887797105876965343236) (lf 17046683688) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12953460909) (lf 1144034160575987764) (lf 12953460909) (lf 12953460909)) (node (lf 186922681532436) (lf 1130496976098770982) (lf 186922681532436) (lf 186922681532436)) (lf 3260721)) (node (node (lf 10182981044251920580612) (lf 126457259802696) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564735) (lf 1144016568390074426) (lf 1564735) (lf 1564735)) (node (lf 6913024067) (lf 134703328313412) (lf 6913024067) (lf 6913024067)) (lf 3342687)) (node (node (lf 12819095707) (lf 100062672109608) (lf 12819095707) (lf 12819095707)) (node (lf 124258371535043) (lf 1026943867457142880) (lf 124258371535043) (lf 124258371535043)) (node (lf 1958097) (lf 7231790286609372577804) (lf 1958097) (lf 1958097)) (lf 14227767303))) (node (node (node (lf 872488965) (lf 116558433779736) (lf 872488965) (lf 872488965)) (node (lf 783720904639398026) (lf 1008900881645305900) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793849485) (lf 1130496975293464602) (lf 121509793849485) (lf 121509793849485)) (node (lf 3449251) (lf 1071957878195994672) (lf 3449251) (lf 3449251))) (node (node (lf 9961593097067841011718) (lf 12482723892) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 169328347856916) (lf 8412553067204515938358) (lf 169328347856916) (lf 169328347856916)) (node (lf 15101239449) (lf 1130534359494672422) (lf 15101239449) (lf 15101239449)) (lf 3440955)) (node (node (lf 1253401) (lf 14227947604) (lf 1253401) (lf 1253401)) (node (lf 106115691372703) (lf 9371927884122838220872) (lf 106115691372703) (lf 106115691372703)) (node (lf 1099004218327990436) (lf 1130517869235929162) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3244397)) (node (node (lf 864779649745617040) (lf 1026932871938015272) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 117111747322053) (lf 1103472077786349576) (lf 117111747322053) (lf 117111747322053)) (node (lf 2007219) (lf 101164465569804) (lf 2007219) (lf 2007219)) (lf 17046683659))) (node (node (node (lf 11074183301) (lf 83569997676568) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511141) (lf 900822184887795764) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989323) (lf 134702523744288) (lf 6375989323) (lf 6375989323)) (node (lf 3211535) (lf 936856480941473860) (lf 3211535) (lf 3211535))) (node (node (lf 5435957261) (lf 116560447045686) (lf 5435957261) (lf 5435957261)) (node (lf 12282388647) (lf 9150593966940080570422) (lf 12282388647) (lf 12282388647)) (node (lf 15101305051) (lf 1103489672657010736) (lf 15101305051) (lf 15101305051)) (lf 3178821)) (node (node (lf 101715094446217) (lf 136354743648356) (lf 101715094446217) (lf 101715094446217)) (node (lf 9371806279240076607646) (lf 8412724216084984234060) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1876169) (lf 6493920521460625080328) (lf 1876169) (lf 1876169)) (lf 3473785)) (node (node (lf 12013854883) (lf 1144039658134208552) (lf 12013854883) (lf 12013854883)) (node (lf 12027628456416746422278) (lf 1103496267042521096) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 25233924214) (lf 101165002637332) (lf 25233924214) (lf 25233924214)) (lf 116557561364532))) (node (node (node (lf 83572548509828) (lf 9150620972045170425880) (lf 83572548509828) (lf 83572548509828)) (node (lf 12819226791) (lf 954875276826345524) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502259728) (lf 1130500274499485732) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3162407)) (node (node (lf 14027202705) (lf 12483117114) (lf 14027202705) (lf 14027202705)) (node (lf 1414162721943142426) (lf 8043699252721969889338) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1843297) (lf 138002266783818) (lf 1843297) (lf 1843297)) (lf 3178833)) (node (node (lf 120409073868947) (lf 1008900880973791272) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197695665) (lf 9150621005030519259220) (lf 141300197695665) (lf 141300197695665)) (node (lf 1639368545190641708) (lf 936849886690279432) (lf 1639368545190641708) (lf 1639368545190641708)) (lf 83565568262155)) (node (node (lf 1026915284114751620) (lf 819749697295401004) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1712329) (lf 1130500272888872972) (lf 1712329) (lf 1712329)) (node (lf 2007229) (lf 909828290536620064) (lf 2007229) (lf 2007229)) (lf 1144016569262653498)))) (node (node (node (node (lf 1138821) (lf 1144040757645852683) (lf 1138821) (lf 1138821)) (node (lf 1333088032240467976) (lf 8043735273822407524396) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1679437) (lf 1130500273425743892) (lf 1679437) (lf 1679437)) (node (lf 2105569) (lf 882806693175001126) (lf 2105569) (lf 2105569))) (node (node (lf 112709673787525) (lf 105564659515436) (lf 112709673787525) (lf 112709673787525)) (node (lf 1466419) (lf 1117015860944044084) (lf 1466419) (lf 1466419)) (node (lf 1098999269653250196) (lf 1103486373450989606) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3424565)) (node (node (lf 954846693886673028) (lf 116561923440716) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956087) (lf 9150503900445091135552) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789603) (lf 134703328510020) (lf 15369789603) (lf 15369789603)) (lf 3514795)) (node (node (lf 35736342700049) (lf 1035930175722176552) (lf 35736342700049) (lf 35736342700049)) (node (lf 55530505183301) (lf 1117015860944126048) (lf 55530505183301) (lf 55530505183301)) (node (lf 2105521) (lf 666609716973174796) (lf 2105521) (lf 2105521)) (lf 14630469643))) (node (node (node (lf 1409392645) (lf 126454038577176) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 9371972904725949218860) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 1130511268944838682) (lf 121509793800333) (lf 121509793800333)) (node (lf 3383707) (lf 1071961177267748926) (lf 3383707) (lf 3383707))) (node (node (lf 1695889) (lf 14227767348) (lf 1695889) (lf 1695889)) (node (lf 34638307680295) (lf 8412580088802280210486) (lf 34638307680295) (lf 34638307680295)) (node (lf 1794139) (lf 1130507971483648042) (lf 1794139) (lf 1794139)) (lf 3162431)) (node (node (lf 1261025489527668744) (lf 125358956118106) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105015911309487) (lf 8043735291414593568844) (lf 105015911309487) (lf 105015911309487)) (node (lf 13208400242012121219110) (lf 1130534361910591562) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3309935)) (node (node (lf 8265006124671624741008) (lf 1035944469373550632) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125908377247941) (lf 1130496974085505032) (lf 125908377247941) (lf 125908377247941)) (node (lf 137455329886386) (lf 6125057704176870785044) (lf 137455329886386) (lf 137455329886386)) (lf 126450682626059))) (node (node (node (lf 73735) (lf 9371783742546483036184) (lf 73735) (lf 73735)) (node (lf 846773498580123812) (lf 1144016568389681204) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449862223) (lf 1130511269347491872) (lf 7449862223) (lf 7449862223)) (node (lf 3326223) (lf 114355518177350) (lf 3326223) (lf 3326223))) (node (node (lf 3288604689) (lf 126456051843126) (lf 3288604689) (lf 3288604689)) (node (lf 136902151184567) (lf 1116992771199942710) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305037) (lf 1130514568956166192) (lf 15101305037) (lf 15101305037)) (lf 3211591)) (node (node (lf 10805780617) (lf 139653412798566) (lf 10805780617) (lf 10805780617)) (node (lf 175926223028256) (lf 1026932872340865100) (lf 175926223028256) (lf 175926223028256)) (node (lf 7449960491) (lf 6493992579054663139336) (lf 7449960491) (lf 7449960491)) (lf 3219847)) (node (node (lf 8338730055520019054755) (lf 864785690750517292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106338197510) (lf 1103512759717183496) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 17249018041) (lf 7674755343157132083220) (lf 17249018041) (lf 17249018041)) (lf 125353654517812))) (node (node (node (lf 109961364504713) (lf 426024) (lf 109961364504713) (lf 109961364504713)) (node (lf 1450033) (lf 1035940071326974004) (lf 1450033) (lf 1450033)) (node (lf 14027432137) (lf 1130507971080994852) (lf 14027432137) (lf 14027432137)) (lf 3309863)) (node (node (lf 3422724115) (lf 116561118134336) (lf 3422724115) (lf 3422724115)) (node (lf 105015911276715) (lf 8265123232001670463546) (lf 105015911276715) (lf 105015911276715)) (node (lf 193520556703776) (lf 16845832286) (lf 193520556703776) (lf 193520556703776)) (lf 3342673)) (node (node (lf 8043618172539877081226) (lf 1116987273641295912) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9445602264933595480224) (lf 8412724223781565628506) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 69826438324303) (lf 855758700689211400) (lf 69826438324303) (lf 69826438324303)) (lf 425991)) (node (node (lf 56627600613411) (lf 8412553061706957799468) (lf 56627600613411) (lf 56627600613411)) (node (lf 1663051) (lf 1130511268005314572) (lf 1663051) (lf 1663051)) (node (lf 69826438225983) (lf 828755800930730020) (lf 69826438225983) (lf 69826438225983)) (lf 109960491778120)))) (node (node (node (node (lf 1204363) (lf 10200875032) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 954857686116761644) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436448837) (lf 1103489670777962516) (lf 5436448837) (lf 5436448837)) (node (lf 3187075) (lf 101166210596902) (lf 3187075) (lf 3187075))) (node (node (lf 918813498284261508) (lf 119858310889516) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959873587) (lf 1117018059967332404) (lf 3959873587) (lf 3959873587)) (node (lf 1745049) (lf 134701315047462) (lf 1745049) (lf 1745049)) (lf 3359031)) (node (node (lf 116558434312324) (lf 126457528238156) (lf 116558434312324) (lf 116558434312324)) (node (lf 11732696719620923932702) (lf 9371927879724791709760) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1876069) (lf 138002265882694) (lf 1876069) (lf 1876069)) (lf 3359079)) (node (node (lf 10625756950164884619280) (lf 1026926274868150312) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 97926090784102505085681668) (lf 1144039658134257764) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 974947) (lf 828752500785184780) (lf 974947) (lf 974947)) (lf 15301640203))) (node (node (node (lf 4630683653) (lf 774702701744554008) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 1144008871808679980) (lf 24741897609229) (lf 24741897609229)) (node (lf 990904631520952460) (lf 137999044821018) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3260681) (lf 1071964475802632260) (lf 3260681) (lf 3260681))) (node (node (lf 1433759) (lf 15435874356) (lf 1433759) (lf 1433759)) (node (lf 1396180759362289702) (lf 8043699250522946633782) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1558297154224275482) (lf 1130514568553513002) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309887)) (node (node (lf 1253525) (lf 139652607492186) (lf 1253525) (lf 1253525)) (node (lf 140200551866527) (lf 9150539935839179931724) (lf 140200551866527) (lf 140200551866527)) (node (lf 16040911015) (lf 138004682096734) (lf 16040911015) (lf 16040911015)) (lf 3391859)) (node (node (lf 2885984291) (lf 1035947767908483112) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167502018) (lf 138001058430984) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523817079) (lf 6494001592850987663380) (lf 8523817079) (lf 8523817079)) (lf 837764098019508268))) (node (node (node (lf 22541666164741) (lf 8265042148516679974936) (lf 22541666164741) (lf 22541666164741)) (node (lf 846773498580074636) (lf 1026926274868150324) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714443) (lf 1103496268653133856) (lf 16040714443) (lf 16040714443)) (lf 3195163)) (node (node (lf 10805715085) (lf 105565599039546) (lf 10805715085) (lf 10805715085)) (node (lf 136351858475160) (lf 8265006138411358617658) (lf 136351858475160) (lf 136351858475160)) (node (lf 69825498701915) (lf 138000521216048) (lf 69825498701915) (lf 69825498701915)) (lf 3342663)) (node (node (lf 50031738740763) (lf 94561490010152) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691389089) (lf 9150621000632472748108) (lf 106115691389089) (lf 106115691389089)) (node (lf 61030076604459) (lf 7674584199774221926408) (lf 61030076604459) (lf 61030076604459)) (lf 3408255)) (node (node (lf 29139809902597) (lf 1026915279751774252) (lf 29139809902597) (lf 29139809902597)) (node (lf 44535120453641) (lf 1130488178260787212) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056379) (lf 7453250302382673575962) (lf 2056379) (lf 2056379)) (lf 1026920777309929483))) (node (node (node (lf 352267) (lf 13422362664) (lf 352267) (lf 352267)) (node (lf 11215908654132547092496) (lf 1008922871206674484) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101206729) (lf 1103492970386636836) (lf 15101206729) (lf 15101206729)) (lf 3195179)) (node (node (lf 1269907) (lf 126456722931776) (lf 1269907) (lf 1269907)) (node (lf 9224227824150620029082) (lf 9150566947541339553850) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248821457) (lf 1130511271360757822) (lf 17248821457) (lf 17248821457)) (lf 3539285)) (node (node (lf 6375612447) (lf 109955995041832) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 1026940568922259546) (lf 4765294659) (lf 4765294659)) (node (lf 17114718439) (lf 5682263784414951669772) (lf 17114718439) (lf 17114718439)) (lf 12214255627)) (node (node (lf 10847144912192706764806) (lf 864785693569187884) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 58829979607107) (lf 1103496267310956556) (lf 58829979607107) (lf 58829979607107)) (node (lf 1720444884026638398) (lf 101166076182564) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 1026937269984591883))))) (node (node (node (node (node (lf 548869) (lf 119856096428122) (lf 548869) (lf 548869)) (node (lf 126456052433063) (lf 8043699245025388494892) (lf 126456052433063) (lf 126456052433063)) (node (lf 120410416455883) (lf 1130534357749841932) (lf 120410416455883) (lf 120410416455883)) (node (lf 140204511707326) (lf 882795691616272420) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 1663115) (lf 15301640232) (lf 1663115) (lf 1663115)) (node (lf 11879702701) (lf 1026940568519524404) (lf 11879702701) (lf 11879702701)) (node (lf 186922681647172) (lf 137999715909668) (lf 186922681647172) (lf 186922681647172)) (lf 3178801)) (node (node (lf 46732801155093) (lf 116561655005256) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107373) (lf 1035930175990972474) (lf 12685107373) (lf 12685107373)) (node (lf 6913040483) (lf 1130517868430622782) (lf 6913040483) (lf 6913040483)) (lf 3277151)) (node (node (lf 1319071) (lf 136347495333928) (lf 1319071) (lf 1319071)) (node (lf 13624713411) (lf 1117012562409242714) (lf 13624713411) (lf 13624713411)) (node (lf 140203773452463) (lf 6493920523659648335884) (lf 140203773452463) (lf 140203773452463)) (lf 12885426187))) (node (node (node (lf 1597603) (lf 105563317338136) (lf 1597603) (lf 1597603)) (node (lf 102816082665643) (lf 8486484153190006341676) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082829) (lf 1130491477735243802) (lf 114912724082829) (lf 114912724082829)) (node (lf 3285391) (lf 882806693846089776) (lf 3285391) (lf 3285391))) (node (node (lf 647185) (lf 136350985551916) (lf 647185) (lf 647185)) (node (lf 12550824083) (lf 139646433312820) (lf 12550824083) (lf 12550824083)) (node (lf 1646745) (lf 134701315244070) (lf 1646745) (lf 1646745)) (lf 3522871)) (node (node (lf 1499283) (lf 123159530176596) (lf 1499283) (lf 1499283)) (node (lf 106115691405471) (lf 9150503904843137646664) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369789605) (lf 134706147213382) (lf 15369789605) (lf 15369789605)) (lf 3441003)) (node (node (lf 106113677861009) (lf 1026930672914726952) (lf 106113677861009) (lf 106113677861009)) (node (lf 117111747289283) (lf 1130488177992351752) (lf 117111747289283) (lf 117111747289283)) (node (lf 1666396739890462770) (lf 828759097855049740) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1138794))) (node (node (node (lf 10000375941) (lf 8412490000317058220056) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 1026920777309929524) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 1130494776672829472) (lf 6376005711) (lf 6376005711)) (node (lf 3244301) (lf 882809985267433534) (lf 3244301) (lf 3244301))) (node (node (lf 1140957193) (lf 105565330604086) (lf 1140957193) (lf 1140957193)) (node (lf 12819308727) (lf 954863183674900534) (lf 12819308727) (lf 12819308727)) (node (lf 137453719216282) (lf 138001058758704) (lf 137453719216282) (lf 137453719216282)) (lf 3506497)) (node (node (lf 1253513) (lf 139653010145376) (lf 1253513) (lf 1253513)) (node (lf 9371810785588751548574) (lf 981896876067078220) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1892553) (lf 828739306377019400) (lf 1892553) (lf 1892553)) (lf 3408249)) (node (node (lf 12013838499) (lf 1117015860944044072) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167501956) (lf 134699301781512) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7986798647) (lf 882806691967041556) (lf 7986798647) (lf 7986798647)) (lf 1116987274916986924))) (node (node (node (lf 79791760533807327459983364) (lf 9150566928849641881624) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745452199) (lf 954873077803057204) (lf 11745452199) (lf 11745452199)) (node (lf 101553310987325458780586000) (lf 1103475378200330276) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3244321)) (node (node (lf 14026940553) (lf 123157785346106) (lf 14026940553) (lf 14026940553)) (node (lf 1414164371814629418) (lf 8265042167208377647162) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105785658228184424664121374) (lf 16443179078) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3342667)) (node (node (lf 85232590957989897410068490) (lf 918828887084204072) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115557171361) (lf 981901274113589332) (lf 106115557171361) (lf 106115557171361)) (node (lf 827469) (lf 855785093397463048) (lf 827469) (lf 827469)) (lf 10200743943)) (node (node (lf 125905692565637) (lf 7527091331768779194412) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646789) (lf 1103473177566429196) (lf 1646789) (lf 1646789)) (node (lf 2105565) (lf 828759099197227040) (lf 2105565) (lf 2105565)) (lf 102261695397895)))) (node (node (node (node (lf 548883) (lf 1117015862219309152) (lf 548883) (lf 548883)) (node (lf 26940786663433) (lf 918828889097732140) (lf 26940786663433) (lf 26940786663433)) (node (lf 981897982156300426) (lf 1130493676355878932) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 17249067201) (lf 828755801064947750) (lf 17249067201) (lf 17249067201))) (node (node (lf 81000834017446539126980612) (lf 11543150636) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 1026943867054456884) (lf 11879686289) (lf 11879686289)) (node (lf 14832804037) (lf 1130500274633703462) (lf 14832804037) (lf 14832804037)) (lf 3309873)) (node (node (lf 117108257235091) (lf 13422641224) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738356244535) (lf 9372062984415078187066) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913024035) (lf 138001863196740) (lf 6913024035) (lf 6913024035)) (lf 3408225)) (node (node (lf 1564831) (lf 918836583665713192) (lf 1564831) (lf 1564831)) (node (lf 1613893) (lf 1035951066711900256) (lf 1613893) (lf 1613893)) (node (lf 1958065) (lf 666609715362562060) (lf 1958065) (lf 1958065)) (lf 14227767307))) (node (node (node (lf 1409359877) (lf 119856968712216) (lf 1409359877) (lf 1409359877)) (node (lf 837765199746654346) (lf 9150593961442522431532) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 121510062301381) (lf 1130500273828397082) (lf 121510062301381) (lf 121510062301381)) (node (lf 3482023) (lf 882809992917844030) (lf 3482023) (lf 3482023))) (node (node (lf 1187979) (lf 12885426228) (lf 1187979) (lf 1187979)) (node (lf 1387137825643986964) (lf 837769593363054646) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295834777) (lf 1130500274902138922) (lf 14295834777) (lf 14295834777)) (lf 3473723)) (node (node (lf 18143619751945) (lf 136353669906516) (lf 18143619751945) (lf 18143619751945)) (node (lf 140200686117047) (lf 9150593976835685220424) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892455) (lf 134703731163210) (lf 1892455) (lf 1892455)) (lf 3162479)) (node (node (lf 1008894837821472912) (lf 112157300195368) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125907840344261) (lf 1130493675550572552) (lf 125907840344261) (lf 125907840344261)) (node (lf 2056419) (lf 909828289194442764) (lf 2056419) (lf 2056419)) (lf 17046790270))) (node (node (node (lf 13221666949) (lf 7822239225953552613400) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 981886979388424244) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 138001058627616) (lf 7449731147) (lf 7449731147)) (node (lf 3244303) (lf 8781587035567761784900) (lf 3244303) (lf 3244303))) (node (node (lf 2214731785) (lf 119858981978166) (lf 2214731785) (lf 2214731785)) (node (lf 12819292327) (lf 8486529194683838267446) (lf 12819292327) (lf 12819292327)) (node (lf 14832853205) (lf 1130511270421233712) (lf 14832853205) (lf 14832853205)) (lf 3195205)) (node (node (lf 10268876937) (lf 139653278580836) (lf 10268876937) (lf 10268876937)) (node (lf 1581121) (lf 8486511192379956658252) (lf 1581121) (lf 1581121)) (node (lf 2040009) (lf 828743704423596040) (lf 2040009) (lf 2040009)) (lf 3506553)) (node (node (lf 15235080355) (lf 136347495776296) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 1130517864806744072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 25233924214) (lf 1071957876316946452) (lf 25233924214) (lf 25233924214)) (lf 119852807651339))) (node (node (node (lf 900803498022609028) (lf 1116976278525526040) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16040452263) (lf 981896874993221684) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 134702523777060) (lf 123709085573325) (lf 123709085573325)) (lf 3211559)) (node (node (lf 7674638256168252833928) (lf 136351925076026) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105016045559987) (lf 8412634134196832010298) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332689952801) (lf 134704134553680) (lf 53332689952801) (lf 53332689952801)) (lf 3211601)) (node (node (lf 837756402512576650) (lf 1026915279751708712) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 7121298999747529801888) (lf 9371981933915436531796) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1957999) (lf 101164197330952) (lf 1957999) (lf 1957999)) (lf 327691)) (node (node (lf 125355399856260) (lf 7084387488397454164012) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027399305) (lf 134702523580428) (lf 14027399305) (lf 14027399305)) (node (lf 1810621) (lf 936849888300892192) (lf 1810621) (lf 1810621)) (lf 1116998270033264704)))) (node (node (node (node (lf 1204357) (lf 136348770959466) (lf 1204357) (lf 1204357)) (node (lf 1333091880732508168) (lf 8265096202707324796972) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 44535388921925) (lf 134702523645972) (lf 44535388921925) (lf 44535388921925)) (node (lf 2105537) (lf 101166210400294) (lf 2105537) (lf 2105537))) (node (node (lf 112711552868493) (lf 109962706092076) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691421747) (lf 1144037459110920244) (lf 3691421747) (lf 3691421747)) (node (lf 1843413) (lf 1130507971215212582) (lf 1843413) (lf 1843413)) (lf 3473717)) (node (node (lf 116558434312338) (lf 119860458373196) (lf 116558434312338) (lf 116558434312338)) (node (lf 69823350956063) (lf 8412670166292385923136) (lf 69823350956063) (lf 69823350956063)) (node (lf 15504007363) (lf 138001863393348) (lf 15504007363) (lf 15504007363)) (lf 3539297)) (node (node (lf 53330676293657) (lf 102261695397928) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042054213) (lf 1144037459111002208) (lf 55531042054213) (lf 55531042054213)) (node (lf 1712305) (lf 8781316788803793485836) (lf 1712305) (lf 1712305)) (lf 14630871130))) (node (node (node (lf 2483134469) (lf 10201415704) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 9150620983040286703660) (lf 26941055131685) (lf 26941055131685)) (node (lf 990906280989769924) (lf 137999044624410) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3178761) (lf 107764488126532) (lf 3178761) (lf 3178761))) (node (node (lf 1302667) (lf 14630469684) (lf 1302667) (lf 1302667)) (node (lf 65425170161703) (lf 864791191127326774) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909905947) (lf 1103489672254357546) (lf 52232909905947) (lf 52232909905947)) (lf 3211583)) (node (node (lf 10805780629) (lf 126458467762266) (lf 10805780629) (lf 10805780629)) (node (lf 105015911309471) (lf 8265096220299510841420) (lf 105015911309471) (lf 105015911309471)) (node (lf 13208400242012120989734) (lf 134704133816400) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3342703)) (node (node (lf 1008911880453030032) (lf 1117009263874179112) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 117111747289221) (lf 1103478674856214536) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040053) (lf 6272631656766815633428) (lf 2040053) (lf 2040053)) (lf 7113867275))) (node (node (node (lf 319495) (lf 7822284261949826400280) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 900825483422728244) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100949364644900102929465414) (lf 134700912394272) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3178773)) (node (node (lf 5436088337) (lf 12214681654) (lf 5436088337) (lf 5436088337)) (node (lf 136901614297241) (lf 1144014369366818870) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832804045) (lf 1103496269726875696) (lf 14832804045) (lf 14832804045)) (lf 3227975)) (node (node (lf 12416458905) (lf 16643981418) (lf 12416458905) (lf 12416458905)) (node (lf 175926222913568) (lf 9150611993433217990732) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181459499) (lf 828752500516749320) (lf 7181459499) (lf 7181459499)) (lf 3416479)) (node (node (lf 1351717) (lf 918828887084269612) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1130534357481406472) (lf 1646665) (lf 1646665)) (node (lf 2039993) (lf 828750302701420570) (lf 2039993) (lf 2039993)) (lf 136348770959412))) (node (node (node (lf 1138699) (lf 12214255656) (lf 1138699) (lf 1138699)) (node (lf 35737416605737) (lf 112157300195380) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101206733) (lf 1103489671851704356) (lf 15101206733) (lf 15101206733)) (lf 3326247)) (node (node (lf 1220755) (lf 119859653066816) (lf 1220755) (lf 1220755)) (node (lf 105015911211163) (lf 8412697184591615311930) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305041) (lf 134706147819630) (lf 15101305041) (lf 15101305041)) (lf 3391829)) (node (node (lf 1302559) (lf 1144008871808172072) (lf 1302559) (lf 1302559)) (node (lf 9445602264933327044768) (lf 8486511200076538052698) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 69826438291535) (lf 7674701293364533772296) (lf 69826438291535) (lf 69826438291535)) (lf 425995)) (node (node (lf 56628540153895) (lf 837764095804915756) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979623499) (lf 134699570216972) (lf 58829979623499) (lf 58829979623499)) (node (lf 1720444884563640414) (lf 828759099465662500) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1026932871938015243)))) (node (node (node (node (lf 1335435) (lf 94568200896536) (lf 1335435) (lf 1335435)) (node (lf 10994520700901422022666) (lf 9150539918246993887276) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 44535388872717) (lf 1130514567077117972) (lf 44535388872717) (lf 44535388872717)) (node (lf 3195139) (lf 1071957877524906022) (lf 3195139) (lf 3195139))) (node (node (lf 7527046280383705464964) (lf 123156845821996) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550856883) (lf 1144039658134208564) (lf 12550856883) (lf 12550856883)) (node (lf 1843401) (lf 137999849930790) (lf 1843401) (lf 1843401)) (lf 3408183)) (node (node (lf 12282175635) (lf 13691076684) (lf 12282175635) (lf 12282175635)) (node (lf 11732696719620923899934) (lf 1026926275271098432) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 6778806309) (lf 134704133701702) (lf 6778806309) (lf 6778806309)) (lf 3408231)) (node (node (lf 10625756967207516225552) (lf 105560230330408) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 97926681079912863791333380) (lf 1144040757645885542) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 974931) (lf 828753600296828940) (lf 974931) (lf 974931)) (lf 15435874315))) (node (node (node (lf 9463472261) (lf 83566373699608) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 9372062976718496792620) (lf 26941055082509) (lf 26941055082509)) (node (lf 990906280989720716) (lf 1130534358689366042) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3293449) (lf 114361557975110) (lf 3293449) (lf 3293449))) (node (node (lf 1695903) (lf 868404) (lf 1695903) (lf 1695903)) (node (lf 105015777091763) (lf 8412634131997808754742) (lf 105015777091763) (lf 105015777091763)) (node (lf 1558297154224209946) (lf 1130517867088445482) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3350935)) (node (node (lf 10805780617) (lf 125359358771296) (lf 10805780617) (lf 10805780617)) (node (lf 140200551833775) (lf 9371900864724097204300) (lf 140200551833775) (lf 140200551833775)) (node (lf 130857387704486) (lf 5460866824533992112136) (lf 130857387704486) (lf 130857387704486)) (lf 3424627)) (node (node (lf 6644080675) (lf 119853881704488) (lf 6644080675) (lf 6644080675)) (node (lf 7822338331541218279556) (lf 1103486371437723656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8121147495) (lf 828753600833699860) (lf 8121147495) (lf 8121147495)) (lf 918828891312324652))) (node (node (node (lf 40134925950981) (lf 9371846792941266337816) (lf 40134925950981) (lf 40134925950981)) (node (lf 11879702699) (lf 1035933474257109044) (lf 11879702699) (lf 11879702699)) (node (lf 130855844045002) (lf 1130517866417356832) (lf 130855844045002) (lf 130855844045002)) (lf 3244315)) (node (node (lf 11879456909) (lf 109963645616186) (lf 11879456909) (lf 11879456909)) (node (lf 1116998273120780440) (lf 864793390150582330) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 69825498701903) (lf 1130534360165761072) (lf 69825498701903) (lf 69825498701903)) (lf 3457353)) (node (node (lf 50031738707987) (lf 819749693805658152) (lf 50031738707987) (lf 50031738707987)) (node (lf 141300197744825) (lf 9371981929517390020684) (lf 141300197744825) (lf 141300197744825)) (node (lf 13355938164155175485482) (lf 828753600028393480) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3441023)) (node (node (lf 55528894308389) (lf 1035922479140732972) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120437257) (lf 1103469879031496716) (lf 44535120437257) (lf 44535120437257)) (node (lf 2105595) (lf 936849887898239002) (lf 2105595) (lf 2105595)) (lf 100064887128118))) (node (node (node (lf 614411) (lf 13690830888) (lf 614411) (lf 614411)) (node (lf 1369121227708629008) (lf 1026937269984591924) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 15101206673) (lf 1130514568150859812) (lf 15101206673) (lf 15101206673)) (lf 3244331)) (node (node (lf 1466515) (lf 12885770304) (lf 1466515) (lf 1466515)) (node (lf 9224227824150619963546) (lf 9371927876426256826426) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101206689) (lf 134702925660222) (lf 15101206689) (lf 15101206689)) (lf 3359067)) (node (node (lf 4228112411) (lf 112155286732840) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 9371972930014716657754) (lf 5033730115) (lf 5033730115)) (node (lf 16040911055) (lf 5903624713299868942348) (lf 16040911055) (lf 16040911055)) (lf 12214951990)) (node (node (lf 10847144912192639614982) (lf 9371810775139363586092) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99739700883462732043010058) (lf 1130517865075179532) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 141304358887615) (lf 909828290805055524) (lf 141304358887615) (lf 141304358887615)) (lf 1035944471856726100))))))
set_option maxRecDepth 524288 in
private def p35336 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34f451c80ad0c9e188c3388ef905663c2a7a4c3e11e863c4466f8247068e16bc2d881d51e5a318c0408ef1019e035c5eb8d3b007e063c7a44f0b9e160d127a4c2630bba17642d7834d018611641f2806d071a047c7454f11868e322c65681bb1e8602041f082350bc6177413a825504d208cc0118f19187e01ec7888f0f01aa318c78f8cf89e2328e469e4f0f80ae17742ec80ad1dee193c1a78623068a19c415981f8868f063c1a346279e2619b21a3cf4307c2093c66f862717ae3c3c1a3820f1e210d1e7a18f0f0566189c5eb805507c2092c66183470c3a19b477c8f11859e32b21a3cf111e860f841278cdf0c4e2f5c068834718c618dc7a44f11868e318c77881ad068e3c42787c34718c617742ec8f0f06893d2602a812d026e01940178c248c4f0d1c6318f43009239f467c4347868e2f5c7a7815919f10d1e7a183e11e9209b4656824f19be17742ec8347068a0d3c3134f4f9e860124778806c9e9b09f474a81f89e971d4c3364f4983223d0c1f0824f0bc6177c2ee85d906923c741bc4f478eaa19727a1c3e11e82098c2ee85d91e863d160c783489e870f847858f418bc6177412c825d010a09a479e4ef187c2178c2ee85d9015e02c4059834905163bc412c8f3f84ba3cf60e282329de30f842ee80b10bb202cc1a4828b19be0d3c50180b5015e08d42f185df0bb6025c07080dd01b6103c69d8c6306f22f5c69a8efb058a015403f8cad041e3bc279dc42b084e34a468d8d3b06fa0f6479b8d3c9e731d4c3694f37888a01640c08f35815a193c31186d707993cce0568f318cba3cbe3aa864c9e5b06242ee85d904c63cae1b0834887c30f8467c4f298cca067236fc5e30bbe17742ec86de9e4f17743d3821d0f093c962ee85d90692030c1a784411e47066c0568ef30cc93c5e1a6826306f10f862ee85d91e2e0f8466f835b06923c8605882929e3f17742ec818906ba0d221f0cf0919860f8411b8c8b0472301c024808101360b1c5014f1d831e17742ec8f1b858e0d3278cc18d1dbd3c5e1f08f09198602cc05c826319be08dc11c8c8b180e3c56024809a8c4f189c096812f184a1a3607b812a8c4f083c06a8efb033619a4313868d05053c4e3a9863687c33c5467c835b19be063c43983e10bba17640f58c8b041632b478982c506993c560c785dd0bb20d24789c87307c209b41318cad19be082c0f58c8a9e23318c787c35d19f13c363ad873a9e170d6c67c4f098bba07c604281f09e0f109c2074f058c5219d2781c153007e01b2392c7570e493c0633a80ad0c52194a0f8c269045d07ae0f5801903e13bfe2ee85d9058e0d741a24efd8bba176c0ba4efb82ee17742ed8179187e05d604181749df307040fc417581fa05d277bc27d1deb02b43438ef38ea6192a778c0d904fa1a1c30e864b015a11146944eef89722272774c047013528e62288d28946f1c846454a038bba176405880b306991c860e182008e3b124c08c43e187c2175c67c462d84da14ce0e1820287c315341f085d9147e28ec1868a010e3a2f5c4ba8541146e142c2e185330e4218b43af85f88a6714cc77485348e3b18bc2f185df0bba176438e43e18bb20c3473083e10b7e150451c471d80e601c40ac815501621b7e05980e50c6b0de41a4462f8b5e16a402180450a590f861868e610bb215345018a3d0bbe172c3a2874d0c6a18bc38e86df0a8225dc51c850b0a6614d47748bd707c211841ec859b1a363bb60728eeb808a01c21f0cbd70b5e16a469d83e101ce0e3c03880430a593ba61ee820f1a76165c66f4ee79cbe172a772c01b004e07a2771c04507c93b8623084369dbf17742ed808302e939862de8e60868f0b1c67c4345868e02f41a246a78bba17641388589017e0d22301c60b0afa180a319c6330d4d3b7617486a90c6a1d142e64ec79d8e1aa20e7c1cd039e16d276dc4890b9f1bec2e786318c621d3a76cc5bf0b953b5e2de85fa9d7f3afc3544ed58e8e3b4e3ab86929da31d2431686c506a53b3e230859a8d8318d43604ecd8b8a17ea765c19706a91a763ad869c9d931d64763c75b0d213b1614b81f705711cfe39f85a69d8711ec2cd46f98e961be2760c5d90c05196631886588dff1bfc75fc75b0e893af607482929d77169c381874b0e7d3ae62ee82fd05fe0a9411646958e961a5275bc2910512030a75ac023004a146a759c26704593ac626b83b5086d3abe2788ead8e921d2c3884eab8b8a0c5415c4ea9802e00941df4ea7838e07147494ea5810a0714134822c9d4703940364e9f8bce17bc2698e9e9d430fcc0394e9f83623a760d7818906e13a6e09b8e9981ee044a74bc27f1d2b19b43a986868603177418383009d27177418046b58ea61ad2748c5d90c1e3a3e18485f09d1b02d405f81ae9d1702ec01441c9838e07242da4e898bae3a1e0ab84b29d0b03ac0aa83ef00dd3a0e0718187027e06b2740c4d5087539fe0718187027e06ba73ec0e302a601b273dc0e302aa39e61f4806e836f135421f41b1836e02c40d84e7787e201c273ac0bd036539ce2ec85dd161939c607280709cdf0fac0384e6d8da639ae3a986ec8a03140427d85f09cd32f2c25c8bd29ccf021c1c38e6687cb039c1f280709ccf108c22c840a9ccb09ac1174e6389aa17c2730c5cd0bf2397e3a28e5d8eb61d6272dc5c10b9d396614e830f05cd395e0e582670411) (ReplayFast.packedGroup 6 0x30c237bc7570ded3f9e14c82ac9fc308cc65a4aaf869e17747f08aaf1ce53f962ec85dd13ee28f418989fc9fc70d6c6184fe18bb23f84187831916413f862ec8ad706262ada360c2e906a61b043544aaf862a2aba7efc4770b353f7614c82aa9fb7340c2278d0a9fb3062c77e4fd78106176c2ee80f902e53f5614e831905d13a5e06e8ee88eb31d6c3ac8ed68337066c43946df985a157461c419b84ea3a5c7b4819b1926082c1078c71177a3f5405880e30dbd3f5613a85df1ee6166a78fc0e3027e01b274bc19b04ea178c2ec85df0bba09c40c7834906f23c7c4398c930416083c6388bbd008604fc74b4fcf9cd22e9a7aec15d09c630f278fc5dd04e23d7278dc45b01853c661c08012833709d40cd8f0304e23c72777c0411d2d0f862288c9e85b3036c7ab42d781f23c620cdc30d033615bc1f082d70bb222a473088a685af17642ee82d905ae0d121f0c3e1033609c474b801712e53a5e2ec806d00e602d42a3858887c30f8400b8973033609c42ec85dd1d2d0f860cd82710bb217741f08e97831e0d34169834887c30f844b9c18f1f9d1ec62ec858908823d921f0c19b04e23c7c7d783e103e6015c78485db0bb2008c00e80250f6202c405f8589082614bc0c6809b1ec207a43338eef0bb625ac4b98ef507f63a5a3d8c025003a008c0cd82711e3e3ebc1f081f300ae3c242ed85d90bba0d241a781e90cce25ac4b987b11dee11041fd8589082614bc74b8cbc87c3066c13885d90bba05dc78d419b83363f441f04fd388b2166a7e8c1771f9a005c0a28fcf858e04aa7e6c145058e280c0364fcb85323eea1f0c34703363bfc0bb8efd07c23f260c0817918c10f860f985af174e083c29f83e08337066c1a34fc784423f160568f2f0cf93ea603e80571eca0a042ba8687044219ee3a9867a8c7718ec7d48bea9f87177c7674fa781b601b2750c0431d41188e07383f100e9187602b80ad0c9e188c338864b0c3a1a1c7d34f0f810a09a42ee822f046608d40dc8f0e9f4f17742ec8ef905660d141a782829ef7176c2078fb1082a00b40464f2380ae3be40fe853119753c4e7b38ef8983f1d0c338484381a2032c5d146678416083c5d7463b847e08e4634419b8bba17640c782c71dfe0d14501834d069e02e40608269033603540658faf17c200fc2b9c14500d9066e77e8f610ae631240cd812b002e03dc0368c13176a083c097881c833704b40a2813b176a304c0cd8f230cce15de3a1863a8ae73bf42bb8c27108604b40a2813b174e15cc6048f131e45210e77e85db0256005c01280f700da104c6048ba71872083c097855d108515de2ed85770256005c01280f700da104c2b9861d0c6e19947e28f7b174a3f0c60f4f7b9f4e3dea7e2cbab18b63f0e107855d11113e9e2ed812f1796157473489389ef73c8c0cd8baa8aef04b40a2813b0ae6187431b866503362eac7918c0a8ae7015c2ec864b0cda02b42298bc9041e3dfc2b9857713a13c8e02b820f1f4d3c0e1a38f690bba17647de8f031ef6063c77e82c71dfe30ac1a2834d188e0d3c05c80c104d205e46468fc3025604b40a28bb300aa3c8a7e1cefd1856176c01284131942157449c8fc1897232a27bdc5dd00ee01ec03e8c2b191a06347bd4f03818a03547818c469f7f15746504fbd88a6327a781c0d101962ecc7818be89f770aac76382e89f7303ac7dbc4ff03693ed606880cb1ebe3c1c5d14fb3817e0d327d8c5db010e103c5fc84271a413ebe06a80d117553eb61558fab9daa17327d4c23717c93e9e01780649f4b32842988d1c9f471d543224ef59dea09fa7d0cca51e0e2fa27cfc2b31df13e766158f0d8a6230da38cc5a71e1a1c627cdc7550cf93d9e7b386709d2f32845e58f7f01a23a5a7ccc1791f2f02b40468f958c961d4c3214f938096027a7abc0811ead3c1e22c8f069f23113c2298d1c9ec71b74315c0ad0c561952314c66d0cea187431486370db63d8a7c7c6231f1b193c0564f8b815a192c327861d0c4618dc36b8f639ec601a27c4c7430dad3e1e33a870b0db53e1602b8059193d3e0e0dc82329f03318477f8cf49eff07040fd4f078102176c7834f7d8a620f3a7bdcedf04d2008c1194f7980ae17740fc8ef9037232bc13482329eef114c6694f758aba0e0425c84029ed33da42f185df0bba17647ba8379059e0d127bac26d0bba17640c48f5a9ee7010c73b4f719dfa30c27b7c08b04fa19143aa86889edb01040364f6b810e11640614f6984da17742ec82c5031e0d32777c5db17d631a46168cbd198208fc7774f678e86193a7b2c0ad0ca60a04347c6290d1d3d8e00383ce9ec301ec03e8c2c9ebf03640688bce9ebb17640c78f5b859e0d327acc57113bd3ba60408ee89eaf00fc04d4f55825a01b2779c065015a3bcc31b4f5384da0b141004f438e66198231ac5e30bbe17742ec80b101ba18d24cac5dd0bb208744cd857113290f862ec897312ee15c44b843478bc617741f08f4301020d1c778826d1ea609540e582329ea73bc477d8cf89ea314bc1ea4efb8bba17641ad82c506893bc61a38c8b1e863bc46568efb041a2f5c7a7c03f1e170fcc0384efb868e322c65681bb00ae0f8411a85e30bba176478580a502ee3bec6318f2d19be0954134834d06923d26159834f1e993c4674a827c9e1732b47888cdf1e920f847a18247198601f402b85dd0bb2)) (q (ReplayFast.packedGroup 6 0x295620f88e08c8b03cc186812d05c20b741a782b30c8a2fb48038ff90cc519160bf80f300f60c342ee86631ff202140e28231046608d4135808b19be19147bb90028cc705fc03d8662949b013474d45d1838a09621d1c25f19190b5e5268c9305ae04b41d0c0f712e50b5e1d08be900f229347eb8c2b19260b5c081805d00c2018c09685c900aa178c2ef85d1188e29541d18c1186ea0b8252ac07919260b5c0568f990c9e10543a186d7193e0f341bd837d1936013c24983e7077d17460c881310cb61b2c64f8ca90ea211442e880ad0b7e19541e986dd8d7e1b7216bc2d7192e05fc7fd42d785ae30ac0bc8eff188d0e865268c931fae30ac1d0817902fe311c77f8c968da302042ee8247045d0e865268fd71856324c09685c90bb217741d086d118ca401c17082dd191a0b1c64b8c1105ca09d41098a548da33f5c615807b00c2018c02a8211191e0e8c056864b0ea61bb41d180df008e02042cb8ca508d2105404e43a1949a3f5c615807b008e0204649805d00c2018c09685c900aa0b8416e834f05660b1c64b8c1101ee0464242849319361b440ef83a10d9e1d5432680ad07473ef42c78cac8743176c1d083a306f60dfc20a841119411b4606f827501023194109824f063e07ac04f86b90a3a10543a186d10745304602385e30bbe3a6c1ba4a4d992601740308063025a172402a8c111ffa04bc6238fd91dfe30ac64b807b02fe293417082dd069e0dac1598c8f042231947cb9007191a0b94331c31b02c21af438586629f2f30ac03d8be920160fb47cb8ca4a01717642ee891311be40262e68ed51fb929360318a4d20113e5e1f38c9b193e107c2228f969f2b3e54056500997d2178445883e707da326c21f8ca5083e22ca526cc111fb230ac0978c471dfe325c0bf807b00c2018c09680550bba3ffc647821118ca0b8416e834f0566401c64682e5149a0c6c1f686bd194a327c38584451fd9401e024824b200b07140f450038eaa400632680ac9e630b940568f3102c13ffe1b582e09cd702b42368e6b0c953ff60798ffb9fb230aa7fcccaf05ca332a7f8c0850cf13f8e2ee8085048608c27eac28d04b13d4e0e18f529fa30154063808b00ce3f2e2bb86469e2b0b9410f4eef84c60d22604c07d043d084e2e682130e992b5613b835690d70c4c1a946ab8bc6177412e825b0d53097c11946798bba3f42109c7390cf2084a349cfd90b5118be3ab86aa8b531aa4444862f185e16a44358ba68b531a4c31785a91812177c020806d0166039c777859a90d730c41078fd48d2716a46048151186118be2d48c090c5e0104072814f00d918be5d3862f1fc618bc2d48c0915aa03dc4448ff118560834435462f8d523c54349812d1fe216c431782d09e8b1bd435f86489e2b17642ee82631e891a4e2d48c09186604f42ec85dd0d2521ae614804d02251b0606f824f052516a62d48c3102ae21ac61886a90b520b4c2ec85dd117e23fc4ac88ed05320c4c360486b984e1aa42d48c3105a622242ee88bf11fe23b41a88fcb1866082c1628c2a90b3020406f824f1e29214e7968c2e909b1d24362462b8c561bd2349c87110a60c4c42c45a98b5230c4317c5d705c116a6354888918621a4c5d3862f109a16a4614886b1fef03947e6486b8bc6177c7fb462f8d262e9c61886a91112178c2ef886b0b5230a40ef862f1fef30bc1058c2b058a0dd47fac0e31f9b0fcc03a462f81ca01b4317894a8b531a4c5d38c3102063f342d4486b8d262e9c61885dd10a63fc4615886b18523f2c18685a890d722240ef820b10d630bc3178ea29fe330c416486a89fa3072c13382328b53178c2ef85a91cfa3a8c1ba46938d5230c416a88890bb217747e8887110a6213443786930eae3fbe3a385cc8d270a6435488890d260aac1068fd5859230aa7e8c12f184e0b241b58c2b041e30ba2d4c1030bc216a402884951f7722fc7d4c837020e24b27b8c3db18693c0e13082008fbf1ce433c46a991ae1aa43ef83190bb2256276ec7330ca13b6e2eb82dc95af02c47b64ad58bc6177c09d813706e52ade2418eda8c6318c437d4a0384c21c824f6cead09e51aa635487df8bba23b2359c5d90bba0d6c1a246a98d661aa40eb8fcb14911aa635485d90bba3fbc3598ad50fbe06341a68269156e0d6c44485e304aa29244f6829903b23eea3efcab706b60d7450187df0bb22b5c4448c2f1e3a09a41368271185a2e3c0e0820b1dba30a256ac6a9186206347b846a999c61acc52486b30bb22b5c14c82e90d521d6c3a285cd0bae2b522e6c5bd0b993b761a38c27185e30b406a820f174e3f440218fa9046a08e404d8bdc971f3c0c64747018eae1c02359cedd0b8a0a744448ff51faa0ba435486ad0d661d6c3a586cb0d221a843b282ab0572077c10681f7171e2e6c2fd8ff105ba338c5de8a030c5e01b25c7cecd1fee150c2ed8b8109ba12845c74ff78bb62df426e84a117193f5676e8ff5154a3fdc7668fd50eb93fde2ed8a8909ba12845494ff58b8a17343a38fd58eae1aac7ea4edd853a17647fa8ba10b823b727e6cc0906ba309c0978ba700863f327fac29d0bb222242ee82e90d521d6c34885d719c630c40c6834d04da098c5538c93198e3fce10582aa9fe317645d085db170e13742518b949fdf17742ec834f068a3faa3a4c74b0e913fb632980ac9fd73f646194fe99fb2) (ReplayFast.packedGroup 6 0x33e23f8cfd9187e01ec0bb8055147202b432687550cba02fc05b85db05ca05840b2800f000612e469a840f082634a420a83871f32346c60383db1e0e3cdc69d405fa052063c7ec805f1952342461e87f119820b947868f9788a63492786c7f1198207047ec8c3d00f605dc05f80b700aa176c056864d0c9e1d543a1867d0dae08942ae8d31082634941bd83870a6231567cb8d168fe33f6461e807b02ee02fc05e80b700aa176c2ee8233004e06e40e28413190e34c4106844f1e0214c4692405fa052061c0c7817700aa178c2ed85d90bbe1154786837500be1fc403d80ad0c9e1d0c36b8c55201a311c64b8ca1191e17d4818500d817a40cc806820f041a1912819c5df0bc6063c0c38375017a02dc2ed85d90bba06e40dd8fe1046619142fa8c49197a40c61a8901f89722c72806c45502ee015403d80ad0c9e1d0c338864b0ea61a1c2ef85e3031e061c1ba81f9056640c42fa900d203e316c25c8aaaa06302f405b85dd196a332c117902f846a09fa806c5f5203e0d448068aaaa03f01ec22a85db0bb22c7480f900d897233523f8c5df0bc6063c0c3837508aa3f640bb85d9185630cc6138c2f0bea083c1a887f1203d017e0c781871e1a11547ec817700fa017c6158c33184e30bc1078351203d3c3622a90291fb205dc05f80b700aa176c806869318563c347b086df015a104c3278f9d186e0dec1c38743186a1b5c7cb4f0d9fb205dc05e80b700aa177411986d1181e06e45ee8c2900f208347868f00a01b1154814817700aa01ec056864f0e861b5c02f8c550ca21ccc383864b0ea6190c0c780bd016e177481885f5205e12e465e822f0da208d48068bfaa06301ec05e80b70bba32d411786d1046a40345f8502f82ee13aa812c5f5097213aa7bec5db0bb232d465e85f509722e1262ac0bf017a02dc02a85db0bba104c013837b070e08cc65c8c8d205a32ea02fc455205205dc02a807b015a193c3a186710dae19343aa86e30cba192c3a98643030e063c05f80b70bb616bc812840f082614fc20a837b1efa0e1c2308f0718aa2fd402f8f7a97eb01ec64d8be90066023202fc07b00aa14c47bf83cf00be0f6c7cc8bf498ab01546238c5918aa40b62988f969efb02dc05f85db031e061c22a817700aa01ec056864d0eaa1974371902508260dec32787430dae40b46238c5f18b20f747be502d830e177c2f08503016e176c05f818f08aa05dc02a807b015a19343aa865d0dc6409420784150c961d4c37686430bb2177481685f505ca2c2458084ef1ef614c4652502d9a0e340427783dd08cd409603d845502ee40ac68184b90aba4092815c5d90bba17d417285551619409e2ed85dd204e3142814c187031e3f6405e85db0bba033c06880c701a6309c6288c6118c6312c5f08c5f0da23c1c624902798b60b942ae84b915f53c0678081faa04b100c811c00f02c540862ae8cb4a03f01540688c1aa03b02fc05e85d90b1214bc0fd8e959d2a0a0a80dc28d1e1140661198c488e7b1d5c39e85a6a02f07041728235043d405618988da9557176c2ec85dd15560c3c18a8afe9567176c2ec85dd15662c7418c8adaa0270154106803100c94046172831a8d1715dc3454fe1817a02dc2ee81b903823f82807c235201b00b4045500b8a5e1622801ccc3181e322a7fec4551e5e28e27fdc65101593f8e1a882829faf02f43904a37856602f451b4f9787b60f3a7b3c52f04053cf6277846c9e5f02fc05e85d91dff14f42c44cc788aa28e2565cf6703f92aae2ed85d90bba2b2c1898aaa98cb1ccc35d4c238b1e318a60dc0ad182b192c3a986870505302e1a786b9846a0a4a16bc44d015901762ed85b10bba04b4031806105ae083c106805d18e2331c6078cb30d7202e405e80c104c6099467182d119f23fa409582e50046005c012841319da07a42ae8285155f2abc56f46b9981e32cc0e0807d025a01542d886b9189e3cb40748ce305a2302a609c013015a3cbc30f4c0b80fa061c7f4812b02fe0b94011801d002e030c22081e9015a08d452ac653043e1a0e38586828d7301547f4817919ea33a422880ad0c9e1d0c36b83d30a62163c67c46458bba31b4657831f810a3cf202ec2d7041e04b42e485e30bbe017418f8c4b025e30541d08c10863f172416b805d041a0c7c32286bd18e919160968645025e1ae435ec2c70d651ae635c8c1a8c8b04b4628835b05c10c7e2e482d700ba083403185e10bba0c7c0978c431fb2303c6138c4910b20b945f088df07ce0fb462a843f14aa317a18fc5c9025a0b8432285c905ae0174096831f0d72302a18fc6450b920b5c030812d00aa0b74159831f0d72308a18fcfd9181e3d840bd834f18ca0c7c60986b9809a3a6218fc1c10d720c6c18f82e50bea163c61f46b98bb21ae435e87430e1619c432981ff015a14bc22a8a3904ca1622632cc0f069e05ec2208f61015a194439986bb06360c7c2fa858f149b293461f4c0f838a3f8a322c5c905ae0174106806100c604b402a8c0f188605ec7ec80f71852321c32282b305c20d3c03d8c650d7a1c2c32980ad08aa163c51c4c65863e17d42c78c8a8c8b321c7ec8c2900f6176c09580b7017e31ec22880ad0c9e1d0c36b83cd06f60e042098c7e80bb0834107805d00c204b47ff8644949b0b946614645825a31b43228ccb06ba0b82322c055149a30547ec8645185d))) (q (q (ReplayFast.packedGroup 6 0x164469050278b2e335280cc0d31a7203442cb8cdc80bf061c02f4ffd98063c1c69c4f75980e3c1c69d4f0d9a12341c5f884b91ff939ce6608beb197e12e47838cbc80bf18ac06880cf00be312c7398efb189d39ce31580cf018e2f840698c5f1e0e017c7f88c491ce6318c8138c609ce718ac0678f0c8c573f647398c3700be18ac7398f751fe232ec7ec8f6102ee01540c78d0105ca02b432687550cba19f480c8161001a087c11a8d251fb2017c7f88f6102ee015405686510e661aec739862b016202f469485f520620c727bacf75206b331c6924f758b2234942238d209ce73f6402f8ff11ec205dc02a8e731eea40dc0564f75a06a39cc80c8fd900be3fc47b0817700aa063c6848cb51a1602b432687550dc6410c7ba8d02a0873f6402f8ff11ec239cc0bb8055206a02b405f80bd016e176c820c4131e5e0e1c67e503d8bea13aa81ac05f1fb23fc47b08e7302ee01540569037030e40d281bce732032017c7ec80bf017a02dc2ed8fe508263cbc1c38c34a06b40dc7ec805f1fe23d84739817700aa406405686510e661c1c81a8cc3197e312481e8cc10bea13bc2735035a06e3f6402f8ff11ec239cc0bb8055015a194439986bb0c9a1d5433e865d0c5602c405e85e10bbe0b946058161001e003410f8235206a0f5c1ee8d1320661514281904101e63082820c493207f04f4259503da06e3f6402f8ff11ec239cc0bb8055015a192c3a986ed017e02dc2ed8cbf18920f7466084b909de32f4233903b882a103a81cc54103dd40de2cb862aa06b3f6402f8ff11ec239cc0bb8055015a194439986bb0c9e1d0c36b862b016202f41e7852f2067081c14982b3069e0c6a605c055015a194439986bb0c9e1d0c36b864d0eaa19f41ed837d079e14bc101820703720acc10f8c0b063540c61a782929fcb017c7f88fd91faf1a4c36f8c3e9f1715742014f678bb617642fa84b912793cbe32787430dae0dec013805507b63d9c1e74e73a032114c2288d3c9cd719540564c5589de39aa56fcefb19e928e62bb86f08c57017c3158a391ed2332a51cc05f0c5628e47bb8f2f19bd0ff6172800f0022059c1fe822494733f6402f8ff11ec205dc02a80ad0ca21ccc35d8fd90c5630bc02f8177017e02f405b8f2f19be33747f88caf05ca176c2ec85dd0bea2bfc19084b9056633542098027040118ae02f8f2f0c5528de02a8f8a8fe33d8c1e9462b8c56017c7b487f11ce6017c7f88f690c563f647b0817700aa178c2ec85df0bba28dc7f280ad030e193c6138c4906ea1d0c1728ae315be1b5c2ae8c54946f3f6402f8ff11ec205dc02a8cc3149a34f451c80ad0c9619443a987330d0e1aec18d8a37042208dc13e4e738c5639cc0c38c629ecb0f341ed8d1a9ce701547ec805f0c563da47f887f11ec205dc05f80b70bb639cc7b2855d1fca02b432787430dae31547eb8c39082630dc7b8c37b070e3dc41e64c559fca17d42b880bf016e01542ed8d31082634941bd838718a93f9622a8f969faf0b943158fd900be3fc47b0817700aa02b432887330d760c8415981871fe2178c2ec85dd1fae310c12a8f91846e27e2739cf610b5239cc7b2c187189139ce0bb82e51ce617d47b2867d0eaa19347cb80ac9ecb17741118277132d1fc60c38c508c5706447ec805f1fe23d840bb80550bc6177c3f890191ed2166c1ba862b046a096478389ff1eca0d4468449ff9f2234a42258d348c573f6402f8ff11ec205dc02a8d09198227fc11b862a93ff17642ee835113de3f947b289ff0aea30fa814c64b015918ae02f8c870c5633d27fecf071a0527be1a882e513dd1fc602f8ffd1fb2017c7f88f6102ee02f402a90191ed202b432887330d7640a410887f106a23d9411a9031191630a463485f505ca0c72818c1c3040615040f547f18fe231d2814c0ad0c961d4c3438ff107c23f8c0e182010592338a80ccf2f00bd1fc6671862b85923f5a1f0c0ad1dea192c3a986871fc632d411b8c7480bf3f640bb80bd016e01542f185e10bbe17740c7818700be18ac6158c47192e32a41f0807b019e1fc41ba8c8f06a23d9411a822f0b1a32342818ca518470b942778adc8fe3163c02f462b817a017c0c380b700aa17743f8862b18c2033c80c858f19ba0d4480e81b90382308a80cc62b00be083c2c78cdc984708cc660462b817e02f42ec805f0b1214bc0c38fd902ee02dc02a85db0bba308c3158c27019e30548068233004e06e42098f0100fe30e2806cf61185a07047804c1588a230da315cc23017e02f42ec805f0b1214bc0c3817700aa01ec3158c151e1a3c042288c589e1b03440698c4b0b22317a60ac0bd016e17740dc81c1203118ae067807b18461fc402f817700aa163c786862b015a0d4460a4f0d817a02dc2ee845119a60d4480e81b9038208cc65d4c2380be15bc0c3820f1846163c067858d0c56111c66c462b9fb2017c7f0807b030e15bc611817700aa18ac7864fe18b1e30ba611cc2318953c3602f858f0b1a334c66c84ef07ba11b276dc2e515e91fc605f80bd0bb2017c2c4852f030e063c0bb80551fd631447f08d0900f6033c76d8f01041e1fc276dc4511a011fc62c78cca80bf40a40c3818f1fb205dc05e80b700aa177402f8cad187e318c6858d3d147201ec056864b0c9e1d4c3a186370ce21fc4661823303720714645820d202607e409682b31db6) (ReplayFast.packedGroup 6 0x194c573c70b0e6a15ea3f6cf93044612e469a8cc7030201ec02f80550bb217748158cbd1f6e1fb4681834d204e02b4326864f0eaa1d0c33e8671059e2b9a813c0cf01a2416c62d47ed997a17642ee82e50bea1fb406180ed20ad3ede11184b91f26331c0c0807b00aa3edc05680d1204d3ede11184b9205632f47c9805f0bb2177432787430ce23edc681834d06920acc73682cf19413ede32887330d7602d469a818105ca17d418e834f0b2e33541a88c5b19da05047db505f9a6a16bc2ec85dd20c540ae11184b91a6a331c0c0807b20be03440638cd50da22fea7c9c2230972331c0c0807b1a5a034c7c99061197a40ac681826d04c6419e6508cd520cb083c30e502b897240ac69a50638a7e3e9458450618bbe097c2cd4f93897234b406982231a6a331c0c0807b00be01542ec85dd1f26417c65e80ad0c9a193c3aa87430cfa19c457390611eb6340a830cd350bb2177c2ee82e50bea1fb40618b0101d2166a580cd2d0bc217642ef85dd0a06316c2778b0095cf017c2ec85dd19422b9c681834d06920acc7364ae79942070403d82e515ce087a82fc0550bba021433c8233194206e40e28c7f041a3e947804f938446117a736c0551df2083c676835b19a9187e09683e1856604aa111c07b00be01542ed861f07c2088c043845d081e41242098d25082a33041bd83871a2e00cc1ed8e6d1a723c1c60180c71f2609941378cdd195208e40e0820f043e01a42bb867e9f2711748264e6d80f6015406984450f7a0994137827119ba32a4684820f02fe18aa3dec44501a617642c4852f08d239b482142238b1a0f84698807b00aa34e4069844304460994137827104d633746548d091982083c0bf823b1de9088e1f08d3901a6017c02a85d90bba088c3de8cc11f2605fc0bc8d0918c20d341a48f2d05660b3c1a78cdd195241761078e949f2717642c4852f07c234c47c98d251e33110c02a83811e31410e02a8f1987ba0f3a3dec3e10c3e17740428679046632a40e287bd190d088e1f08d311a72088c78c8d089d2b3a5477c4fe586b633d27c9cd310886034c03d80551ec5088e1f08d2507ba02d405d844301a6187c03d805502fe344c66080ad0c9619343a987550dda19f4234841507ee105c20c82231a2e300c7c7c2351f25344e02a85dd0cf208cc65481c51fca321a1f0c58d07c1333e02a84511f1e2ba264dc0d1018e2fb2574c0550dae19c41e783db1936333c0e0820f03f50f861f0826f04ca030405c84b90302187c03d80550bb6410c574840f082610541bd838720b2329466c8d211a26083c068845100660f6c315c62b015941660c0807b00aa034c2238f37015a343c32583df209f1d4c3768468a08f0f6c51b4ae980aa34b466a8ca101a6111c0e0820f015a192c32687530eaa1a1c33e827f15cf159411243e18b1a0f8430f805f0bc2176c2ec85df20b241742c4904f010e103c209802700360e1c061843f01ba025c06f85030a82151c0f6904715ce0f741ed8d1295cf17642ee8ae909ba2b9a827c3e10972413a82ec3e109721174827505b9e5a335282cc4b9030201ec2ed905920b6021c8248413197e32ec1bd8f36a0b7017c2ec85dd1a0634b465e834901a6111c0428679045e32841468cd5041e3c3a82cc5dd0176117465e8679046632840e28c7f0f7b083443c43e18972187c02f85e30bba0f8422d85912096413465e8cd520ae030c0408bfb04b208e43de505799aa32f418685e30bbe177407580e118b60dd4828cbfb04b227be11c89eea09b176c0439051081d412e2f185dd010a08bc11980c3038a412a1f0c30d0302187c03d805f00aa17842ed85d92086086c826808708ba103c20980c30b12009c00d837b070e031421f80dd012e037c29e854103da415c6908c9f18b2334c223820f07c1415e0c0807b00aa114479b8c83194a317c66c820d07c14156223905380aa0f741e9504d80f612e469680d30302015422380ad0c9e1d0c36b864d0eaa197468e83dd02c2411600783cca08712e40c0807b209a412465d9045208541366968447206e3472823cd0118f6334c31ac2370335187e0af815d0c6a187c68482711e333c7467a461f80f6017c2f185dd05ca3304042826b045e41241198d310372071464380310c3e34e422d904c8c3f01540698443015a19343aa861f1e32349231ac58d0bba411c8298d0104e2017c2ec83491e3a12e42f085db209e021c22e840f0826030c1c382910c6a10fa829c58d0972411c2f085db209e021c22e840f08260dec1c3843f0112414c1388f371e19414e25c904f010e176c22e840f0bc2104c1c3843f06f6017c06180df1e6e341c78e8634a09f340c138904ea0a311ec061504f9e3a33b2823c4b905ca411c65d90491a39413606185912097038412e50498bba02141358233004e176c22e8412a08f0b940ae90430b1a411622884b900f6017c2f085db206e021c22e840f08260dec1c3843f01ba3cdc061826b197d40de02a85dd197a34b4042867904d6034c81b50438b1a114425c807b0bc2176c2ee9043010e11742078413004e0dec1c3843f01123cdc739826b04653cde03d80d307ba3cda821c0550bba316c65e8d2d019e021433c826b206f08cc1ee8ca1038a31fc7f2c0ad041a00c4315c64f0aee01a202fcfd90c56034406380d300be30bc5ee8c3b1e0e16447f2503199a6)) (q (ReplayFast.packedGroup 6 0x176c056864b0c9e1d4c3a186430dda1b5c0cf8f691996340442a8d0717ca3c32574c2391611067e1118cc701221fb418e8735033d2156043805510a9067e02f82611e7601ec0c0819f1a0e3bec678419f84c20154056864b0ea6199402f819f00aa266e056864b0ea61bb432787430dae021c42ac5db07ba11a420a83cd06f6104239ac18100f60b9442a82611f26021c2ed88550182104c0138261198e01540568ccf0ca2194c2fa87330e161aec39a83210af60acc297820490ab2ba406380d31eea17d4069805f010e03140618459019e317c2ec85dd1336018442a815719e12ba602f8ae9209a4182667ccc700aa02b432587530c86177c66f8ecf010e176c7ba8d3b17cb08e422c8b09a076409a574ccc700aa02b4329870b0e6a194439986bb15d217d419082b3161215ea574c05f1e76331c02a80ad0ca21ccc35d864f0e861b5c32587530dda34a469d8be506420acc5748b098a5e081a574c055015a193c3a186d720a90c7604887ed04460c745748b0901a2031c0698f0d04c63dea584c2230fda024418e8ae91a16021c2ed80c108260e1c1bd8cc7030201ec02a80ad0c9e1d0c36b8b0904c6411c6678531171d2c261118d0b00aa340464b902d19f92ba604385db0182104c1c3837b081e10542d7853f0436331c0c0807b00aa17642ee830d05ca09cc57480ad018e034c7d88f750bea2c242988fa095d316bc29f81810bb2177432887330d762ba42fa8321161241644cd81f70b2e3292574c64f0e861b5c66380551eca34a218ec7ed00be0c7457480cf01a2031c0698f0d1ef62fd679d8f2d18bd2ba60488223063a342c2ed87ed010e331c0c0807b00aa02b4325864f0ea61d0c32186711e5e411c8318e731e0e399c22c840f082610541bd8ae90a622fd2831ccc700f606046858055015a193c3a186d720c614c482a5063992e2e3e5c78c92a08f340464f906519a53cbe1118cc700f60604048831d1a160154056864f0e8619c43f6805f1e76418c03d818100aa02b48238f2ea0c739cc69050478c961d4c332805f208e067e680819f1e5a13bc62c4f2f80be17642ee8c971e5e0d22823c64f0e861b5c29890529e77021c8314e7380be01542ec85dd194a341c0e08531069a0acc0ff419f8bb2177468083491e5a0d3c0cf8c58863b088c3f685af0a7e02440c0807b00be17642ee82e5208e17d4584904d063a034c739431d8bea177c02f904d0b36331c02a80ad0c9619443a987330dda1aec190831d069e3cea826c45920993cee2ed808700be178479d840f0826030c8269067870e037c21f4f3b8bea17642ee85af0a7e2c2466380b508b23cec298906719493cee2ec85dd1e76327a833c05f0a620f742368f3d09da311c0a181b4a08f411c06380d31ee9411e65681c10bb616bc29f8087198e0154056864b0c9a193c32887530eaa1d0c39986370dda19f436b86bb043e411c66f8fb704720e1c603842b0821411e6948087198e017c8238be51a76418e22c80ed01852f9602a83dd17c9411e2ec85dd16120c8479dc1f713352f9604385db09ba0f34233837b082a1042048c05f0bb217740488be51fe232d479bc26d1eb52f9611180911a161fb40438cc7030201ec2ed8f3b17ca0304134825f0826340464b8ccb070e14c4068820f208e33f25f2cf3b0446024468587ed20ae2f92797c35b19252f962ed80870bba08cc0138411082a104c22c81c5045e08d4663818100f601542ef80ad0c961d4c3218be49ce732942988d209a170d1c68540918fda021c1118cc7030201ec02a85e30bb63cbc060840f08261054013801b06f60e1c0488ff104c232ec65c8caf1e6e00cc1ed80d11ce602b4044864b04b21d4c32186cd011e0e7c31d851d03d902463f680870bb63cbc0608413004e177479d825f046202447c9c0d101a63dee64d8f0719b1024611a82230bb61fb40438413070e331c0c0807b00aa02b432587530c6e3edc2fa906108c23c1c03d8055015a192c3a98643010e176c207841501223dec5f485311f2541862ef859a9f6f01546568d2919be346c107803307b601a279dc7ed010e176c79780c108260dec1118cbb19863cdc7db80c71ce53cbe3f680870446331c0c0807b00aa176c82b8f3b1fe232ec05690611cce116465c8f2f082541867f88cbf07ba331c03d818100aa02b432787430dae192c3a986ed20a614bc04385db0406009c82dc411082a11a282bc08700be031406880c701a639cc061845919b21b445ff4f3b8446176c3f68087198e060403d80550bbe1774056864b0ea6190c79d8fb7045e08cc11a8027038a104c2088459082a2f962cd86d117ca409e016808e97cb2ffc5f48bf917ca0f74298820d146d3ede1118cc700f6060402a80ad0c9e1d0c36b864b0ea6190c2ed87ed010e32ec646853120a632fc7398459005a40ec0464f3b810e01ec2ed85dd198608bc1198235004e07142088c8b082a3cec018808f180d1fb625c8223198e060403d87ed1f6e32f482b8d0304da098c8139066a0af12e47db8cbd0fda02cc1118d35198e060403d805f00aa0b942fa905704c2335406880ad0ca21ccc35d8707063a0d3c1a88c5b19da05040da84ed09d1415e11184b91a6a17d47db8cbd05ca417a815c14103593ede1118cc700f606043f680550972097c66a80d1017219e469a82691a0617d47d28f93815a) (q (ReplayFast.packedGroup 6 0x1aec0488d29181740f469246bb98f6302c68483a300f6015405686510e661aec32787430dae19343aa867d0cba302c05a82610122346c1728167001e0034821821f0a5e08d48194d1b9fe23302605c3dd0cda0e8c03d8055015a193c3a186d718163d946714c0b80f60154056864d0eaa197432587530c6e118422f83dd016a02ec1d182610122176c2ec85dd07c20b9457f8c0b15ca059c2fa8d1b01e2000c079838700ce3094208812d009e0eb408a43e18ca21ccc3838091207a0f827b2c2610592081c29783d28cdb0e8c7f8809100f6015463d866d1a0232ec0b2c2e5015a19343aa865d02c931ee0bf81811a1119b603d8055015a19b422e83dd1e1a338a336c3a304c215fc1648206833f193c3a186d70c9a1d5432e8f192086067c68143a380be0e8c3368acb0b1e098c1a384531a423cec4ff4acb888a3e02336c66d0746017c2ec82630bba0d241ad859719e119b61d18f2d1f920e8c2c783470bba098c02f85d906920d6c6498b7908c2017c2ec82630bba0d341598349069e3cb42f085df0a062b2c3364b7980be176413185dd06920d6c7968c4e959701ec02a80ad0c961d4c37686650122176c2ec84ef16f62de40d08571100e018c79e4807959602b23f8c5db010a408440343a38fe20e8c2cb8d068747024402f83a30882163c6638d3d08a63dea1d1c7f10122017c2ed85d90bba31ec2c78f651952329465685f501da2bfc40580c305ca0e8a7b2c17f00f6015463d858f015a024402f85db0b5e17642ee853f1ef63e0c2988af9170a0b942fa8f6519813e0e32687550cba05fc048807b1ff931ee2c78c7b02fe01ec02a80ad0ca21ccc38380910b5e14fc687817f00f60154056864f0e8619c406080bb0122176c2ec85dd200614c457c8b8505ca0c642fa8cc11f0607fa801c17f00f60154056864d0eaa19740488ffd87c23f9617281649f871d543714fa1810a097c0614f93810e103a5fcd04502cd1fc63f88bf91a013e062238d2497f32fe43f8809100be163c7bdc5db0bb217746928d290bea2bfc1728cbb1ecb097c7b24f7580aa02b432587530c6e01a40028f009ecb1774042822f1ebb0a3c0614bf98fe234043f8805501222fe463d4d0f995240f46564c7b8122176c2ec85dd1a4a327c69485f515fe0b9465d8c0f18f608344e14bf982fe110406080bb00f6177422e8d1d193e02b4325864d0ea61d54321865d0cfa1b8c68783ff000e0ff465d861d045e2fe411a808e9a1f02d405d807b082a105c20c8d0f17f218740258cbb202e027a76dc4610bbe178428180910bb6177469e8c6307c213bc76d47f187ba111403d80551eba342464b81810b1e342c29887f09ebb111403d805502fe02b432787430dae19343aa865d02fe0f74222809100f6015481183cc9e5f01ec02a80ad1e1b0154326864f0eaa1d0c32e86d7079a067e0bf809100f6003c1c0816705ca067a77dc58d1a153b3e00383cc9ce717642ee81791eb6314268bc5db1a27021c2094ccf8da61d4c376846c97eb02b432787430dae0f745f2c38107992c2613080c2960f2ffc30e8cbe863b197433e831c95bf0f7c23347ed8bb21fb218ec2e502fe01ec2ae831c8e6b0e0402a80ad0c9e1d0c36b8734946f0154298820d1e010f8632787430ce2192c3a986371986021433c8cad00be01542ee900304be08340dd9013046607e4096802307c11fb61378efe8ca7194c68e84430b1a3482329c44b088a1634696422380aa177464f8cbb19a602141358233041e06e40fd419f8b1a40da048c2230122067c6928653146e215468487ed02f23e023f6cd3d0fda114c03d8055038219b42988b071e01215651b807b02fe0b9442a4a37818e034c7fe48559a7a176c6928453010e0154056864b0ea6190c42a8cdd1f8634e4783845915d2300a42acadf1a7a34942298055015a192c3a9864f0e861b5c42a86510e661aec32687550cfa1bb402f82611e7634e451b90430a5e080c10381b9056608942b88320946f021c2ed837b20b5215669e8d2508a60154654853107a5194e11180911a7a067c6928453010e01ec6608679195214c451b86531a1205fc42a4a37812233040cf80d120ae097c66e4855810e19e46548adf1a4a215451b8b07841e337256fc5db1a4a0f6c1ee8d171cce34e242acd25010e017c12f8d131e760f7469c419f812240640cf46d1995234f42d785dd1a4a14fc2988b068c3b097c368419f8446024469e8d31089e067c68486531982157430e87ed99522b7c7b4461d8122194c660807b02b617642ee866d19ba083c4e8861d1eba265a336c05f0bb217741318fe50691194e03d805f00aa17642ee80850cf209a47848ca904660d341a4823503720714159834f190e08340fc86750cda1c2c3a986530d0e02b413e817919ba3cb4630419f8446024469e844f00f601540bf80ad0c9a1d5432e867d033e3fc4660855d05ca0c76112800d02c1067e11180911a7a113c03d817f00aa02b432687550cfa32a40cf8cc10aba0b940e08224833f024465482231a7a113c03d817f00aa02b40cf8cdd041e0c7239ac53107a90c7604285dd1dea08d411881c50482321a0cfc0850c961d4c321809100f6177412f86d1045e403c60140918446017c3f68091063a1cd40cf80cf018e034c786826d17ea3da20cfc09104461fb418e8735010e331c0c0807b00aa) (ReplayFast.packedGroup 6 0x4aa13ec7f11a0231ec03d8055044602b432887330e0e024468787f118f601ec02a8223015a192c3a98687144e02442ed85d9041e201c13e8d291386176c2ee857115f60c4c14148078fe232ea13ec085015a192c3a986870bba201c78082b303722aac118823504f91fc663d807b00aa088c056864f0e8619c432687550cfa197432587530c6e289c0b290610fe22bf41728c971a16083c2988f7e95fb16bc29f8165012201ec2ed85d90bba2bec57f87e102ce2be400680f30ae2087c6128fb7046a08e40278c0715cb038404d47f1844631ec513807b00aa17743f88c97196a342c10780850a623c040dc8231046a3bd23f8c091044631ec03d8055015a194439987071a1e024411185af0a7e31ec03d8055015a193c3a186710c961d4c3438a270bba083c3f880851dea0a0c11a8aab04620acc0dc81f88fe3176c2ec85dd19863c8c2988af906322e12111c2230b1a289c02e80910bb6177465287f11a0d088e2c68a2700ba17746528cbf1a0e02141358233045e05fc0dc82350445289e02e81650122336457e8ae50c8b334c7b48c8f19be178c2ed85af0bba14c429f8b8115f226f410686450436157410e8cd5144e3c1c12c4645995e09a43224afd82ca334c0b28ccb02fe01ec02a8ae5015a19343aa86e301220e8c7f88caf18362152572c16500ba163466c471d809e1c7202ecacb00b91fc610787f080bb11840b285df00ba166a336c20f171d088e03d8055015a193c3a186710122083c77b81f905662aaa02ec05d00be17642ee822304e20d3433682c519d119b60b28cd300be17642ee8271069a0acc03d8055193e349410781811e1e02b47898cba8447017404885db0bba088c7f887ed08ba34746808cbb05ca156457d422398f60174680805d0cda024403d8055015a19343aa865d0cfa088c1728167001a08ec10f422382ca01ec02a805d0cda02b432787430ce22b9465d85d904d61624297822295cb024403d80550bba02ec0608c7b193e340410780ad0c96193c3a987430d0e19c477a8283046a2aac11782b31df232ea336c16519a5017623081650bbe01742cd43a38b5e14fc2ed85d91996323c66f8cdd033f17d42988b8480bb0e8c1ee80910bb617642b7805d061a09c42c485470a8a2cb47308b2a80bb0e8c3f68c7b07ba01ec02a819f015a192c326864f0ea61d543a186370cba1b5c336805d05ca325c1078ecf00d10176048807b00aa176c2ee8ae502ce000c03480670a9e017457e466d80f601540b280ad0c9e1d0c36b864d0eaa197410d80911ff22fe20cfc66d07460f7403d80550bb202b45f2904904d6402c0cf4be580f60154056864f0e8619c432687550cba192c3a986870c6e02446468cb5041e01a4001800502ce07e418782828cdb05946658caf209219b21d1c46102ca177c2cd83a30182017c2ec85dd17ca3d6c63d4be58746030402f85d90bba3d6c22e807b00aa02b432787430dae0f7402a8f0d17ca340a1d1c46102ca177c1d1859a9837332c7b28cde874703040b2805f00aa17642ee83a3030231ec6548cdd06920d34107834f0566202c74a8cc09017030405d85dd046608bc0dc82351e990e8e405805f0bb203042ee83a3069a0acc1a4845d00f60154056864f0e8619c460d8e6d1941306e03d805517e9202e1d1816500f6030405d85dd00be17641a4834f101608bc11a845d00aa02b432787430dae19c460d87b11dee14bc1078f191941306e02f85d9018217741a682b30176323c322820d1ef1202e02a8caf191a083c60d47f185ca2642336c3dd1e5d0e8e22e80b501760f740b2807b00aa02b432587530dda11a47868415192e340c6658419082e083c77a8bf11f1e33f20b2c05f04ea0e8c0b28acb0cda40c481a466d959609842288d391e7616444ff41658746098402f8e730746098402f85d90bba3d6c0b2866d074609847f882750122017c68d90310fe2349476d880a8fe3341c68580ed1e761fc40614edb8bb617741728f650fc23b6a405c5db0bb2330c65a8cbf0bea03b440580c29a3732ec68d8d011ef734947b2c5db0bb2177417285f515fd346e694845b1a410f861f080ac82cb346c0b243e19f8619320b2c66d074609847f8809100f6017c02a858f015a19343aa86e31f023d9403d80550746098433681650b1e02b4048805f0bb617642ee83e105ca2bfc3f085f51db7030c0768d3a82cb01ec02a8165015a342432687550dc619b476d845b1a71059633683a304c23fc4048807b00be01540b280ad0c9a1d543718f7b1f0332d46838d0b1e761aec6814f7b80f60154056864d0eaa19740488fe507c1059603d845b1a0e059465f466d8746098402f866d1ce705fc7398f2d18f519b63368d1b8746017c2ec82610bba3d6a336c66d1a3634923f8c7f11a05346e03d80550cda02b42c78d1b1a0119b603d80550cda163c0568d091ecb19343aa86e31db70e8c7f88855812201ec69e8cc110aa1aec698466d8cda0e8c1308ff1012201ec02a85db0b1e02b432687550dc6346c65a8d0b0d76340c04390409a3719b41d182611fe202440ad805f0bb617642ee8d1b01d2030c3f0880b0bea293268dc6510e661c1c1d18ff10122176c2ec85dd1db617d457f84e705ca13bc624466d8746098402f85d90bba3d6c33646bb87023e2a336cc7b0d763404336807b00aa02b432887330e0e))))) (q (q (q (ReplayFast.packedGroup 6 0x294141800300be01542ec85dd185630bc1078223010a3c241348233046a0d241a681b91e91088e001866d014a0a0c02f85d90bba20541118c2c8cdb017c77e805f05061b7c39a8ab30ce21b34141800300aa16bc6158c37185e083c33683470a7e114c298900d0f6a3c3a338c05f1dfa0a0c338805f0e6b17642ee826d069a0b140018c308ce319c436fcab301a2033c141800310a6309a338cab30d9a0a0c1868003185e30e46158671089e110c77d8c3a8ce3083c0018c3900fe0a0c02f80550bb217740568f0f0c9e2054616874304e219c47cf834c8d9b0a0c001805f0bb21774131834906b63fa21bdc44b1a010a0e0018283156630ca141c37b00060a0c3668ff10da602440018a27000601547ec8c2f1ec230fc0688453015a193c3a186d70dbe3dc468b46df8bbe3f4a369c45d0fd91b3600180910006289c1bd82831fb219b40018055187e30bc6158f9d08a6034410786cd1a2e0e1c61a83db1eea18a400481fa8d9b000c22c87f1187519b6001805f00aa11748248d17004a0e1c76f8c35185e30dc6158f6100660f6c068820f00d218dc3a9864b015a11142c68c3a8507266c141866d1fe22acc40a466d86f60a0c55989ff000630fc61c8c2b012201fc0018c2f01a21cd2141c283133519164b18961062625da141c05f1dfa19140018c390fda0dec0018c2f000630ac107866d04d630b40e0844b00fe034434980550bb617642ee8091015a192c32787530e861a1c37686710b1a09fc14181f91876087418a83dd08d20fdc57f466d8702000c34985db0bb216242a3858d18760f743de83f7134919167ec80030122116c322844100aa30e461d8c3700fe2fd2207c3811e690dee0018feb0b1e017c2f085db0cda0dec7f882611dfa1b7c40a8461010e103c209906716110dee4cd858f0cda000c02f80550bb628dc043840f08261054012837b070e3b7c61a8c3f1f3a00cc1ed845307aa1b4c3a986cd073e000c2b08692946f017c2c78efd146d2ace02f8efc946f27fc0018055187e30ac61c88150a620e0460783d518521b6c0dd820d0e1619d40fd481580063f5a336c8150cda03042c78ff11fb21b7e001869300be30ec61f8f3b0dbd19b6001866d144f3f6461b466d902a0304001805f144e3cec3364a27800602442c7805f1dfa110406080bb00061a4c2ee8c3f185630e436f807f181e18741198c2917ba06e40638a36902b20544cdcfd9000630da40ac58f1fb22052428ccc30a62323240ac0d30882000c3498055187e1fc47f88f610dbe02444cd47f1800630fc61585310b5e14fc069844100aa17640488c3d0bea205433cc0ad0c9e1d0c36b90528cdb3f6461d46458006017c0698efd18750e8e79c86368123060c7ec8c3c80bb02b4827864a801b015403f8f631e31000e02f80910006031406880d3001a017464d8cd9010219140b2c2711e3501760068003019e2de2006c00301a20244006816500ba306c66e41658122000c068800d00ba326c65780810cf20e8c669405d8122000c06880c701a600342cb8cd91a0e34ec5838f651a7100360b2845b0b22000c068805f0bba176c04880d3001a332c172899100060344067805d1895059600180d3018e034404885db0bba33646838b0705ca264400180d3019e317c02ec0910bb61774030814310a1000e0488165000619b402e83471ed2202c7de820f0fe119b600180910bb617642ee866d00ba331c51382e515f62bfc2ba8d3c95570d4456d4a27800601746638d0880bb163402e49bd847227ca02ec05d1a42000c02e84511a7121565558ab28cdb000c3368cc71f2e34f2405cf7719bd19b60018653197611446604653a092194a006ccd9195e09ac825400382ca02445138003001a0d1c7b4866d0fe3176c2d785d9138626fc2b8853f13791f8602a820f10150036001805d00be17642ee8271069a00342c682cf19490036513800d00be1764001827d8bba088e138834d05660d241a7800f80aa4172006c00304e2289c02e858d00be17642ee834d05660d241a78055197e021433c8f090466329411a81b9041e3d32001ca2702ca024403d805518f602b432687550cba19f41118003001e340463d807b0bb6177417287e102ce418400680f3043e08d411c82371ef609f2007c0030446017463d807b00aa289c056864d0eaa1b8c32587530c8602442ed800f1a0e342c35d8d03010e3c1c22c8ae917e1003e001822318f601ec02a8a2702ca02b432787430dae19343aa867d0cba02442ed85d90bba0b9457d8aff0fc2059c007800d01e6087c11a8239046e418413e857107a909f66128c07191601345724003844631ec03d805500063fc405686510e661c1c65a827d19860244605427d80063fc465a8223198631ec03d8055015a194439987070c9a1d543718091207a2152111c05d18f601ec02a8a27000602b432687550cfa19742ec826f04fa1fc41118d068fe30174048807b0bb6177417287e102ce0034079821f046a08e411b858d18422ffc64187ed009a02d404d427d84de3fc42ec8cbf0447116c77f400398f6289c03d8055044602b4325864d0c9e1d4c3aa87430c6e197433e86710fe209f4680809100ba086c68d8c7b00f6176c2ee82e515f6059c006821f04723ec40018fbf1959000e63d807b01220b940b3800301e2017c02a820f1df2187c0324807825a) (ReplayFast.packedGroup 6 0x176c340869301b6030c22d85031f0a1eec6528c470f7a32a23ddc07b02fe0b5c32587530d0e2acc6308c8701aa082c7f1469380062ecc5d58faf0cce015c1a88ef68d03000c2f085db0bb2177c2ee8bb91896337406d84b90186116c2818cd909de2c6c57a831316f509e60cf82790d26061c0018bcb0bb202fc05e85890162178c2ef837518b61a0413d469384f2061c2ec8279017e02f42c480b10bbe178c0cf837508261874340c03f0cc3151c0384279833e05fc03d800304f22f2c6508cbd00ae070417286610d0200fc73e8cec8d0332f466a85e30bb617642ee825917f608e406589f3043e27e433e87550c9a02b42708d308cc332f41728003179633542f185df06ea316c1a8827b07cb036c01f85db0bba2b6c2ec8ae300062f2c69884dd132a2b7213dccbd19aa178c2ee905084f3067c1f289ef157a2bec1fd8ae905ca176c0cf817f00f6000c2ee8bb31f9e2f4c02b81c1134a113434981410eaa193433786b7015a09e442a8adb056609ec77c427985ca05fc03d85db0bba0d3c80882b3025603c40b386610e661a0410f827913210fee172819f02fe01ec2f185db0bba09644de8a270472032c4f987bb13ee12e41fd8ca9015a070452a49bd8006176c2ee8fcf137a2e8a57dc2e50bb6000c2f185dd1772337425c89a513fe095463689f3047a2fb4574c03f1d092af60bf8003176a32bc6468cc100ae113425c89a5157a2b9601f8e7c957b000c5da8153198203ac03d8beb019602b432887330e0e06bc27684e49557095404f49ef8bbe178c0cf83750826187401f8aab097227bc67a4aab807e2aaa559c4b9155726944f7c1451f4d18762f185dd04b22aac172861d156612e463089ef18052ace2ed85dd15b627cc1a8823917c118762ed85dd0c3a3372555c5db195e3124660835112e312e447b44138006176c2ee8bb517722eac7e782e515550f960cf83e5082632341728971156600fc73e8c929567323c6468ca50bc617842ee825908762fa420c823913e12abe5598ca892e3104c64682e5033e323c2f185db0bbe17741ba8c4706a23f0456d4413833e0f94209885380ae05fc4b88aaf05ca07045598d390886214a559c971007e12e473e89a490a7038c03d8cdd01b2214c0564aaf807e330451bc4b9134a266e0a98fa692e3178c2f085db0bba096421d897105ca289c4cd8cd91a7208e425c89f2944f178c12c85db0bba2fb460184b913e618ec4d289ff808639f24d2c5e30b62177c168837110a9266e2ed85dd083227c45768239097233724b8c5e304b2176c2d885d90bba32bc5f58cc1197e12e420c8a0715da2d2c31d8319008639f41688abc8827067c1f285e30bbe0dd44b88412932b128c24f806e92e3036c02b817f00f61f8417281c105ae214e32687550cfa087c11a8f5685af214c66c8c5f1a72035416b4853888602b406c80d718951f862ef85e10a06176c6578c49198232fc3dec351097213bc58d44138bbe178c0cf83750bc210ec2ed85dd08260b943f0861d89722392209c5df0bc2140c6578beb1892330465f841906a213bc58843e582fe01ec0018bb3179e2ed45dc805701b2110c17281c1015a19343aa867d043e08d411c823717462ebc040804907ca037404d43e585ca1ef20cfc0030bba104c05b80bd02ee067c61c8ba7185601fc02b88531fae30fc607861d045e08cc2278c2917ba08d400c803707ca1ed406680c918763a1461343e580062e9c20d8419186a0f9461d485384ea3f82428c55d155d20560018bd71ece2f4a39ac4b91eca1cd23f8c5f509de2dea3f0c5dd180634e420c88e08f7b177c2f085030006176c2ee8fcf17a62f3c5d586d189de2bd20cfc19f1a06325c2c78d0b1a0214c42d7853f0bb6342425c8936833f165c209858f0b5e14fc0cf8d351f4a34b42f085d90bbe061c62d85031a6213bc2fa8b92833f104c2c789ff1f0a01ec05e80b70bc616c42ef85dd030e067c3688283181e08cc3de82d106e6215425c8c871a72318430e8c030832033401b8f9888271fc40018bc101ca104c2ee808504be1f8411947bd81ca1ef23f8c58f0bba104c042825f0466067c07287e0833f16bc29f80030bb617645d98bd717923f3c0cf8bd28fc3008c2d887bd05a2051c09547bd803215ca3dacf95011d1b36462831511b9104e209858f0d9a3f5a39acd3d0bc2177c39a46cd8dbe1ed4741813f0b621b323dac5af0a7e1ef43da8d028f7b0b943688d3520be17d469846d185ca17642ee87bd0aba2c342fa86d08f7b17842ef8d3d0972165c39ac5030e6a34ea3dacc971a02342c298855d12a11cd62ed85dd05ca3d9457a84ef18c51b7e00185db0bba2f045e58bd705ca15747e78afa8d9b0dac168812b002e3c7a349c65d0972000c7f28bc08ce3341c06b8c508cdb000c5d580d7179d09f632887330e0e330465e8cc3089e09f461644138b1e30b4141ccc30b5e32ec4288cc10a7e3df213ed0251969088e01f8fa6815712e467a40a58972017e27784e4800717642ee805f05063cdc5598223010e1b3433680a50506000c02f85db0bb217746158c2f015630b41348349069a08cc1a782b3004e1f8420940ab8d9a000c6178c2b041e088c61b866d01560294141869300aa16bc13e83470a7e3e744ca89711efe3d043148f0707ba30ea13ec66d014a0a0c02f85d904f9088e55986cd0cda)) (q (ReplayFast.packedGroup 6 0x39c73b43fd8bbe178c1ba8ff1195e330c62483510d250b5e0cf9061034316340d042838bc2176c2ee803f008a10f447288ed07ee23820d0c05f04de067c2ef85e306ea104c0bf8ff11ec217843f680bb016a02fc30e87e105061a0401f82d70c9a193c3aa87430cba19f436b83fd034201c410183eb038610dc55541a19fe20a0c0bf852f03420f5c03841a183420f3c6928d2118b2036462a44139fe2104a13cc27918be03345f0427981ae03245ff41a18896110c690419f80be3fc47b080030bb631ec0cf8bc11a0632d46288d0901ca113425c81a11a1615744028d010d761b8c3aa864d015a03247a78bf0834334242268c510b22341c3388d0109de016405686510e661c1c272419f80be3fc40cf8d31197a0b940d08d350bea165c58041a19a62316c2f085df0bba16442818d2d09de239a0cfc05f1fe2163c40a819f09ce068469e8cc1059209e20d0cff10342139e67a84b919663d9467c41a189720b2442a419f98f63fc47b085e30bbe0dcc0cf85970c8a139c63080d708860682322cd390e6a32fa0d0c5df0bc2140c2ee81a109ce34f466082e50aba06f43f38fc50449139e2ef85e10a06176c2ec84b90e6a330c3f88c488507177c2f085030bba016465d8d251a42316417284ef0fc506862ed85dd18d2321c62182e509721b420cfc0431d460b4c501405f8342017c61c807f033e30cc6158283186230bc0018ba70bc617642ee89ff09ce30a46168255041608dc3224283986602446178057187a30540018ba70bc6177c1a7837113fe30a4105880b15ca2f720dcc0851cc906860cf805f1866177c2f18375185630bc61380d5187201fc0bd8057187a3054056864b0ea61a1c332835103423f8c0018ba701ce082c7b98c28834330f461380d500062e9c61c85a90bc2176c2ef8c3b0a0613bc58d81a107ee04b458882230875017e0cf81b91a06017c64b8d090972338c6658003178227fc63a820b09ce332c63a85e30bb632d412a823712d5017e0dc819f1a0601ec628817900be3f6c6658c5101aa325c02b80ad0c9a1d5433e8d0b00062f0483080e707e20a0c0388cb5002a194a141c003178207042ae8221046a08e4141465381ce178c2ee83f11ee601c400c803f04ba08c202fc05f192d0fee135858885073d5c5f8427d808601c202fc58d18a205e403d8ccb01aa015c684844d015a194439987070972017c68342798bba0b9442841b984f206e40cf800304fa2f2c69a8d310bea0a0c2738cec8507000c5e5866113fe33b213ec3fb04f206e40cf80030cea1b7c13e828317a633d4273c0e3010a17740a989ff0d5601b2141c44f02fe12e42fa89a5030e0504741807b050603740d642838bb617644048653108602cc05681b50ca213b4399870709cd09f60cf81b904f21b7c1fd86750e1209f46548cc10506214a13ec19f037209e41fd867509723d944d2827d19191c260018bb51f9e3d945e946df99ba1eec25c86df134919d60bf800317ae337c6568d3d01c6015c66384b9134a21540a989ff0566322c0c381bb041606d40fc84ed0cea1c2c38484e487f709e40dc819f02fe01ec00185e30bbe0d3c1b883fb1796328466a8d3113fe015c6638c7f0416202c5728bfa8cc331fc66a85e30bb2177465e825505ca3e421fdc5df033e178c1b882790372000c2ed85d907f619844348bb3195212e42fa880915ca1ef2434c6610dbe015c3de8ae500063f3c5e985f50bb617644e190070ccd1ef622786df010a05fc03d85e30bba194c05987bd02a627fc12e8231003201b2405c23f01963bda3dec0031f9e2f4c42180ad0ca21ccc383903c8cc31b7c1a7817f00f6000c5eb8d3d02a627fc66386610446301a330cc8b019608fc33046df810a000c2ee8bb901c6054c4ff86df0d57006401f86ab04611b7e001806d17710fee2ef819f0bc60dc413c80030f7609f45d98c8d155e0a0e57483fa84fb067c0dc82790f761ef413c844f04fa06e40cf82830dbe2ba4429427d80ae067c13c87bb037205fc03d83fb17d6032c13e80ac8f7b000c2f185db0bba2f5c6618a4d1a7a27fc25c8255191608dc4f947bb80062ee46478caf15f6214a330ccad1916015c1058ef684f3177c2f1819f06ea06e413c8cd518b60d446988d350bb217d448143e585ca0f9213cc19f037209e40cf81b90bbe178c1ba866118c63d9c630466186a21984349c55311fd19862ed89711a7909e62ef85e306ea000c5dc8c8f1896202c66f805704f23372329c0850bc6177479f822e84f305fc03d85db0bb212e42fa89a5163a05144348197032a139c0568edd0e0d087e172807b0cfa0c7410f8239180d06e60cf80030bc6177413c808504d608bc1198019038a09740dc86610ca62f2c4cd8cec8cc3061c0dc46538bc6067c13c808504d617741178233038a09740dc80dd003205fc03d86530186116c7c286610d26266c05589a48d271774135808504660714117823500062ecc7af86671de919860018bb9146e33720dcc2790bba09ac0428233038a08bc11a819f02fe01ec0dc8ca119aa31fc62d805704160d4406a86531ded06e60cf8279010a09ac2ee8233038a06e400c85d90d2602c405f85890f7619840018bb317563ebc333805706a240723ddc019000619845dc46938bc6021413585dd045e08cc0e2825d003208d432985df0bc60dd40bf807b0bc2) (q (ReplayFast.packedGroup 6 0xfa61f480728e77009c0f74739839207ba39bc5930be1094e12985f08e6b1b2c73586370dba01a400383cc8e671b2c794472d8e5a0d0a397c57700d11cb613886008e53063c3464723806a022a2eac04901ba094c04d435f86be175238dc0eb035d0e261c485b48e2b060436545d58baa0b6a2ffc2710bfe0d2a389c60d0c01052e071814b1ed91c2610580cb006e08fc384470d81d61202385c0e101351c2603c8f6e8e0f01e43da470580ae3c02006c44b001918a602c86288df701f478a46f581a62b7a375c4471e791ba603f8f8a8d7701fc35d46e788aa40f2371c0791fa11b8622290428dbf01e481346d7809a07a2201c0031cd101a602a806880cb0154032406780aa019a035c05500d507e602b81f8811f01e4047422180fa08820b1c07b02c5059e03d816687a301641e843cf80b20f3a045c0790115100603f8400879b01641e643d580b20f521e9c05907a507fe02b81fe83f7015c0fd41fd80ae07f21ffc07f07fd023603c808c844b01f411243fd80fe100a0a0c14107f91b463a5873e8d431d2c35046cf8eae1ba2310c7430c411b2e3a990288c371d4c30d46c98ea61cba35fc7530dc11af636586c88d371b2c34d465b8d96196a35bc7150e251ace38a87048d571c5437d46a98e721ca2349c7390e451a0639c871a8c4b1d6c31244578eb6115a33ec6bf0e6d19d635f870c8ce31afc37a466b8e661c1a334c7330cd119963aa86ce8cc31d5433545a78e82169a312c73b0b4d15b6396856c88af1bac22b40138c4a004a310c6210025186e30d80128cbb09a419482328cab015c77c416182f20582301c5d90c05194e0428eb28817021c20540a38102028a04fc081013d1036043840c8823021c2084233810a08ca115c085045508b6042822c845f02141174231810a08c2303c5d90c0d0bf62ee82fc8c03176430046058bb21812263c5db098d13262ed84c8898b176c262409d8102027204dc0810135028604080a08a5b16e429644958b761252181c5dd06050bfe2ee82fe85f7177417d4171810605c20b7c08302dd05ce04181728997176c26540ab87ea02aa048c17f01210e8609d83a08ca3010c738464f81ce3dca326c0451cf5192e0018bd68c8b000c5e9463b80062f3a30ec003179516a60018bc88a93000c5e244e780062ee2272c00317690f960018bb2874b000c5d7437b80062eaa1bbc00317490dbe0018ba2863b000c5d342d780062f02141c60d0be109ee0c38141025504de0c381370d19058603d80f302c109e61848254843f061c09f812a83ab03547f1419f8dda11aa0a9c5e70bde0dc2056c3770bd20dba055cfd900be17642ee80ad068a406c05585a900be02b4359821e8157017c05686b3186202b402f80ab0d6617642ee83450bb632cc14688e5043a2272055c05f0d6602aa056c27b01ca02b404281530032049403640ad84f6067c0ea80ad0b52087e2ed80ab127107560728f5701ca020401f85b10b5e093c7d3807103aa047c014809d074a0e32056c5e100be3cb42ef80ad184e30f47eb8bdd0b2210ec61d850309de106448c40ad80be177413185d9031e0d2405685db043e12e43cb421f843e3302056c05f1e5a3f2413d80e5031e098c03f80c308820a0c6238c6118922f8402b84b90aba3bc42c8827918be31640568419070219541ff86bf0dcd0a0e02f8f2d1f9209ec0c7828300be067c0c7826304f603942f18f2d00fe176c2ee8cb30aba3bc42c882791f0a239410e889d1e4a096c09680431d450a0e13180e5018611047968fc900fe12e41fb8ca91806015c0648f991e4a00ac7aa427b833e029210fc28d1e4e1dca0cfc6bd00bd054e2ee86a8814b000c5de405f9fb2017c7f880a518723f5c61b844b0702067c10f8c3100062e9c071815300da005c1fe421f9fe23d846198c2702f630dc02c8c2f01aa02b432787430dae0d44137821f03863d44101421f985e30dc02c826f1fe230b47b08c29046e14f43d8419f814a017c7f8858f1fad02960cf8ce3033e017c052821f1996000c5e080e31fe232d468185e30bc2054c4ff806d18ea095401f8045046e2fc41bd8cfc843f000c16b8bc0833f029413d8e83014a09ec07183e505ca017c7f8828302fe178c2ef85dd069e0dc40a989ff00ea01b412a8019007e067c27282b320221adc3aa821f19aa18ec449421f863a337c64581bd043d139616e854904090ff60c382c90255067e13d805f014a038c2ef82830bc60dc40a9806d0032067a13dc3e505ca0a0c052805f1fe20ff413d44138386067a1fec05f033e00647f883fd01ba02042f1819f0386095404d419f84de067a1fec0031772178c12c89bc87cb029402f8ff1050632cc0018bb501c632f465785e30bc2054c4ff806d04aa00fc0228beb0c7632e41bdc43d08362262141c05f014a163c14182d781d2098478f8019040604fc2a3807485073fc413dc0030e122f5a0d0c1870185067e29e8202814b017c7f88f610006178c0cf81a11782340c6658cb504f6342c2ae80a501ce0a0c0388043007e095431d88a48507000c1f88bc0814b0684681805f1fe23d840cf80a484f71634052c37b18a205e466580d51a02016405686510e661c1c68380a51a1106862ef85e3033e0dd402f8ff1000606845e58cd518b632f413d835107c9068602f819f0bbe178c1ba81a105ae0ff420982e50506) (ReplayFast.packedGroup 6 0x3b442e944f789ee13f2617c1e90a5913f627e85f0981330243418c2e9e27182c2f84f0f893a06ba786c4ad03593c060be819c9dff08fc0454efd89fe06ba77dc4330e6d3be601a80c901193bde2598ef189ae12523f8c23f011d0db61b687f09dbf39ac338846a9dbb06ec0fc46318c62174a76dc5971b853b3e6a78dc907ba372a3acc1c10e09189e10686268cc31d642e641e383c609fc33086888c6b18d427240ab81561872759cfab1fcd3a8e1068e009d2b172c312874486cb16542f8836505c13a3e1848b109d0b185c65d4e839da60ac2740c3db1c7539f670a820f1c4d39ee2dc85f090ab10d442a4e7789ae2e4a739c5bd0bed39c60ab81ae9cdf1d1c76982aa9cdb077c7ee4c9b9936174a734ce371ad50f3e0088005079d399620a83c49c6f0f741ef8e369c8318dc79c83cc949b2934046448d820e1232345c68b04fd368e18a8ecd06a61af43b24d3d84860a4a69dc30506e934e65138fe69a6b018c6a84d31841e08346fb4d2d8e0a34a600883d49a4b083c7144d218a9607ba3d7c5ed0f5d347631e86d907ba0f3468dc00700cd28de0bd8a368c5318a40fd4d0f846608b414f8d0b860e0bf2684c1bb03f5341e233872f8e5e1bc2681c03f01b601ba1f4c04507d1210e305884288170e1c2054d0181e6058a67ec0cb1f1933e60e7820099eb12e40b34ced81ba026a674c38b0b69338e07d80190225337e26884070989337606d807099b30eec026852c99ab065c669cafb0ba5332e0d584790a05330e22e838b081933065558e80977b0c145de4cbf917620cc0838928997b080c00f80c29977177418285f0997315f43004cb58c323a3a636c04100e5167e2cf85a118d91dce197877297bb06245ee4cb389ba12ea657ce3d1ae20f6c7204cad9abe38541ed8e16995308fc6d145a783ee169a652c01f0401328623283931c75320e26a8c82993f06a41bc47f98ad61fe264dc7471da63f9a3e2c5630f89325e0408015010a007c0f7825a991f02040428258991b1a0434b4c5f8612317a645c2970559321e18c8e609907021c040847708751fe62b287f898ff120c2444c75810e020c26784c88ed71dac3bc81070f2131b62448c69855a289e34d86fc8ee7183c30245398a7216d211dc23b003a02dc3b9812a8f5f289c12d477389521eaa11dc7af0f0a1dcc11d4c638a2216d2630c015003e07ba3b9c77f061e1dcc3c4423b8f5e08ec3b9cc610ee615943d34c618bde317e04080851fa91f260438083099508ee3bf87af0bde1e140408085053a17043c482bb0d3e1a8431786c51cb20d4c13a823b04b21dca3d7c77f0f0a02dc00e812b0f5e318424e8c5e8f5f1e1430b87c90efe316418683190c0a1eba3e4c29d05321f22630cc4b0f2d31662e08c5898bf170414e87910f12120c18782bb0d3e18bc39e8e590aae1e9a62dc5c1053a316615d8c518b9618cc3a844bd89ba12f2625c08701061322624cfab0559311e01680671f961b7a621c309051a0de261ec5ef06f130ee0ec8de0986b099c0e582029867098429949a3936626ac1ca89a2986307440e985b4985f01f47f64c2981d20dac1494c27889e0e0429883d4984b14c41e94c21881a344c60dc4d1098d305603f844d0d95303e0c18f8c9817063417b816e980f170c2fc4c0381d22ffe0c480c297f7097c1218bf9838a08aa5fac04300dd1d663ac874497e32f7406180831d252fb620c84171b192fae07580dd1b250ffe25c83fe97d3013408c4be584c60a4a5f0c55d0af12f76042826901852f5e7d1808a97a701445e7c52b03dd0a2e14583091797025c12c4bc9837a08dc1104bc5861a086c17d409f81be027a5e0c6950d892ef61918bb9853e0bea5dac6b70ec52ece30985f0975f134c2f8411d81f205ba08bc11d002e045a1e3c38f090d0ef61de801b078d2eae30885f0974f0a5c18a83531fe63aaa5d2c4dd09e52e8e18982ea97270ed424a4b8f852e0c5415d4b81876a14b25bcc6ad0d2a3f9a5a5c30d05f92c7626e84be963701ec03f8add09061c0c37c84889623185c2f84b07960e0ab2586c5150a2600a2583c5a10b952c061438f5c95ff0c1c2f84afd8b06030a57dc84d06a92bd6146859a85db0a641764ae9838a08b2572c5cb0e921c9a571c70315bf1d242e54add89061302004c0570db63e247828f8d001207ea56dc07f089e1b2a55ec08101ba030a559c01703d1169e29a86930b4d2abe025809c95573e4c6898387036d295602681ee949b3e8c36a43cf879e0e8c0344a3786a20c6a513c5b903dd27fe26684d502e2005c04e49f9807e027210fc0fd043d27ce0c580fd02dd27be07280451cdd26f609d812a934b14ac1f383c0933713342624995830a05ba4b8c0cd0072107c04747bd81d21ef20dac18706c206d24b5c0e9035921a605e81ac90ab09442f848538dba0f32428c07d1e61210e2c08600902b124c1e1480b830e06b2313c1bb2026189c0fc4809888e1b2a402c18f01851fc61b285f08fdb183430247e7805a0f7c20f80670fc73f2c04647bd830e1ef23f0c5950be11ef61b5902a8687063c131835b058e0d0a02ec44900b916662cc85f08f7713e42f847b5818212023d8c60f1d811d6e26b85f08eaf0d2c14f8e928eab0c9c0614013833a19a4009475386fa0f320b2c18f02c91d2e1c483c28e870b2c2da474185320b9a39fc41f0119)))) (q (q (ReplayFast.packedGroup 6 0x89c7c183f50eaa142405f8471080a11741d885e70bd6135421684290b36090c2d38843154a2b1c2b089290ac224fc4a789350fc22532563c92d158e250a5b3ce830e8d2b1e4ac8ab59272120c65987030e923e42552c52d0a9a16cc4df81710966342c092834a9507120c6594a4995062a245498aa5154e1f862418cb30b7a2b8a2d3c243016a08a404385450a9e152c28d85dd0952045c03a805300520a9c2da43b188ba101423880bf1086169c3f083b0937f048425947e1848e10fc2ee8307137e16e43f049bf802e0f9c1e143b1848e10fc3aa8229010e00a40b883b90762089c2ca85dd060e2eac2f885ad0b561544685853f059e0d2a2d3c3070eaa08a4043859b0c16169c21f809900520a9c11380fd1a162636093834a8dff041c41345a788563f2412e805103dd14267c187550bba021c689838b070e402c55a8275048e090c5808ff90a5a3f3c2f385eb084a169c37f8ff50452089c1fa8d0f05b618144c68b670a11263611482271a1e23fc4ac8943131a2b1c0ef893909ba380a37fc3f5137e0cf419b86fe937f08a41138d0b1a1e0a543028a488b4f344c1c3838b048614b413a85dd1d76169c7fa8d13070e08a41138d0b1a1e0a542a789bf20222d9e2b0893f158f24d4803894e937f23fc4df8b6b16e22b1c6d18b66937f250c6f18191131a0d5c36286950556077c4a5498d93a226346d189be9bc7243c4448de316fa2e745688da389ba368a6f1c39703be382c6f184ef1c11169e689838b1d760e1c121852d0bba3e7445f8ff50452089c6858d0f052a15142b08985150e2a7c54c8a470906142c2e185710b4d3f3e6898387048e021c1478307044e177421f85990b5a20146854ab59f06344c1c3838b060e177455a85b90a5a092c7c085e7084a400c75dc5dd1d753e0639b843e956b08a47c18d13003607bc55a4ebb8b6a0bd43024e8f867a3faa55acf830eaa344c00d900b0bba0c1c114900d04ba021c11380971f02030a284c509052e158455a4b179cba30b237fc8bf1d1e22dc46088c3115622d42418e5b0dfe32ca284cfcf162e23dc480890311f6120c2de85091d7632ca80bc4dd0cc13e061148227031e342c6878feb052a3e048088561129a253c80788d2a023158447d4f8191fe25644ab900f11ad29265248f810ac22a7c54e900f148d29265308aa514922a9c807c31518b140365d5842d1a420972805cf831a2600940c58170a00f13746d188d296330d5c42685ca962f2c642b08b16a00710fc2f38fa4975716dc5d54ffd803607ba7fcc47715553fce30a85029fd7182c3024e8f8ac22a3a3aac307044e17740438617051a3fa4689802500360e2c1c38feb1fe609743aa85eb084a3a3c7fac2f50b693a3e30b828d045218147d281ee8eab1774747843f0b5a11ec3aa8d0a9fe70a347f485dd010e025c21680c31d1e0c9c2d68d0a9fd70bdc0b8818506e93fa6238845d1e992ece2db8bb29fcb013412e4ead9d5a13d27c1c4d11f06131a7ebcfd71fc13f8e2cd82450be13f8628585710abd3f6e0e2852c8ec31d842fc4afb95f6396a6e7c3b91b9b079c2964dc59b8a373c2fa8dcc9faf1b443934fd5830a030a7e9c28d1e993f462b8854115213f3e2b0893e9063041c4184ae58b7a15c42858ae50abd3f2e2f485951f9314ac12e4fc5917e158445d4fc19b9636cc2778dcc9f7f3d9c12e4fbd832e20827dbc1cb04ce08ca7d8c1f704253eae00c8017046602f40b74fa7816602c4119802302dd3e962cd826b0a8216227c1cf8313e53e7e0c281b29f073e0c26884070812021c183816d04523e2c014847b087e0144147825c9f07102404c8f8313e53e7653f856115053e0e043816d1f053e6607e80289f2f3dd43564f918b9a255a7c7c4890b4a0ab27b7c5db1edd3e2e113816b01853e0e11480289edf021c7b74f8194c2158452e4f7f8b9a396c5254f758e9217327b7cc310051341e0698d06934b01444d2485182fe21427a8c45d18413bfe06a8efe9a3b034c68e4cfd80f233f2607c057181d0036069800c801f034400741b581d206d23f8c0370fe133d60c08cf49e6f16ec2da4c2588a6309239fc0cd0e7d300e1318c028fcf03343f346eb81ae1baa374c44f0dd11aee22586ba8dcf060c37346e3805a1b8a621c0511ea130fe0aa8ff49873185c6214c37831e3cda616c3151d991b7e06386de985701ec03f8c39186e01f46168ff11856412461f85af1ee93cbe3078f6e99bb14ec79747c58ad61f1265cc60b197100fe01f8cdc9efb18247604f77813a012c7bb4f7b870e12527bcc531079d0bb603d807d05d93dde02384949eeb14c429f879e9ee7040c1584f71853e0b427b7c32f1d813db613082069ecf008c00b81ee9ecb070c1024f618d963d7600583cc8c53038405043cf879e18a27adc1c103fd3d5e026811a93430e6c1cb89a09eab051c1f78d0293f3036c4fc4f51848614ac0e281ec9e9f033422487068a3314640144f158b7a3c527a6c6170b353d261a6834b060a3a4a329c1cb0ca53cfe30083489e7b3cf479f888f03be228279fc1d903b622ea79ec873110e078443a4f3b8036044a4dec0f7058626f2798c18f06953cbe2d585af039e09841014f298096026a793c37d088a25c43238f89079939e60228e789e4b06bc65a81ac9e4714c40fd4f1f82f6198278dc483090d3c5677385f689fb) (ReplayFast.packedGroup 6 0x3e841468de31d5a235c0c882970b9a22241ba874503ee0c3434e82b89f4325642de88ff0b961d1c3a88ed30d9e1bdc35e8fa104ea0d4c18683151a1e235a7d0c3f50a9a10827cec175131a3dfc45f85b916e60c1c1fa8959123e16f42e587471da61b3c37b854d0b2a10864a1890f0726119421084870112169412e8f8183ae0aaa756cb6d1f4a118475685cc9eff26340ba856304360fd42a089211717248c572891c96e7185426681d296db116422e859a965f05b42634b2986523faa52bc45908190d7e2b0835e94970ce43024a4994e6158c54d498d82ea2634522c5611487159c48f498d82ea17fe48d856312950d7e2b38a7682eb0c1c0ba901d02ea0c1c7ce82531f420d7c2f38425085a096c0f3901b03ca16e40438f81080a00a429382a7201a26321afc175060e40748118fa10b72074c0ba85dd060e2eac7ce82530bfe0c343058615060e0fd44c6875702e20304143833504e23a4c689825504b20a541c381d70a8215341af803f1c16255c5218b6d16e6295c5944a439486256c5228b9114ae2cba522ca830e06236435085c58b8a0aea521cb8b1706295c59545ff916a408c1868fa10b72074c305861502ea17741838bab1f3a094c04383f520323a4c14a85b3054a0a7c1538dcf0bfe0d2c014828704da0e1c12c853f0a9a0d7c524803f204a290c7bf87470e0231645228a83149540965548aa114ae29aa521ca8b18b2290a4c6c0251a2603044c6502382ea0c1c7ce901b85f60bfc153901d02e13e860ba8f9d04a60c1c043901b0bce10b4212825904b60a1c7b390231f421d5c05f818d1a263a9c7fe475782e21d5a7d0c2fb05fe0a947d081eea0470c1c302833d10863e0280ec18f2039408614f833705f5406e80d8175031e0c1c80ec18b05fd406e18381751f3a094c80c82ff1d2616b4152829f03a6182c1a580c1050e344c7fe8254a0330c1c0ba8f9d04a605c401282a71a260bec06088431319094e18385dd0c2e0a3412a82591fd210b41298d130b5a009418082fb031a05c22ccc3070bba1662805cb011796079412a4599884e166412c4f9d810e05d420384d1060e131c0b5816d0bba10245808bcb04aa09640e3842705f63e042f281c89cdf0a5c7374f8196022bfc138859a97972c04014809904b12bfe5808bcb018509262c6860083a7177457f415182ea135c0b48fe51f323e740e9900b17020ed41258249087e193c24a811309ae16ec0a880a51f01402e0ba900b200d40362ec85b4a017126c0ba4aad9fce0ab414b8aac83a7021c0e9838b0051401e0b48f9909323e745b88fb71fca135c24e8f7b03a614fc2a850038b2a09727facb670b953dee043802902263dea7ccc1691f323f5e26b822704521d542dd85dd060e17c43058fe51f7f12747eb8fbe9fcb135c00d83b701323f8e6898471087d3efe0898fbe9faf009415381271a26342c7e7c0bf06953efe0438495070e00a415381271e62342a7ccc16904523e847df8fa109ae021c24a83871f313f2611483070bba135c2dd8087076a125407c8029071614b41258f809f7f03e47d5c49d02253e8600b801b02e202fc6894bb386122eca7b7c4d7075a12bc07c849482d3135c2638fc9080e3e9c7b7802302d203e41198fa1092a09ac21183b50856166c2f48fbe9edf135c2638fc91f5610242dd8f6e9f9718243024fc9880e10240438f8a9f6b0c5457d44af89ae0eb424a84af02253e2e0b68229060e135c7c58029012e0edc21f849501da3f925f8c0bf02550bd618382270bba210c3028d1305ea0cf41c583870b6a2fc42f5809708f610fa7cec023004a08cc0608d129f07009400d81189eeb041c1564f3f820e2ada764c2e118dd2bd62d282aa8763171418a85f886ef0e2c68941759f060ec40ba83768e33142c2df8e9483533b1c3a0417582ea1c642b0892902ea2bd438c83f50436158449a8483129e23a414c8ec9129215144a685cd198e1d1c65f862f0e021d045418313127e23ec26a847703523fca764c50b0b863f5a38cc92d02ea2bd449c8b7104360fd438c895712b223b47648fd311fe3b5618985cd1d7e1d02764c4770fc2250a38cc4830a8a153c444890f12962564476895103be0e5c14c85070b861c642914cc79fce3b542e64af596e2182c30382690466009c68980bf08e22bd479f4b7188ba09ac5b8437787623e0c7e281758b723edc20a82351d9215347ba80b3017a0304134825f04d605d4689802500360e2c1c3811b00e214b412582492006109439b831d06ee19147c284e706de3ed46638c7b006a1c1a7bac54d1d9216e47db8415046a08cc00c8023004e074c0e2811b1a2614b405a80bf08e21174214842b00e23f2c2cd8245051a17c41a483770c76192c7c282d706de024401a8f4e9d933b24119826904d6181a764c60b0bb216e401381d3038a344c296847108ba10a47f14b718466009c6894ae395c62a0a3b0cf750ebd1cae76485f88da3170c2b88fe10da21aa418687608da3120c28585c31fc21c9c39586d10d660a545b88adc9f23062c07e81709f1f172c3a38ed30dee3e3a71ac957061a0ce446b829718b1382e73785d29bc70c8c6874da38e8e174a657cce91a252dc60ad8d0a96d712a408b4ac789523ea252bc571195d29066578e3514ae0c545204aa583ee0af22d3c1071075142601285b70bba33a414f812a8763)) (q (ReplayFast.packedGroup 6 0x12260838488969b2d346658a0e969b18545418b4d09aa3fcc7c087e0969b18547c08f92968b1acc0ba8a4295c714547ed4ab584821acc1fa8ab50d66256255acab51285298e1cb84868d671acc531854b2055298e35981750a963aea359c2410d6618545318a958b722a2c5d38d1308223e0426a8e84951716e45418615060e074c26a8f930822030405f845d16da00941c583871fa61d5c121852c94c709043598a831efe298a541c4592095298e30a8a0b09aa3fcc3f08b6d169a298c535c5611299298e13a81910b9a1d4435e8357199640423f0cd1320922aaa367c05107851ace12083f50d661b3c5c78a2f0fc2159444f4a2f8aca2272368c565145d1b3e2b288a88d672b8c82686cf0da21acc0ba856316a51ace12083f502ea3e4c208845908ba0e1c2a0854d14c62a0c26e86b30ec617dc2b18b5c8bef15c42e185f694c72e0c5a48b2b0ae20e4c2328e4e8da329ac12083f502ea1504545856309060c1c5a786d10ae2298c38c4a8b8ac62d02535c30704820fd43f0817508220e2c1c385410a5a075c2b185cd0e8e1c945a28e0b0ae23f84531ce61052a2f12367d04d15c609041fa81751f26104422e83870a8215343678a8b152a29e45318a6b09ba0e4c72846cf8d9e1f842b18a6ea09b2b8c4618175209a158c5b2504d82ea09042ee85b908220e2c1c3852d03ae382c810c2950b693a5614b8e9495c72b8c12083f5169a41348288561204141463f085610aca28aa826c5610aca28925a6c561129d2d0e2b08b7e95c70904826817507ea2d5c5a685bd15c615842b18b42a09b05d42b0904ca09f041c2cf504d8ac62d62825c4771f253ae65d38f811a25332e1828617010e135423b8ccb1d0a3fcc06080bf1fd216b41b08eb905f605c4011822ca04315945194ff9853e3a4c8108170985f17a46174ccb9a26006c26a8ff91996026a824c01b19d91d5e0b8875705fd411e0ec89b292ef077c4bb503d80323c0a816c2d505a1403e2b2903c8483090480784d10c16177481685b90be2131c1788604a08b40ac8185043852e171c31250418c161802210c5610aca2772120c241125a108412090229303076c4c0503d8ac22862120c421201e40b426885b91d0a090447f8565112940ee2a088fc848340b42a5903b084240f41208957171f159445342418b7a172c3a886bd0e8e3b4c2cf8107171e159441b812511ae0c547d2824106a52e3e2de85cb0e8a1a742cf8107103e04945c78890a07b22a42b28958a077108481bc88f0aca22fa819c561206540d60748869052540ce2b488a4a05b10848169031914a15a44a54e6f9cde396a816c421205715842b288a09553194c7b84aa1822e303237ec26b1e99196e23b8502826b1bf432d813494c72aa42b88aa094bf297c5314f599eb22792813cba7204d40a65058a0ea04f3e042065025925a408e2b2889aa03b09d4230901b8ade166a807c421201e406648f856b1149403e21085650ac622627d2c29705553e3e2b28a10994302d46504a0b8ac2282a5d3c02700362e9a7c0c0c1016a30ba690c5650ac6275a5aac0ed052528c6182829f06460bf2507ca310ad2159c5074a31946215ac5aa4a0b8aca158c5054ca18c220304617c29316d92e9e1c58387185d2e2e296854d077d2b96024809c88430c1c2ee808702ea2b942108bab09860bfc74982a5053e2e2c5d38843081a006c5808d2104a92e9e8078fa506952e2e05880bf081a006c04e8d2104b52dce14b8f80884310844968175084226362b1891488430c1c57284210c1618145258b29061a263445f895711fe235c72d82970e8e1d4476986bd05560d4c0eb8b3d84ea0952538c56311e52636183817515ca403c210860b0c0a0cf45388b29149632e40438ebb0b72074c10382db09863a4c14a85b3108610341c3854d1602030c296825901c2075c59e8e0b1242254c46c888b131a244259ec8b9116632844584a71810e133442180c3160211fc12c8abd1fe526360fb83931c2910860ba8421131a247c4a18b730b72159c4a5498d884205d44c68b730b723aea4c6c5631231167e2cf8f8e8d9f158c5384421860e05d45728fa507ea263445f895712b2247c47f88890b7a172c3a387450ea23b4c34e86bd08422e9c46b442192ae16f42e587510d7a1d1c37b86cf1da613b4183829f05f60c341aa8353032e09d441b84a7084126361838ae502ea3e94276898d1716240c48088af10f616f42e587451cba1a7459e88c7052e150455288fca01f02cc0608287081a096400d809c9f4b185c1468b6d04aa09642068049004e027405980e11fa640e42c44b3d920216f4183829f05f60c342fc8571167a23f25c5cb8b1f3b158c4904b8b9f3a158c4918b8b11960a5c8074b8b8ac6248c2de85cb0e8a397418383f5053e0bec18685f90aaa2cf45c54f9d918616f42e587451cba3e7445583b10ae23e862a088bc9f3b0c1c14f82fb061a17e42b88b3d1179297e2b88a5e969b158c2b08b4c9487290c4a54b578ac615845ab4f7f82ea3aee2b1856112352cf6092854709652b960ba898d15ca2cf4756c60b1bc7163c3004b3d8c1616e45b6840d07163aea572c175131a152c6f1821b0a8224b45728b398ac62cf2572c56307ea2cfc5728b389bc73dfc4ab8175131a3dfc45f85b916e608a411383071f3a074c2a084c312b2247c4a189510b7a) (q (ReplayFast.packedGroup 6 0x21c1398213085640c40b5830716023e2c12c421382ea133c5978169042509ce26783b504272cfc24a416982ea133c263840702d6021c23d80c302d2160c820416982ea133c26381310426108c24a810302d215044ac88bf1296229459a89568427101c20484cf0b76021c7c5859882d305d426784230262131c0438407081205a426783ad0aa107ce2ee8a8a82d3133c24a84c702d611ec0618b2f02d212743f084cf098e11ec7cf8b2f0b761774089875f0b1a1cdc2cb82f105e609cc0f98871117e22944ab88ff1112076413b821290e30b845908a3d154e2e5c43889d1032e30ea3b0c49b02e912b62dd84d7095a344c0138025003612c47bd44ad8c223a140e98ca0826305d424d8130884307840ef896c82a3134c25681510822009c012801b1ef505463f08760826304c42108f93108610840a88b57026210847c9845d08b22d3c7e980bf0822009406083070eae05c41c3838b0036009c0ba852d0486166c2f38fbe969f04c4210815108222e9c5ab45f789ba17da210c13102a205d43f084210b76182c26b81d31d7229aa210c561084129060f081df12e91086098815102ea10847cc894d060e135c505849501f216ec0e98fe50fc2165412a840583ca101468980251f55282e3f083b5169d12be0ba8fe51f923f5a210c1750fc205440988593129905460a884210ac622ca210c151026205d42dd84d70fc212bc30581d31d721082257c1750fc204c42578023004e344c06080bf14160c1c1148756895f05d40988a0b1fca135c18387e102a23e64257851d169e125407c84051a26009424e8f7a895f230c45d84d70b763f940e983070fc20ed42a0849501f2101416d8d13004a3dec257814f0b1617343a288bd1cba15c4603830d148103e614f8ff901f23a4a5aece9305fa09a41164a0b82ea1f840a881310b2610820a8c13102ea05443f08a151f26282c3f0c5bb09ae3a120a8c13102a23e4c42187e0966b16f40f08ff48fc304c40a887e091f3119427847e194e22d7418383f50ac63aec4918541123a2cd476c41518ac205d4098876109ae16ec0a8860b03a63ae4815476189ae16ec3f041518262054447b88fb120623e426e854111fa1d842fb4151826205d426b85bb07ea05445c783071f32074c5dc85bd16be24d426e85cd0e8a1d2472e8509185a0a7c4694b5f89ae0ed42ca8b5e9773135c4a783b50a8225542ca85bf16bf09542e581d716bd2e3e0ba8593205505460ba84d70b7624fc4a383b50b26054418381d30b2a09540eb85cd16bf1d1c24a8ed31ee51f8630a81d30fc12d7620880271f2603041168025017e02d46178756969f0c1c1c3842b1a26096c06080bf1ece1d5a5a5c5bd1fe90bbe689860505de33a2545c29f1e6d1f8626b8a831fe61f8405f8a8a8b27135c75c83b50b262e9c2f4843f1a26030405a80bf143e026c00b8756826305d42678131142f16ec74241318262285c7ce4b458ac63e3a50bc175099e131c20384090262285c597808702d22e3a59fc43f008e3eaa59cc5cb0b7a2ce259bc56f208105a60b583071f16402a098ca17166e15940988169112904c62b28175099e2cdc50b83b50a8212540818169167e228c44f8ed90e9e196424e881f032e04c259fc4771fe63a5c0db416982ea133c2638407081205ac5978087060e05a48054b37942e05d42678b36967316fc4aa4b378b760fd42b1856511e6226418381d30a82182c48e8ae31246172c59ac5710e8e1d143928e5d1fc2301c1d8821b061a2ee44654ae38b7a16fc5af49c583b2271250bca1720552ad63058a4a875b0eb47b78475092a011c21f4a8b816a11647868ff2942f3aec0ba84cf098e2cbc20384090b760c1c0b585dd010e3e2c5808bcb039209524dfce6f11a5171614b83150b891d7e267875580a2013424a450989ba1c0c3af8b1d1dae056c5a541758a1224b40ba854b169d094e2ee8241853e16d20bac509048205d41828b290eaa16e47428a1504a610a426a8541174e344c06080bf1fd209d42a68a1f177a26fc5458a16937f075c29685b31d2626fc0b84a8b8aca28844b489e91f62286a50fcae3045928567c9841108b211747e98ba68eab05d450a824104a6142480742538eaa094a50ac17504823e4c505c45908ba3f4c50542f583c2411a0bac1750c1609045a281750a12090454a82f5201d1ace76885ca82eb09045a781750c2a2ad22c9c5b908b210946898ba70b26074a0bac2410a121acc5a78a8b0a8228540ba8a178aca287a50acb350a1209040ba85650b7a285c50d8a1509ba3b9c2fb4b358a1205d42b28a2095170fd4208838b070e2e9c2968a8b03ae2ce459f85cd0e8e3b4c38082ab0b4a158c59a8cb3166d2cfe2b18b3e969f15845a74b538ade09d42cd4b4f8a1224a25a6ceaf0b992bfe14f8302880b021c06080bf080a00a41a582a705f52ad65458eb88d6722d4284c2410d66182c5948b450d66182c12085090d662bfc55a860b05ea2d3471a8604969b2a6c2b489e0968b3ae417a8a9495ff1acc5948aff0d66182c1208ab505ea3ae2284c60510860cf42848d1292c707840ef896295ff1acc55a902b05eb182c1208087060e210c7f58e8f06760bd457f4ab58d66090454ac8431f251ace54a854b0d6640c41208a9502ea3e4c20880bf0a1312a42844a9584822ad430a8a950d662ad41208b451699) (ReplayFast.packedGroup 6 0x8127d8c44b07020f32738c0f302f2058a1b1c1871ce10d661b183590be13e7e26784c69f3b0c343024f9981a201a27c9c0d906ad3e3e14c82e893db27b476c4f8b853218927c3cd5f0a6235aa15cc29d061e0ae277fc0351dfd34762228d1c8677182c19d47618bb21d823f8c0cb0fe11c8e06487229ee718247b94f81899a131a7bfc531184e3e1c0fe4f7b87be00cc0334f77827a34825dac4f1176a17ea7bac4cd0a053aa602781159d5204527b9c60104e218127b7c04100dd161e2c38ec095fb160457e4f2186660cc40614ad195a22fc2142c25d04b60a141194f0d89ba3b32784cbbd0646090c1ba4ee7808a01ca770c081010e10f276bc0b900513abe03980a4964716e4757859503a52c3e5878b229da3384c1068d669d733e4c02f4b8b8a2a2e2a757c25b04ba14b4143851504653a565c7859a9d17096c12e828704651cae189872b1fb9066e273819b06dd393e14c8e4e9cab0ed421f41dd83ba3f72728c3ab0929388e2b5856515e12c4e2b58565162537d604180851d2532a67118ca91be9332e0438cca9c9f0c4c17441f189ce017c0f883a49c9b0b4409282e0974f2e9c2064d79818235e2549c0b1152538d605e8f209af302d41494d31974e344a0cdcf09033608e4272473f80721cfa690c18b01fa04aa66ac0b3018212042cd4ab380462aca665c387005132862088513070e14b25c5c019004e2e2a634c28d04b9318e5c78f4c9877185c146825506ea18d6134823283e307c431a4c2f8aba0882616cd1700bd12de317873d096e0ba2603c26d0405198e1728662978309c42c44a3f978228fa587cb0f061e2b625f8c31306a92ae65b68f9295632ac455c4b5196a2355c6988df2979707647ee4bc5816602c41a44bc1974208745874b9b85422e6a5dcc2c30b692e3e05980b50b112d465c78b5097370a8c0144b9784de080a353c6a700bd2e4617080a495c3065c5304ab995c20c6455c4a6188ca13d252fca5f14c12e3e108820b1abd2e3615185b4970717f46038b8309ba2e425b3c2991c152d8609284b296bf0c4c1734b519c2234c46b2438985520e2208cc04f02312ac618a8313156103ee07d85b483533f7418981a8938f271c0fb8b90963f117458f434b84c60d2a5a7c3390c052d2e19c87ec93b30c541a9498186521fb223cc98113b10cee19d85831d8111be23c846f01852d1630b83748cc703cc33145198b6a145e28b8518967f0e9c24a4b3b8d7e190a59ac1c118112cbe2e08e949643289c2454b1f810e030a58bc2971ee925de0f0897713c92b7e0ed883e95a70e5c78d4ad197820ab2554c1f70a692a9e07180749537011c08c4a93817e1202545c26b0f612a262b7830d1ef929de1fa8ee094d311647c94a3d820e31a463f4a3b820e31fa50ec1c50fc128162e085cf1e3527864f0856b0ac628724f0cb3b0aca28124e8cd2113a22782516c3231ee1285e00c8027077d284e2dc8c62897b120c25e4a099426158c2b28a0894272d442b58a2c941f0a5c2e082b8941709dc1a949fd8b7a17042df8ad282a311740a849d18ad629da4cfc2fd05fe0214152c2a5054e00a24b6cbf11f2521c67f1843c8fc3097c11647618b723c4a3abc387081916662cc85630aca284a2ccca3d0ad62d8a2c9cb45147615ac5b044af83b20aaa256c1d71f59101e0e481e8880b0a7c19c82fc85e30a7c19c82fa842707647d2416b977a0c8c5544169870e10420a8c6090c0103e60ba816902a204c407c816b14ee084c2b38a9a842704c407c816b14ee2a4c0b48a8908220e1c1c58f9308b202d42a6852d108629a413e82f1154d05ae07c813102ea084c0b5849b075b2e6c2b38b6082d7084c0b480f91f2605ac09883ad108604c40b4840516fa159c5a34405826210145b18567173910160b48f9308ba116409883f51fa60c1c2028b130ace2c7a202c4dd0b9a19843a483150a120a7c568856715810eb65c6856716a1084e0b5816901f210441c3838b1f26116405a813102ea152c2a6852d04fa210c1098b87172a2d845998ba105e3119426e8e4d1caa0f6c6bc42139f26117422c8fd308220e1c1c5852d03ae0094109824316da179c24a810305df2d9c2e94213860e02fc060875682d703e4098816908222e9c50740f9826222fc0ba816909ae16ec2ee80f90c1617c430585dd10860bba07cc13102ea05a4256895702ea05a4109813101f212b41fa82f1200e282c4ac87e1060e135c24a81030b7a05ac7fa82f383be2222178c1311285084e07c8131206105ae2de8b7d163e05ac26e829f0b962b4458b874482d716f45be8adf0a1103e60ba81690fc2135c2dd816b0c1603e20b5c1d31d7103e60b4817509ae0ed43f085bb02d60c1c7f281d30b2a12bc24a825501f210120b5c7e10b2505a60ba84970ec205d40b484cf142d05a609888bf02ea04c40b484cf0b7605ac3058a4303a6409a0b5c13102ea05a42678b2f148605ac1c38087077600a428a85dd0b760a942da416b899e16ec24a810302d60c1c0e982f10426255a178c087081a02d47bb900304e7079c0f2802884270e2c296895903ae2d2a0b5c4cf092a2e9c813840d0bd2030450f894304260bec186895702d62562109c5b3054a3364745416b899e12547d585bd099e125408181111fea05ac4fe81d9133d05ae66a883682d305a40988175099e131c2038409165e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b24096817503422fcc7bd86410ce211a42238c008343100422f82430f5e029c08d828d0d9205d409680d30b7201440f781c317ce163c602844908d22fdc37885311f1215dc68d86e082eb16e42dd841502ea01441e24175825a034c5f98f7b0c6e163c79c8c0508921d4c5fb411b814e100422f82430f5e16e4630811b051e0a1c1468235034205d420f84e3025a1b8a271c5b70d7d05d606981748343034c2dc85bb00a20f1420a81758dbe1924338846908820682053c40108be090c3d7811b0b7216ec146823517be029c84a805107ae0f1420a847517fa031c62340a788021ba427180a717fa164460284551801029e37484e3014e0a3408f811b08be2f7c20082430f5e08d4623841502ea2f8c2c88c771a6611546974c77889e106c68c4be39a22106c69546e988be10042cb90af18b9138e20086e9051a046c5ef8235018e138c6234bdf8b6e04b4170909919dd138e20084e30dd3165c5fe46c98b6e0b845f744e3882a100422f82430f5e047c2db828d046a05d45ef841b1a2232dc2c88d1909c604b435fc2e119c9138e2ae802d00f2015403386370cf61afc36486cb04422f8468a801109c61ba25efc5971a5505d62f585bb081a104405f817502de131a22fc40117c6117c14686c1025a25c611a86e28d8316dc764445f84ea41d451544018b1e25c41278c7907ba1114360824718ce0a3c644845f17be31f42ae8381155e1054200846897bf012c2dc85bb20e1117e127824718ce25c463c83dd088a1184360807d0102046c143828d18ee00cc22f44018dde3f0c200445f8bca18046428bdf18e6300c79580f908bd2f7e02a85b703061b2c31b90ac92e3093c13a8a2a8d83093c13a80d31455046e143828d0236033c0638c410d822f7a08dc59712e2046c732824f1901399662e8c81a0ea320262ec3d7211e34441ee8d0c823725c42cb811f0b7216ec143828d046a046c6408d1118ba1b041218051214e2ff43d78e65188d046e4b8811f051a08d408d90a51eae314c8548bf29eaf090c3d785b90b6e16ec146823500a20f1420a8f5717be428c6234f578b7201442dd82430f5e0f1420a811f051a08d48538f57188e2f6401790b0a14b2f8c85586e2823725c42dc85bb049e31dc025811b20e30e1c838411b92e2093c63b804b051a42ac08f85bb18fa4294033802f02363032852c4430b7216ec320867108d210541f383bc92e3165c143828d046a00cc8528971049e32041ef90ab00ce19041278c810ce21bac64250ab8b6e42aa4b8c235051a0a1c2cb90a50066047c4b88bfd17c60f7c85390b180ce190433886eb18013f6e20b8fda92e3047c146823512e20f7c857c3db1a3d25c601985b7215232044b886470aee42b603390ab825a3b22854c6e3214f16ec096812f17d23c2a852c0330b6e310462e86c107be2f7c4b886470aee019c851c12d05c2313208fc0f7023d42862cb8cee823f047c2db828d02420b842dc8f6718de3c2c2dc85bb213f32fc410909d83be207208fc11f051a16dc09082e11e160a3c097880b189942660c38fb89e1716dc1708c16823f005c1478f0b051a0a3c00b9099023e426e2db82db17753c063348f00a13301b484850979e8a11a284ac5b90bda16ec12d87af0d9d424e61a8c3304b542462db82e117751ebe013801b0f5d423e2f585b90b760ef4028843b070e0f0a846c301031a0bea41ac8351256041c45e508b8b4e230a442c81d110a065c43d508982b2188a843c10102dd26760738f6e92f725ec4b1899ca10b039403a50838032009c1e141b3816e02bc62f81b29d7f396c75f8e58a103135c1da8ee0a0ff0a6451e507d847a08e46dc4df5860a37d23f6c32f0fd92b4614c8ad0a0f7191c6aacf891f61351614f8df49a870214041829f060135066a18d551a8208dc6a24d55847208f46aa4d61843a32a26a9c08501060ce457f42ff860a0bfa6a1cd431aa608fc6b05079804e009415442838bb20a0a6e6c3bb1b9941de12d80df013941d61ee8c7898d716b42f68df504752a3e06980d119ad28ae640859718d5276e2158aae938b260c54781db13b51cee028873b0785108621089c5145525a60ef888485eb0bd42dc85bb20ea25a217ac5b90b760bd283ac1df14310e8e1d18fb0a0e7025c12e507188560f12837c431155d29360668fb108322932836c0d31ef541ae4978107118141a60ef90089553171c5544b3d861e39641a9821b1679419e02380a2a0cb13442625063838629527ebcfd7065e3b0405681a715f941862dd85db099e17c2739c4dd1ce5417e2f78258a0bb30b41c3805ea0b70c6414e82e69ef3114c7bc505984d608ca15cc5c703ee0ae282bc60f1e42181282ac9cb130e07844ba4a9d83b2076c54e4a47a0aa291c0ec89eaa0ab077c0ed89d28feb15743fa4ca5994a030a818c031206141460188066a09b2acc08941cf839e080a825c023022503ee07d8112a09314ec2da503184220192813cfd90639403e0168066a01711643ab4389804e00941c45007928220d40cb88fca007234444281f71281072e0e5826704012b5e07b8ad702553fe600580110e09251e4818947032e20ea7f2ccdd186614b215ec05705793f8e13782068d17034434580689fb7110c2344fd783460cb40564fc98ade3f4a5a2c309051a2d12665c05119953cae0c48f2a8c5701543154fbf839e) (ReplayFast.packedGroup 6 0x18966c786871b2608046c182b7056a3614220805701fa35f403d86251b2e1174207cd951b220604600840e8c4b110407e86251af91a1e15b82b51b0a110405a81ff1b1608046c180fd1afa00740b28d8f1b2e18966ca853103021d6215bc1d51b260adc7648d3e856f07546c98c3f1a6635fa15ac1ff1b160ad46c482c70f790ad615a802301f208ca15ac0fd1afa01ec22082011b06015c7fd8f4301e2008c6c8823305c633d46ca41ff81fa35f407f80f100460c340ff82b51e86189422e82b71b29189607e8d7d004a03fc15a8f43061a03c40118d9518420ade6c88cf505ca0ada1c2cd95089a3d446c842b583fe0ad407e8d7d02fe08046c1805700f63fec1c1c6871b290ad600e8177018a0754061845b1b2507fe07e8d7d0402360c00e81771b2e07fc06281d50186364c22c8d8f1b2a364425c82b4856f34ac6c242b5984e34bc37341ff9b2e03f46be817f0402360c02b807b160a32c47f68f8d1e0a3e240908d8f0a621b8c61283d51b1a0f5c008838507061c140ff82b7056a3b9c6c486251a7e1d1403185cb0bae21b2582c52f1b2e03f46be817f061a08046c1805701fe005c0118bdb17b216d42888d2b1b0a0c0c0e082e51ba61bec11a8cb10eb207b46c081db1b2a181c2fa8b049ba701ec7cd8cb1200134ae1198d0b045908065f082009a132f645ed90488403008c1004c0187ba300469f4c5582fa3152640c4491f191ebe6c5817b0f5d31761078f9897cf360c0dd8d8f1e4619dc60f86dd08a614c402b86e307aa363400580451b2a30fc6bf817d1f1a0314038496b8dba1b8a397c1431f7119e633c818302fa362c6bf8be702ee050c4b5467987ba0754229805900fa1b2c31b872f0cf214c46c18c331b0200c462e80688cf301f4229805903aa19e2397c05903aa39ac36e8d0883ab034c06b8dd282ef05dc6c7418b806636320bbcd2b1b0605dc0c58d7d00f607546c981871afe035c6ca80570e5e34fc1ee8c548e5f32040a3872e9e570f643a94c8183aa364c0c58d7d00f605dc6958d8300ae061c6bf80d71b2a0f5c62a472f816201d2343c4511b1d07560ea8d3f07e202c439743c5a11236220eac1d5031e362a0eacc81030e35fc067818b1afa01ec6ca8d2b1b06083c6958d8300ae05dc2c681d51b2e0f143434f0b8b1a365a764c0d11901399661882329bab03540688dd39afe30fc69f4d2b817a2f6c5ec8d2b1b1125866c28d811b0e095c11b89608dd31ba4036472185921c82699c0d5190134be33586d89a570b2467c4d1b8a62363a684c52f20a531761308c33040e31746c04cb78b1a364a658c4531b1d259612b823704222592642c2cf1b1509fe11b827e98ab111c62a4c818b2e361a63ec5971b2531e607280c298ef35f4171816e98bb08346c482c91b05311e0be8d94980b163c6cb4c0187b2363402283d717fb1ba4039421f841606ec222805901b202d422e8d951b2201fc10f8d7f02fa3e347c48fb107b236343748e78843f01fc22280590c9a3ec436d8f891e0a3e340fc81810566087c6be4bf38c9a361c06c8211006201a431b8f3917e6360c5878bfc97e719346c380d9042200c4034863f0d1e18dc79c8bf30a5e2fda5fecd9708ba3ec46c84bf79b0e084406c8c3504fe08dc6c24bf39e32364422e86891b2d2f9e1ad8d8897c7034c034464d87ba0f6469f864d1b191cc65c18d8303861cc47c486890a5e08145f0c2c91b111a261ee845307a50a062ae807d179208dc3428f9b0cfa1a248008be1062e0a025efd03d00e11d6603e875897af082c1078d811a7e2e0c3278d9297072c3c69f86c91b112c3e06c820f15630f747bc4a9b8846402a4b8c7bd1b1121960a48d888f7b1ef46bf827b101703f46be81811b291ef60bc8d7d029234823d7c7bd1afd1cbe03a86e9828a3622371c53106fa114c1ea46c982b23a8235fc843018517e62fc85bd170519265588b0e8b230c1c84644e3a116219222fc81f1136041c447417597da374a08fc11f1baa106c6c9411f883e105c6c8411b81a61cbc7ed40a7851a029c08f811b21222ea40ab80a71776046e146811b023e30fc626411f823e05d2200c149177505d614680a72122049484d411f851a06442f585e5028e046c311822307d2138c679850317de33bc21f841f09de246208dc5b702b20b82053c0a70b6e0a340ba40a7851e0a34053880b0286029e05385eb0bca165c28140a78236029c08f85b70b760a3462680cf08022a6c785812f0966165c1eb8cef20a2190433886eb19e5100662680cf014e046c1238cb100aa04b42cb858f19de33dc22484010c6e0684828440180fa1b2c0be8cf283430f74673411b851a046c5f781490d91046e08d89710342034c08d85ed014e00c42db828d046a04b417086c90116191c7c4857700d20834648858f212633dc2978ce708920f4a0d0c5b7051a068409682e121410f1622a86ca8343046c11a85970dc62ff208dc5ed014e075c12d85b90b6e08d41eb85970aa214bc08d8bfd0342328c0e582c919dd06860638031041a34245eb866e823716dc2f680a703ae096c14680d307ba2fdc08d81a1025a0b8467341a1a02606840e582c919cd06862db8c9102eb0524170411b87ba0f7c1eb85b90b7608d431c8fa30dbe10541de8d0c814f100422f80a708c2046c1ef8c5c8237029c069840108be090c3d7828d0236)) (q (ReplayFast.packedGroup 6 0x4ac0a182c11b2900160028d9300d634fc0068dd500d2360c107818b0b1a365c1e783db1b1a3dfc10f418b8a623c2a0a2c00d00d2360c6ea81451b2e114c0c54145996e001600680691b0601ac69f820f02ee2c3c0028d97028a3614042826b0185075602a8734828b01a46c181c100fa11140358d3f07ba00341078dd500aa1cd4222806b1a7e0f7400680691b06083c12281f90cee3d2c31b8c5d000e214a034c00d1baa01ac69f814504de099c1368d971b0a362c0ea8d930892363c1ee80691b021cc40ff852f0af617d46ca41ff80d634fc0068dd5028a099c6c281d51b26363c1ee80691b022f847b241d587da0752034c031042201a431f868f04fd07566c781d503fe087e54d8d9083ff05141338d8504de365c0ea845304da362c0068dd500d634fc02a81ff050236020ffc1c317a507560358d3f1b1a0f6c0ea814504ce3614006827517c23d944b28d8083ab14ec0b2817717b62f641328d88828b05dc0a28d931ed636446c78d95028a364c006816502ee16346cb81d5052605f46bf8143025507561c0844b00fe37540358d3f00aa3e347c483d51baa01ac69f805515b618dc0b281770a5e14cc6c0903117c2201a0a2c00d00d634fc6c781450a5e14f46cb81d503fe08446c087211b1107fe6ea806b1a7e0d0c0158007006600c43708d8d1b021b6c29581c30d1e40bc0f641d580d634fc31b8f390d1105166c7800d04ea01ac69f85331b0200c410883430c7e1a3c5fb400d801a361a08dc03307be046a006c59703fe363c10f806b1a7e05dc6c981d507ba11140a28d911e323e24378800d1b0a02145848d830b1e11a46cb8bed073e310c1068d80801b363c10f806b1a7e364c0a28d911e321b6c78282251b063d6c0068245856625c2112c2450436363c10f806b1a7e364c0a28d911e321b547e181ff02ee0984652822516122ef46cb80830aba1aec6be800d02ba1fa2122c1451b22363c0358d3f1b260f740ff8177048a360c1308cbd044a2c242a387f51b2d091610f806b1a7e3c6436a8f9b038200342c78d891b2e1ebc61782630d7105160ff8177010e2c246c18d8f1d6e01ac69f858f1b2e364c1cf820d1b02051412f8d3c83ff363c5ed8bd9048a17bc1b6858f0b2e365c6c983c51b0633741c281ff0b690fae24783bc878b01ac69f839f041a36041218144873f01ac69f81d515610e160e58a0304b50db610f858f1b2e165c6c98d7900d634fc1ee84411b120dac1ad8d7f1b16365437585f515ce1bca122cd8f17b62f64122836d1af109160358d3f17b62f642c785971b2e364c2ca85f1048a05160a28d8486db0db46c4434387ba2f8a10fc21f1b06163c68d8d96843f31f42978c351b0a163c6cb8d8f00d634fc0a2c6791b2901ae03583c51b2501ae61f8d7f188e3654223806b1b0e27bc6c6814503aa363c1ec837d199e0f32035cd8f00d6363402283eb17f9051661f8d7f09de3652035c37d07b211140ea8d8900b230fc6bf816502ee051409589730566362c1e686d91f1231947c68a3700f631da002cd8f1b0600146c0821f1b2e2c3c69f83f317cd001602c81d508822e0c6cb845d1b22365403f838118023cd40b2817702fa35fc61f8d3f1f621b6c36e8f050c8201ac30f8004843f09d422e8d911b2a300403f81d50882087c69f803117e618ac160c17d1afd0a4e0c18c8484cb05245dc812a844b09bc29e8cbc83ff0b046c4418b8a622f5c004c0091ff20f52002c00500d1059e1078c5d000b00140fc41659b1e05940ff8d9704de360c1358d8504ca361c02b80fd1afa09c46c582e51baa202c03d80f10316059c7a18ffb040311446ca418b802e059405981ff1b2e09bc6c182651b0e0a4c1358d85040236240e081fb0ae634fc02b8dd5101603f46be807b096a089431c9001089611141e58d911b263174733818a844b12d40b281ff1b2e099413880ff01fa09ac1818d7d1b16361417280170166361c1378d83052625846c481c10ae634fc060802500463e6c33286fb044a08d40f68d130a3a14ac6c88d8d07020fdc1ed8033073d0a4e10786e91a7d08060b281ff1b2e09bc6c1805701fa35f41388d8b04d6361417282651b0e375440580c100f603c4012866f183e3d1c7c68167089608020ffc80b02ca03f46be807b03fe361c13082931b1e360c02b84532002075463e429381fa35f40b281ff1b0e098c6c5825f1b0a0b941308d830382202c06080f1004a3e6c7a3822502ce1574100c4b51a2636420ffc1ff1b06362407f80230592342410241ff83fe2f5c6c741ff9baa365422a880b00ae03f46be807b1f1a3e247f68f051b1e14c46948f2282cb363c1498d9703fe00740bb8165018603141008d8301fa35f403d853108a60d0c6bf8179001234b21a1c0c5187e2fac3268f791a7d07fe6c7801d02ee059406180c503fe362c1008d8300ae03f46be807b01e200941498d970a622f5c2298d8718f2300c0768d3f1afe364c0bc8d891ff600341a18f431b220b8c0b382b7896a344a149c02501fa03fc0b2801d02ee030c5ed8bd90402360c29c8385018a07fc6c580571afa01ec6ca81811ff619ac1498c211b210ad61638d888527060425c8bc10be613aa0b2c1ff1b1608046c1805701fa35f403d80ff003a02d422082b7056a18946c782931b2e059422e840f1b250a4e5eb8d871b120d0c1ad83010525) (q (ReplayFast.packedGroup 6 0x238a0bbc5bd0b961d1c3178ed305320c4c7f3899f0daa214c173810702ee05740ca84e1037a1e3425b85570ca90ba645b88c1116a22b445885bd0daa172c0c887470dee3c6c1c9865b116507ee1aa86c30d8a3b4c3a48b0682cf209c24b849f094221a418385ef0bd2059c45b88c3118222d445688b10c02181413881fb156e16fc65c88bc83f722d4533830d0ef21d1c3a886f70d7a3c6c1aa8393032222cc281846f0682316c45541678942127c413849710d20c1c2f785e902ce24c4471892f0f221804302829904e20c340fd82e90b961d1c3a88ed30c5e1af415582e706aa0d4c0eb821b032209d42818c5904ae116c46680e10682030a174c5bf14c907ee75985bf197224aa0b3c4ed05d224ec41788e503f6059c75942e985d2258447742e98b4e0ba451145a79a7231fa174c29909da167c2d38109020e041430287690ece20a41868a670e8e1d4476986f70d7a0aac78d835506a60e4406a862f00270ba4173815d037a004a533ced914cb32e441a4827892e128418488f5120222bc8278826946f20ec410899f1049289e4f98f80944741ac41c4a038aaa0882383c54d1385032e0658706938729ac4ab49a79a063b9c4d1c623087d26862e48550933f3e5c727499d861e40524b8c5d71b6525960cb88e692c3167c436c8e3020e209236cc6d9128521a618385ef102921962b18956855f289c157485386261982426c4c70c0a40340c69086902b27cc263480b93e63e7a264c5ad0b6239921e7c3cf0991202618c8ecc8a6b170c29a438b87163d42204c40909890b0630b82c0900f1114795480181ca2f7a397c1870e5d1fd626b8b3e83373d040cd47e9818e403a13cc28d04f11ef609c8ad68f5f133c262427f87de09fa3b6c0e120dd1d661ec8f26850b0c24142473586123c22398c331151507c62ee81f08e5b176c2da4721861231a237dc305133d1bce0f581ef038a417a375c0dd155d1ba606e809c8347068c05646e780960e1c21583c08dc709ac57446e19cd238fa36dc26d040d1b6641b819711fd1b565f886bb909a173235cc57d1e5d1ad626e8bb4842f07dc10b469789aa0a0a202cf9108091a3e22e87128d13175c61c4687809633b2122c5bb0489196e30a84d50cb50596184861702c91a06168812a8a6b142c2b885348cf305f478f466f81fe0aa2335c25d04ae0c1c82c440f8926103a32ac07d1f8d193627f870c8c7f013c40a4115809e124c08a46278926045a312c29d0e79187e02a81328b3b07ac2e881ee8b0b041c47a457b9fba0ac408388e28ae7158441b453b88c6137c5a645398a7a3f8a291c5850c0111062df8fac879f13140b943c5878a0f3c4d6440f809e3e0c1e143ff811208e465443d1816621a21cdca650736299a1e7c9a3078a0e4c4d343c59342268a1dbc0dd01410e7e21f84d11a2610e21c2c72d0c090e0e22683fe86db0d0c2228e4086430fec5e082fa85c7159c2b18b9c85830c2483042b581ba0a4e023809c8503256426b8563124508960ef8225056109fe0a7899c84f7010c039426f87161042133c2991f59099630a8e62848b18545d7421f81fa28c2100c3b71de107ee10f82010b7e2ddc301821f0b7e2ddc12285c1043e2b241008341067e20040fd85690ace288c5a0860b10862c0476186be848b15045ba421f840207ec38942018b7e16f42d0859d16f62e1410f8b7f151a270c0ef82ab0d2e1a0429182010a8e2cb2112cc8d0a45087e2de85bf0a822e120fdc1fb0b7a16fc5c28b890a8216f45a14201872e125c5b441ff84ae09742f7830716e210ea0fec43f08760e1c68941fb8b7e15f449b41f9804a3cea0c5c107117105de4928167820e22da0b2c28d06e105162db8613205a0dc466e85b480d7035477a40698b660b42008c44703061b2a006c27117fd002e2158168800f03547c6400581ae2022000c005018a01ac69f805502ca05dc00380ed01d2364c6bf80111e720e0c00088071b120b1c6c58d8f02f60f747b0400180d20e0c0088005000e03a46bf80c500d634fc02a8d89058e362c0bd86cb00fa36140068d8300d634fc000820d1b02001400380ed1b2603146218d8d1ef61904338800a800300346c18069024a0acc0088f4b0d6a001400380e91afe03b46c980c500d634fc02a80010eda15dc0a282e3056a362c0bd81fd19020c842978d970be62e3a0a2c00d1b0600447a58069056619546c28005000e03140358d3f17f6189c6c04069828a01a46c141459b1e004479c8005000e03b46c9806b1a7e0f746128c0480d300140598bdb17b233e2008c6ed0017001400380e91afe03b46c9806b1a7e363c6ca83dd0dd50006002800701d235fc0768d931b1e3654222817d0001001e6c78d87001a360c0358d3f041e001c31b8f391e96002c034818b03f600441e84069800e18dc79c800b1b0e00346c1806b1a7e00141078f4b02ca364c0778445079a00440fc82b304f63622005c0070c6e00346c1806b1a7e0f746c9818b00163652003c16502ee001c432812a800f361c0068d83056636540358d3f041e0014228800102fa35fc5f5864d0686059c00388530ced000600280c500d634fc02a80090316364c1ee8000801b05940bb886517c204aa000c73500020d0a005c4511e720014062806b1a7e01541e983d507ba002c5f582c10d9500166c7820102ca05dc0a280050566) (ReplayFast.packedGroup 6 0x222c15c82ab11b2075c17383f990ca2482173c13501e61eac43485ef07f204d40798013128a06f41e388691276120c3d5830711de17a41c784870dee1c3c173895b10861814186833f06821d040618b010436025c12b4463826a03cc18388ef037a118c34c8fe688c703cc434813512761aac63f41dd826a03cc38341958b8613742fd40a9861e120c14b85c7057207dc34f86a30c661a84769862f0e7a1a4c3b286c51f4a0ab40ee82ed1cb2143c286850b1e1a0d4c0828bc90cfe1a14310867d015201642bc8536826b12a425d84630bd20c1c24d83c7037a136c09a88e3105a06547698fe70af6077c0dfc54b197d06560cb86c302c606fa09ac307037a0f1c24d84630976136c0ca846f032e018c51d81070269136e43c881d20fe22020cac4db09be28f414c819489bf153c48344db8a9e20a225dc3c708c621a4009849b037a0c2425489250362045c4178197020e25c2231c86900260c1c0de89330936239c49385a7095220c21e3c869061223dc18480f3078e240424d88f4878f03cc184890106120c1c0de88dd09521bfc2d341bd837a152c7e241fd8ac222fa0fdc54b117506f607988c0832717bc0fe415d90d2057407985451275057607980130326151c2a2830701e60c240ae81bd11de20e4488849d125e120c0fd86c30e1e1d741738cb912b50b9e2f484dd062621ac2fe901d09e107ee37b8a630a8225320dec197037a0d5418686030a8a23bc5f8895a837f238c5f88930837b1b1c35b8ba5197215144ad41938a8a25120aec545120103ce0ae80f31936004c18388e702ba03cc0c983070b3e238a0c9c3070612237443483070026057407985e911ca064c4b2849d1049064e0fd830d032631242de8572832716842e5874f0d6e2e942b9415d90d222dc00988b9060e22b418488af037a230c0ae8193104105766d180f310d222dc37b8c7f093a22d2086c1890c09042e071827c81e706fc00985c905ce12cc08681bf10d222dc45a812d0026043417383090d7617bc24188af0eee22c445c8775037a174c46187470e9e0f1c36686f70e021adc079815d03323c6c1c7803d0726042c459865708c612ec53b84f088c7136c36543c7821a1aec2f485d30e8e18bc3808add0c0a0c341758559117d0b9e0868869116e04342538821021a004c0df84a705ce1aec18488af032e06f436688c285cf29f40c58848837f178c2f78103078e04347e284951ca20eec4558779062104361e38103061217bc2f1810d037e0b9c24a8e5107761e2446383119736115c79b42e78612043447a830910d2043447b8483037e1aec14c82e703ae174c3a386f71e360e3c296851111fe1c6447e42e796ce1aea0dfc10d0d760c2447d887b03be2d9a086c10d094e0c420c9c1970d99058e3618f9d1d95043635d829910d2187c0868105037e0b9c36a885309be267c0de8193033201ec0b187931e650b9e489893d09060b9c4a784830ba6382c3a381d70dee3c6c1c7852d0a22256438c895485cf18c453141bf90d20c441e381bf119e12742e482e688af049c58642e780262d820dfc10d0212041435d8299078e120c2e98e0b0e8e075c31786f705da3c6c1c7852105ce0e441c981bf1972115a0dfc5d303ae1d1c11a85bf0e321cf428281bf0a5a1e6c310856c88af21a42f788d50f42252448e83f98a5a144c28a887101320f26093802885cf242c296890f0a221c64486410d8c3e0c4424e86bb10d224940de810d126106f626e8852821b187c2e987470c5e1aec14c8e0b00761d144348311093a1e3c483878d124a04b411a86cd03260664388830d1f1e0b9c07981bd021a195c33d861b0d96280c1fc84db08c60f2422b47118bd21812366c5e90d99187e188849d0026249c00988690d760a6449984830ba61d1c37b8f1b1c160e3c0eb8521127e14b44a185110e322502188c6bb046a1c443b3819719a6174c18881970e8e1d3c3a88ed30c5e196435b86bd1fba0bb430f84f509e61e441ab4827926a158449c479181b2111c77a821102651d9e35d8299020621a4417876710661e444168827106a14442e987471c161bdc0eb8f1b071e14b2413c4830e3220da3c8ce771056158c41b4767a13a382a388c0131062040c2f78927092a1c4449f83b51232158c4a1471180261aec14c89691c151aee009830711ce0c1c434830911ba1aec24e85e9104a065c472876709e627b4388871711d61d2435e85cd1d9623c4186857d1d811d9e26e88f10d9b18141868cd28d770c1c4568307078e2314092886c878f1aec1e38869060e23944568a05090639bc1c78521165e075c47485050a591aee1848307078e237400985e911ce238c24e8825032e2bec7da830d0ae71814478451f8a162aa21e3c869061215cc2e086bb11ee22bc2418e6f165e172c0eb851f0a0a1d1c47d86f7078e14b235dc5ef061215cc47f81030ac2158c47a88fb172623ca2b9c30f18b5138634d87511cb511be2a585731065116e35d835485d3422c49841958a9e237a0bbc497022d004e251801282cf1b340afc99d12060c64463401389da21a418382350942127c24b882702ce17cc17481950b7a172c0bb87470ea220bc41688250ed21d9c4148a370c5e1bdc35e85a71e36042414c831320121b54435815f0722035400941959276288c49785a711dd05de2de85cb0e8e3b4c2bd817712c2)))) (q (q (ReplayFast.packedGroup 6 0x283a01dc9f70e6e138c2bc803b104217042e588750e9a1f7c44788b104ee018c10b8fa08077138c01d85c10b961d1c7698c8b107e084c24b845e8af315e4271c03b0b920b7c35084e310ea17042e5874d0d263e842858aa9037a15bc38988c289c717042e5874d0d261d1c7698c8b0a8220fc24b88350a162aa40de856f10ae1c4c2714857962e1c4c498483f9da6125c40e8b1711011a862e085cb0e8e3b4c45786a10dff004c25546a19916161637f858510ad00ee2e085cb0ea21af43a686930e8e00ec2bc883f0d4225a456a83551f6a15044ef830d13ca142c3c98aa88d4306c42e085cb0ea21af43a38ed30b920b7c7d285410d420d5c10582111bca3544102801900e520fe2e484b310ea3b4c64581031cee1a2e43f856b10e515e62e085cb0e8e3b4c43d88af0426225201dc1b10b7217042e587510d7a1d3c35b85c905be08d401d81d704f615e473789691aa215042598f65002637943458e77107e083c1ab483f930620fc4be8ae112fd15e601d81d70b82172c3a38ed31f4a22ba01dc5c9096615040d8851d0b82172c3a886bd0b920b7c4ea803b0af225a4009835703c7078c6f04579836217042e587510d7a1d1c76985c905be3e9435080130af11a862e085cb0e9a1a4c803850b037a07dc55489470d42241a2bcc35703c709d410582550396379201dc1b10b82172c3a886bd0e8e3b4c2e482df110a004c43a8de1046a17046458357007609d412a825d0396088c6f28d51037615e40f149d5915e17042e587471da6322c0818e7714e11cde2a689f68d0b3db47f1859a86a709d42c7868506a51a2e6278491092617c439b8de90b2a37bc0198de707be083c34544ab89a609144ea84aa940702cc14784c904a927de2e085c905be172c3a38ed3202215844fb8cbf191622ea4fbc8bb0b82172c3a38ed31916040c7d287510d7a172424b8ebb040206c4419849900e60d5c7da8afb1aa2154418682110c0627324eac3e90149258e4b1897b03b62752255c245014a12542558c6c906f243c41b894315c2247a4f6c60b03a50c0e6958302933f388c4fb497192e2231a3cdc2d3133d0f1e30a83c68893036422441b788ee06da204c4d1081113c6306879a85ab01ec278414585aa05124e2c0551de5267e30b8fd6933b0c2461d436d87ba0db21ffc27507fd00160be80049313061455e49778db21584419c8fb1066065c49f497191a2065c41149699f7a22e24b2c61503a512f600d8099009e21c208ec7af081a02fc08e8f9e82c331fc5d281610979093e2f48254837b15c40de409f849e027a4b0c18f0c0924ce2e085bf159d20c6184883104f124be43f856311112496465856311ad24662858483165d198606e825880d70c540358660920f314450748fd81c2096228cc5bb0a3123de0708ae491c7127416e46978b721a5a46ec83104a901ae72d87510d7a06f422a8fb513b205f403548798b820a5c0838c4890db30d4436433f867e160c303486d8406098412a486983b24022432c47f08e62012429c8970ad62412424c8a30ad62472418cae504b120be5cd8f36904b11ec23880c28f370d0430247938ade181a3c8c5670ac22d6a0adc15b18351e3626685f083db009c00d81ec8f133cf46dd477593e6132a0cdc0ab03350cde19a833701851d9e009825a88c7095423182588ecb029c71a4763824e044a3aec30d18591d6e7c88a30865b0cb406144ad852e12b238bc48316423f9a38acf0d0e232e94186819116891c1e30c8c9e8dab09640e484628d9b0a4476146c7852e1102361c0b31ce91aee35d86c30832105c6d546c39c72107c6d746bb9b62390c20d8e3a8d630a44352c84320ad1a8e06f80a08d4315bc342c30d0c0d19fe26888148cfb242c2b3856116490abe2418107055e122233dc23320b209a47604657921618ce2b0890e8c633484263439d86fa0e7230fc1071d65186e1948b448bfb378470184ef1c0117ee6a88d6f09de35b22d3cdbd1a9a08346dc457b899e12521e6c445079915e606780d1163115ce6fe85311c0915b661a8f708ab30d047f5453788321b7a210c4211389148600982548a1f020c7ea450d8bca17b41bc4237846e367226dc01304b9070e02184db00e202cc29981c3207113c603c807f1b31137e221841908ce3d1404744db8086070c2a681ee8893112423644bb808607ba237c435155d118e02481ee878f11fc2cd422183820882188c1710605059e03d871482bf059c0af88f085cf17bc0a98379034e003215cc5bb0eb5077618282fa837b396c72f83b082bb03e43d7413592ee26240ed81df13c903ce83e800080cb00bc067812f00c902a621d8f29086d004e18385ef0bc6004c07981bd078e04d44a288ef015224bc0ae81dd032e127441c41dd82063f9c76986c30bd22b441aa8f9d12b505764e1849d1072065c24c8911092a1eac4778e771ca20eec490831114c2236438b830f0d7a3b2a054c135090a03cc2318a23037a0c1c47783c702ba254c05481d711163f74348869d0572049446c40a9826a03cc0ee894d05ce1aac1fc80f3026a05744a9886912761eac18388ef002625141e381bd0bde3c6c1c7852d0a26222c438809901522c3409388d883bb0b9c3558869026a03cc49d848314c6077448842e7826a03cc4e186a50d8e1d8c34c86b1037a04d418380f311de0a641e3815d12a6) (ReplayFast.packedGroup 6 0x2860508b8f0c51240e48189e11e36281c2b18a28939f30d45a849ad8c321e324cfc5670ad2279a4b7caef0ad627d24b3c96f0ad2159c4b344e3933e388c271496f92de15ac4d649b99da237e24d1cb0d0e5923e61118623087113ce2e9874f1412214c35b84f3032e23e4415497187d225c24c1c4d112d925f600f80210a3525c62f782231345219e47b905e90c3219c1fb886092db176478945918b2205c204fc049013d0eb65ab83ac92ab1764618867a8b0f183c19885869257221c351c56710fd0a1e059828704d2237412c84330b3518a635186290b35246e245837482df02fc0b7490393c215ac2b28f1b168d236e0e188db00dd1c2e057806e8493182c1248ff2813721c4023870b013610dc05a8376868700c41a148eb81e636da46dcbc505a1233e04d80df10bd23163858436911b24040cb894490bf2e3c1e3418d817a08b40c642fb96662c9c1fb8b2a831b0bec0c68e9290bb15ac48d485b8b12166a41fcd211f3d1fe66a8883f1bd11f1e0608fce8f8b41dc12a47bf8ff21f143df421d8f8e08743f5478d8bb61e3241fc3db1bd5102620484d1189600a23f9c08701021aec3f9483788f6037421c482f8a5615423e8c3db1c19145e28b853e8f03216c42f84dd10b91dfe0bc90268e0b25b40128410837706ec4e7417582ea1c141ed83df1c9505d67248d7307ba391a08fc11f02ea37423bdcd490416352a3b0c02507851cde33383e48e37145429647059aea0f646bb46a18d42357a316c62d18660dc2370c48b01591afe26b843c8d67134c65a46a19c2e0f7470d465f85120d6c11681dc8c43140438d45c5885e0ef22d1cdfd07ba38022bccdf31b3e08f4707457586621afa212c42514ad155e7148e2707b63592245c0b3017a06ba1d8c24314390d5e6ad8d5d07b23562187c63b0a920f642d4415f8dc2057c7408d6c857b039c03a429d8b660e320ddc9b107ee27020b0c0630789057e71b83d91ad104260608fb280d72c34417403b807601ac46b403b8212128c01d41318a9a00fa087d0811cee2e0408781111619042603588d1021201ac2b28890821301ac455806b03761a8414e80130ba61d143a386f70b7223342cf877b0efa0424082854d119204c4243838f0722150446a850b0e320a5414d86210cbe057c2df8f8a82bf1dfc2e9874f0d6e1d1c38086f7118a177441b88cf02c2236c4218e8f067632bc412883f0d7d04c624188cf09a215043b088d511b615c4730813102bd0a76035857883772494035c06b037622fc2e085cb0e8e3b4c10bc8a5042622220ddc5c100d606ec2e587450d3a22fc14b821711da0c3c15d421780d6085c45f85c10376172c3a2869d1cde075c43d85c512b1085e03585c10b9622fc10b82970e8a1a742a08889154a254210bc06b148508562d1848a837723fc035c737037601ac2b285c10b961d1434e8893061e0a72035c03b0d661cdc15e81bb06ae085411a85c10b961d1434e87471da6057c14e88ad0f061e04478821700d50a762e0829d0575085600985410ec213442e085cb0ea21af43a3862f042a2cf42ab81d7090639bc45b4215915a23ac48c88e483770af4359803b037608542a08565106e228c44789191139085624e902283771acc15e85dd0b72170439b85cb0e8a39740098265042a15d40dd8a971fa20ec22bac5b90bba004c13285c10b961d3434985410c16210c747887b0676075c737898315221f442858b01104a406c554421580761acc39b82bd06ae17042e587451cba08540dd88c3062a3c3445b81bd81f241920ddc541111a39bc14b85c10b961d4435e87450d3a39743a38ed3062a276422d83b11d5606f433c821701aa15d40dd879f0e0922362a085c10b960a5c3a2869d12aa2a9444642158b92153400985c10b961d343ef85411d1e1d8419d84d1040e0b6c43d81d71cde1de443a88b7116222f441281f7140a386c1ef821490f7004c43d88c7810a020412d487b8026210c747833b160241cc0614857807e357a1abc49d0a8217042e587450d3a22d44958881052e2a9215ed02b057a1cdc00985c10b961d4435e87470c5e1584474885716790af63598737046a17042e587450d3a1d1c769856110f622ec15e8357129d0af62e08297057a1e74035894e90f7004c64b88431d1e0cec58080c3012e097442bc1d71cde22ea41fc09708711cde80885c110ae240c2e58737107d215e2e08b370b9620fe3a686932076147c43d483789a204c239bc571207504c609884c48dff142c2b88aa88d673aec2b188b31cb61d1434e85c1052e150443f8aa512391a8624e803a8c4b158c57745578b823afc2ab862489c7158c4f844ab8bde12521abc315042d0bbe5108213137109de01f89ef04b900ee01d88d7007617042e582770e8e3b4c17788bf1f4a076445242ef8076222213bc03b0b920b7c13b80130b82172c3a786b70e8e3b4c45f8fa5191622240ef81031f52252c73b854d095620da13bc03b11fd078e0ef8fa4807700ec41184e30076078c43b88911156174c3a886bd0e9a1f7c13b8ad503b2086409782ee83c700ec0f188ab0076413c46641e38b920b7c37f86a109c606c42e482df007625c400985410ba61d4435e835710ee24940f183b51eca174c3a886bd0b920d5c6f2854d041e3bdc6368d508d4300ec2bcc56111a5138e01d88c6842f17047d286b30416)) (q (ReplayFast.packedGroup 6 0x3a2a270c52f0aa1137e30b86cc85cf179c17344ab81ae31521b1c28d10610d7e0d380ac86a70d8c3b983530d4615b21a9c36306a60d7c2b681df095615f42b085670f221b1c56044ab89560d8a262c5bb201912ae3908c5f1fa60384352435386c61dcc117896709560d4c270899e89570d8c3b9822f06c62ca44b3822f0956170455f856b13d512ae11784ab13ba15ac53944ab92de172c14c87471da612bc450436389560d8c2b3892286c70d8c255c4c506be12ac11785c904f21c8410d84df0bf20b742cc84fd0ace15e227ec5cd0e9e1adc3a3862f09fa0b0449f88e9126a1c443a04599844e16622fccc3902ca3a3406e8bdc8b330c8c5188b451d1a262226fc56d09be0d7c2b0856710fe41a45784579925641a447044df89560d7c27985cd0e8e3b4c2b685610ace137c0f18ac08adb08bc2ff44f385a60c8c0b244c586be12ac13c8721094613142b685790b3213cc43f45998b7a20ac2cc81070c3e3fd40ef898e8b332bac83489aa8af3159c2b6c4ab06be09e439084a3098a08bc27e84f3110d13f665f8cc711d1131614686190b92089c27e82dd064628c45a286e9030a06ac55e801713fe2db4262817089fb30e40b281a5157a0c342398fc91cc113ce184828d04f21c841228fb713f21cdc27344df8ace26ba1afc35f045e22ea255c4ab0ad2159c44c44ab845e2284117885c880b355c1ed8dfc86c708bc4a743538ad2267c2b381e313ad0cd683c8ce88597057c3f9429385961cb2117c5410329087e06684de83e7011c149415d82ba202a0cac54d043e12742e9874f0d6e125c11781f311e608bc0ca82bb0ba6182c48f85650ea21af42dc85c91132004c170840506a6255412a41f38ac61b644a18a61121d065610f822f0576172424b81f30a2a12740d88195128e166400984ab05c221b427e806919423e441868ded1bae37c419a901e832b0aec10f849d03e614541178363002612ac43685cd0e8a397424b85c905c213f4034830d032912ae00985af07761f14042845b824e07c21b1c2bb045e07cc10f854d092e0d8c27984ab093a116c27ec15d023913ce63a849d08b512ae1dd845688b7116c2798a0909ba275222dc4f31412158c2b584dd14510d8e58989f083e70aec10f854d045e172429681f306c63cdc150849d05c213f449243638bbe0d8c24e8b90880b0c1c19c856d05e10d562d7852c866b0d5422d86c50e92172c2df8ae30ac62e7a10fc21f095612340098b8b057616e43c68335067e1564389840504663a2c3e280810bf10cd624680131716087c43685c9045e0b8415d857909fa153419a44fd80263a2c4fc80a509fa14b434586b289fb004c4368069031e18d47778254866b16e4009878d0c2a0aec14f8d4312ca277c186833510ca13f413a825d10be166c4fc846f0ade2d440af8e61135117e60498afc832b06542b18923123a15c42fc4195928625644a8819512711ace2dc85b48d17280c557457991e6158c47f44ab8a9a1724259448d93e215942b5891e845f153400741f187760eac035400f801e0a3430b81f1057624941828a3120c23e420f8c00f051a07c210fc125057507c615d800f045e07c410f422f8b1e3cba10fc68b13a227c427188690b3107c600782bb177a1f840dcca170e35003e2a0800e823b04742bd400f891a0aec00787730372125c0f8830904aa185c0b287310e3618d20f8c2d30612097430b885b133a006438d809d0eda318a0dcc5b90bba1acc184821e801f0aec3b985b9057612341178617125e1fb44bf89d9095607c442d80ad037202841a782b310a627c46548d4113ca1c6c6038579001e155a4f2c5b90a4a1d0a3f6c49d091908be4bf85b905760b4c4ec8924837308bc0dc80b30fd924964f885d30e8e3b4c492485b89163a34386885a93b3185c2ee8305064628c41ba8773030a18842458e8d10b525fe24b848c925f2db45d3492593a2138c2b2856b179626ba481c3230c6912362e482bb091a2d823f6c0c109023d321b1cee313b1087e12e8bbd0452087c1828d4506460a7c2dc886d1ee2277c4d1809306c62d12246c48d0c320aec2dc852d0b5e145448187ed0612095465a90590c6a0dd427d859a8fdb0aec09382bb024a123415d86190fda045c29685130a2a028442f807500a61efc0144903860a26b43ad470785a61c1a246c2bb0fda217c557872105761fb42dc8925071e240c251892f0b7e172c3a386f7091924be41a8b6f0b3e2a8a481c5cd0e8e1bdc48149258f1a133418288148e630c2412e86eb06f11a76398822e85770aec492461b8b7e235215dc5c10b961d3434982bb0a8227945c58205007617244e888bf051a1c842b189f914ea25fc5a886ff05ba055c53d861b13390aee2a089e51716081401d8a070b82172c3a38ed30e8a1a7414b8617125e084c4f88309051a1c844fc8b510a9a3a241ba830d0575281e2e085cb0e8e3b4c2a089e51716081401d85c9125e084c2a689f1051a1c8401f8b51140b128c16e49e58a9a27924fbc0e504b92796497803b13ca17243908279051a00fc0e588e316a127964f289f193e222624f2c9d10d1627942b58565158127c62b188a489573b9c03a8c6d01c612ac1bc411d83f20472246c83b1186123449849e583b239ba149c7c5052602cc11949df9f22342a3c6c6150f1927664f78e951dd527565038565168d) (q (ReplayFast.packedGroup 6 0x2cc05a8abd1b3e038c6af80e5011e41ec29b408f816600b611a823f047237cc5748e0e800b387470b80051b3e03f46f280e301d200b40bc8e18805b038c6af802d01d2384404781311c36111c07280c50496119c68386ef16a23e8c36f823504720882125c1311c3602d420a841f0eae385207ec07900b203f20b3c71d1c29023e70f808f1c2203a402c8166843f12d420541679bca01e407ec1311c360394255408f80f201640988e1b088e03940628c91192609d422484ab0de21bbc3768de50aee3e8c008816701c6087c7098ddb1abe05e40168e1901fa023c20f8e150392332a002ce17000a387210fcd5f16a20d0c6f940058262386c22380e5018a11b406e8de500b204c470d844701ca1bc43768f891eba00120bccd5f005a015470880790262386c22380e5018a02cc20c821f08ce341c11a82390dda2d44707816700222fe46ed82f71c2503961eb81311c361a8470b80e501b6038c02c83d91c22367c6f28e1500f205e432180051c3905e6022824b082a106470c838702f20efc2498dbe84971fc477c8df31b7e053c750417982f23bfc2958df284431b8c7074131826207b62c68e1e83831c7465641319c3a04c40768e110ade039c6af805501c2367c0758de508aa05f467e8f89195a0f4c70b408f811e08e46058e0e826303ac6f28131033705f470e41319c2e114c0768e110ade039c6af805501c2367c016807901d6379406280b119fa40042bb8fa303362714032812d026236fc093871c83370f8c07380e11b3e03ac6f280ed015e2d44295805102f200940f68517046a15443918dbf08f6126c2548ea882f30f0431f84151df236fa098cde51abe04bc3468dbe81971ba41b84039867e030a01bc1e71345003602f819b1ea60292005c5e10bba105411a800d1f6e002c0f282430a56092c31a9059087e193c2d48f850a92409c273836f0c96114c01c8c7b0195002e2ee800d1f6e3f6461585e30bb616bc20a82350a5a0ebc13b9027074a0f9402b800b04ba0dbc055803708462dc4322863b0c9606047a7400b8bba3edc1f280570bb610540058431048e187431d84e7088603642d4864507020e0c0c083e0801b16bc2f185db0bb21774006825b0a5a095400589ef00be30dc055400d8bc6178429589e50a56105411a8859001a3c1c327805f0a92409c272861d0c8a16347b4837f07060d1c1f286e50aba0882006c179012e21642f0852b1dc208d421b8375089e04c47c2902709ca139c31d85a91ebe0f9432584450382117400682d705ca05fc604417982f204c41bd417986a2025c11a817906f21784295843706ea113c7c28131204e139416b863b0cda16a41f282e5088a2cd2227c6d30386192a1bcc5e10a5610dc1bc88590b350dee3bf837a86f309c458f437590b2406a0bcc8591e0e193c02f902709ca139c1bd861d0b1a05e406a864b1ed21574227865507c90d462f0852b1dc202f405880bf06a200944028c2c86a302f42f0852b1dc216bc6e785e304e627ac42c818713e20d441bc8f1d06e927c62d78f0707190d462958859030e02fc05880bd0bc23b842ee89f1100a27dc81384e509ce0b5c322863b06f60d4461149f78162048c03649f18bc2140a4f5c52b0bc617844f2c2590b2e10fa4f1ceb90be10856355821493bb033c39949d9997e15b451149d58b8e170c56c49cb8a9a214a4d7c54b077926ae4d88a7903b22842475c37f08360e0c59d808c8003000447549a98032412a1e9c75307a638f42988e14933f41544cf8a9d1482278a4cfc9cb153a28ca244c1b11b650ab608381631da61bdc15685a509111c2e00a870a8d37152c2a6869b045e244246fc6ff117d1a6e07c854d11be26a40eb8feb0a9615342a08fdd0d361d444cf891093531534458499f8b9617344cf41a99182256c47781a91201267e2df8b30931f243c2b1890491b323644a981f71115262616d897f96a2222a337c5b5038e19ba4bdc64f0ca2166a4b7c0dd15c9258e02c807f08963e32105c20b1db91a2e345897b14ba07644fd4951894a01d403980b1002e04aa0c7c609031e3f2a4a3ca19208e29fa2c5c58b0be124be2bf853e870b16e4731418f831e0e1237ac443082e1bd2495c0e701b610e2492c1891f95240e4ca8f808ec3005c3b048c5844627dc03a418d831a05c45ae47b581661ed2450c6db1fc63df244ccdad1a8e0f6c6d5486980aa01646b54405880a37ea0cace770329219674f885d8bce30f2422ce1708a2387232ac0570ca9087610e8816907b15c4729465583821952418cabd04b91fd661a82031fca02cc46e405380a614b23f9c3a907720f22142c01903ce026414247ed8a2a079429646618cc223723f0c5db09a22eca3c8c5d908b517fe2ff830a8e63209421d410f821e08ba389c5db0b761d7c203405380a62c32388c825087d051623b819281e717740a240ef812e03ba000c00101e608fc6e046a38d4620f40ef8844828b0a7c1918305028907e60fc87f48dd3096412e81c512051b661cb8a6c8d9b381c70483dd06ad1b1e41280c31fd202a2362c4d7118a1afa351c1e115bd1a2e28e896286830d044124683817a02fc2c445ff86723dc21b9cf1706e517e616e815e8b3313bc2104579804e3ff21a9c1eb06a5088634182208adb158445f88d705e639ba256c5c1095a15ae522856c89fb004c18541f383e6) (ReplayFast.packedGroup 6 0x83c716408f9f0e35c2046cb4502ca0b740d386a481170c4c7304067908e212c0ec884080cb13542b540358da22e52017cdbb1b8608446a740019446047c0008a10804716fc4ea40059c2e00d46f280651c32022c6df8023000a386c0338e7f1abe1a8401780d30301019e0028e1b006a37942768067027e05e2033c0051c36019470c8e170896357c3508066800b00d46f284ff006a37940c38005028606ba033c0351bca019470c808b1b7e008c01780d302ce019c70a86410ce2119c20a84190dd6367a01ac08d006a367c04780c700aa215a063ce1d011a386c27780d700ca3864226817d00fe008c399408f9c2e0f5c04680351b3e387470d84ef01ae019470c80050702031c70a83cd1f12023a063c0651c320e0470e808d1c3613bc06b844d082e119c3788f890799023e378808e811b38740be80651c32022c6df8023018e385401e808d07ae0fbc6af8e17019e019c2bb8962811b031c70a80651c32022c6df808d1b3e106c77c8fa30192385a046c0c71c2e02347aa8cac811b38740be80651c3202346aa89628193019470c8e1d089a05f403f8059011a4002063cee3018e376c06484b51f21032670b80651c320e047718d5f019e015470e844d02fa01fc4b190011cd63e247e1867507aa0ff4275857103d9031e6af80cf011636fc02a80651c323874226817d00fe12e47998e70811f023c557408d8192033c42b8d9e80cb02346cf80c71bca00d40728064811b02342138e1b018e379470e84ef088e035c20a814f033d023607e8e1b011a385401189f91abe41b40a7863681fb031c0328de4818f031c6cf813108b2109c07e41319c36023470a8023029e18dc8368d5f02aa04c20a7c08d1c2a3ce40e041318262031e0a780c70069053e6af808b1b7e023470a803d004632b40a7841502fd031e0aa8622811b031c0468d9e83030e8c03340359c36022c6df80350302385c0ce819b1c290676222841f07b208aa0c0ce1b011636fc01a80231abe1f9c70a86a1029e10640468e18818f00144ed408d87ce023470d8459084601943268de4811b02340da8d5e811b03340ce8e17011636fc01a80231a3a019c7a186391f4638740638de50442376c0c08d01011a12d420a8168818f13bc0634221833a38740a18d211c2e008c0458dbf006a0334033863700b201e411080111c2508866488c930e86149432b41b5800a3baa0cec4610d42066e0a383e882ff357c0118e150fce386c22c80fd87da1932072c427036a367c7d180790192385c02c8e1d108a05f480040659c2e116400280651abe0fbc2408e1d02fe0392032c0cf00ca18f43348459000a03f41f6848081fb008c276819b03390196067808b1b7e00bc02d802300ca019c6568387134a03f20dac08b1b7e10542138ef91b3d05fe276817f09fe37920bfc07908a20164011817d01921cca0b3d06d14721bd2045c08b094605da047c4150856023c23340c7818e008c3f4863d1e0238720a7c7e9018e1f8a07ec59716a103964fc8d9e81170394253808b022d0396072808b16d503c60a78f6e81cb022c81f402d8aa2165c016408b8932039470d80f1093a039470d84931c2a03f42428023000a3dbc6af8033011641b207ec3d91c2d03c6249841d1c290396011800501ca124c0788499090238743d7827f195a1274421878081e30394002845909321202072c415090a0014249849d01ca124c26b81af036206140c481651f3e07e474b887081cb385413f8d5f1bca32b406780330046019c045c6390cca0e7470b40238046386c0728de5025a00140458efc8047008c0728de5025a001404584f9035d008e096800501ca379404580230359022e07281871bc9008e04584ed1c2e1114011846101ca379409680051922324c0d280f11abe1a840698167076e33b420a804b08ce385407e86f082cf324c6488005025a03946f2808b034a3c92078cf2505b1022e0728de5000a04b4037c187035d008e6cf80e51bca061c09682210d1a36fc01a82390256059c00b80cd08c2001470b80590046386452683d700de1a82011c0e51bca061c096868d1b7e00d46908ddb025603c40128017004600140da8e1302fe2144707825f01161bec0d641b5830e04ac00e8361180606d434787c6844308e41108dbf024e0acc0728de5030e04b400281ad069e0d845168e130d0226541508ddb0cc6383c12f8d0e8443088470a804f01ca3a6c6f24239844238541f38005025a088470a8e7901ca37946488c9304722d442958187035e06b427c8cb503d508e6002812d0442385473c84610d4221f2115c0cd212e0232110c12d000a08841eb83df00ea357a110cd9f02ce107c06684690dde3e8c39f41c1900e385a0b3c4471c3903960728d5f025a059c70d8179800a39e470a83f31d423fdc70b8d031be638446cf823f0eb1059e0728d5f025a188a098c2231b3d03f67c48752811701e411582351f2a022a072c0e51b3e016c70e817d025e36fc07b80cf025a385c42281c102ce01e402a8f630ea50396096812f1b7e011c74c408f88863862016c52b16a100160028e17016202cc05a81311c3638742778de5157a367c0478e19049602c405980b50262386c2778de5157a367c0748e11005a02c405980b50262386c2778de5157a367c0718d5f088e039406290970dbd023e0988e1b09de37940748e110162))))) (q (q (q (ReplayFast.packedGroup 6 0xa3461c80cb02960ad405282b882d70a7c32f816a844b2bf40618ec104c6166a110c5a70ef608441078db4842b08446fe41f59d4635b20f6cfdd11cd07a6092866e83c73f2c3b98e4c82a3054420640399086156401c41e18aa6142204dc1bd09ae07e473b83b501f2026c66c86c483a7077c1588225042a1a620e0c30900160ae20dbc881020e21d20daccbf072a0e5c48a4147828e25420d6c3e911f101b603685d9171e151c03941ab8086236a0d3c1490965069613882868017177c005419f851a1c8413c803f139d06762b8872a8337271c566417f8a9605fc4a241998a5611bc390417f8a8225042df88b902fe0c344689003120d05fe0bf81650317055c5a2417f8b920b742a0900302fd061e13d88c482ff059436d800482f3062c49341778b46355a027c5e90bce013c0238b2304b9051619180cc8097012c74541338bae372a098ced303c503d625181310c1a03d2098c4cd0c6103d65258a26805f1614457400f970208ba006c4d503a5000601785b900021e3400686151eea266c0098473174d00060178131045e149c0078001026600ec11781d70b7222fc12980f48267000430a800d0a8204c4017822f001e04cc80c81e506121cd41468b450c6a217c46e4133801a00bc00790190a96281461c40f592b240244764001826203d4000803a81eb00bc098822f001e22fc0eb87731cde235a054c63511b9003e0178131092e15042a6800f131a000405480f5123a23541c985c10b9e051207ac54d0a8204c4017822f001e125c295898d000202a401d8a151eca142c07a8875116e22cc45583f7072607dc71040f5826200ec017822f03ae16fc2e5826701ea260447240f58e8e1bdc3a284831e36410c1c988ca8153242448688b112322322000c54b005e04c4117852b0002153430a86010b1a263c3b980a8801f125c017898d005e04c400785410a9a03d4355874f167103d611781d702ee158c1be80590f16248c5718917120a21fc48e857109060f2c76c839907b6142c63f8e611e2a1d1c3a6874f03061cf43ef86930cb203d429a81f50946304c10c882b01aa04ca0bbc5631e36245a0a2cf1b126d04c62a5802f07f1047e16e82bf1821027e2a0841317162e5a007c4a302ee125c2a5854d000216a42a0802f001a16e430a809f09ee3e44098822f1716051416e82e1023e049c5188773133a003c2da80a10a4a014a0a2ca231b9104c62d485b90a56149c2da811f1bd635ac6e4815f025e20a208fc2c305b9027e24b854b000216a42a0802f001a16e42f780131fe60924541858d023e08bc0eb85270b6a0a5404f883b118624c4157893c813f027c7dd856508bd047e4a9895712b620f408ac95712760fdc490410d90c221ba000c4a30a9a00bc00686151a06152c311908500ea01cc13d8ee718da140c55c859b0166006411784d30cd608b400040dd8a560a7413940cd853e277a054c4a3030d003e057808506c6005400f81e9001e1eaa04fc5cd0e8e3b4c15889d080d32b144da8a810426286a017c65b001b16e430a802f0a56003426a81b70baa17c434b800b02f1003627c861500d21534017810b03562b9400681311cf60d9c29584ff02be214a006c5db142a0032048cb330aca2802034c4ff005e15042dc861500d2166c04881d303ca416404f885f0026237204fc0910b72004c1414091805e1854034859b08261534085852b0a9616e404f858105062e9c2ea809105c2066435d8b270bfe00ea048c09110a5027e30a80690b3600bc2a6810b0a5615040cd89cb0123055c0af4069805e1534085852b0a82185427683b11fca027c0348e7b049a128c81a40699e5a152431d82d709ca0dbc1f2841f1596024403e80cd00ae3b7a017c54b094600ba032c30b1cf500be0178fff00ca00bc81a8013005e16e430a80e90a9a01d4034406580ca00bc0748e7906d216e430a8069814a1eea032c02f06c20da408685b90f1a0a342a086150a5a3f942d785130b1e01a41c282450c0e104431482bb022e288c08f8dc516c900be2dc854d01ba06940d5811500ea00bc1178065190611dc742817f02ca051436380a90a5a06dc060837719da005c481417f814a0d620a2c0dd022a1854017822f0b7201947428c83035606941b881650d8e1a1c0608815028904562dc861506ba0d9c3c6810d09f239ec2d7805f0a5a05a42158b6d155504362dc878d0c2a11dc23984fb13c500be06e854d035601d424b8177144600bc44540e3817202ec2c440dd8c2a03742cd8477045e188c23983c70a8216e41e881ad0a1e06241e882e1014a140427e897f040e30d457f40dd8a8216e430a819b0bb2160c2c080dd045e019401d8c83070a13c455e8711028a14945a5884c81bb15040cd8583021a11fc06e80e305c20454296871b036e330c10186bb16a226c208ac5410336176430a85b9021a13e42f880dd0b02149408a8145037a213208ac10d08fe038c170854d022a125c511817e821b15040cd8615021a06b20cdc85f0d0606b20ccc52b030f0b840af4181924622cc4708ed511e505fe767891082f311dc2958541087e01244674167948e25e44af81e1131504d609a89cd146a076454f4155827a189a033c6a300cd053e06f8e94827f06647c984f4826316e465a40fd86720a7c18840e5867e182c2cd83411d81033e0fb8004819314a424a40c79ae2) (ReplayFast.packedGroup 6 0xb742ec8013002a183c15c85bb022b2ca44aa8053851a198461c40158092348424b80fd0362012416f8f9f00a6045400a8019002601340238e8b1d1e004c42181a8822b080438281151bd9014e2dd8f9f092e012424c801300a6135c4b6405381fa06c416f870500a637b417d80731a6a06ea086c5d104b9037e024856c80d7090c31a891b0465014e16f81b10076043407e8dec809f0b6c4a986bb1362033c56140498932013c024811c809717642ee81ab0149012624e804b009e126c00985bb00a607240358017092e0144026875f0086012410080df028a05cc14686e908c62d142458d0e81bf0b840d8827e80d716ec029804f0e72012a029c49d009601ac025849d0bc2013c13d80a500a6418c162905d0929014e025849d0bc2013c029802504f6009c2d785dd002614fc2c7905914aa096424a86e701bd014e029806b8b5e02d45fa80a5059224ba029cd17024e09ec06f404b893a1264029804f09360acc009804b0bc21254035811f04ba27bc5c8411f856601ac6818b9080d708d41a7828d04aa09747f88d030dce0f941d280a509ce017c105835d0cce3ebc788404b8026231c08f804b009e126c02981270a320804035411f809e047624d855081bf02944b9805e81271b341ab83df0fa1014e027849b02ba1d8c029806b8ad60eb2029c4d70979013e24d804b002616ec06f8f370a2a144c027849d00a6231c093897300d6024c0238e8b09b6033426783648127012c06f8f37093a014c00988c7024e07c4289806b092e013c4b981290a2a126c2bd80cd1d16024c0d781f280a7012c06f8f37009e144c24d82e1024e317c139404f8932012c06f8f370a261454509849b00260494093804f09a6135c267826f023a0f240f8827310da061c0298047029607b2029c0130096037c79b85151426049424d8513024e013c26984d7023a0f240c3827303e204a40ca8053012606bc61c8220823b02bc05d870b118e120429482ca809f012c06f81271e6e004c02784950192231c0f8404f81be004c73d8127024a044c026804e81bf16bc6e68499093a3abc06f82c700bd037e2f0800b0bb61044650816914d23944364830f07421a6a025c49b009502062f3811f10b9012e06f804b0b6614b40c08dcd093a01cc0eb8081092e06cc151829f052a007c08e8113092a0a040f78c39057e2d120f7c2e103de088648880fd0ff107be2e987470e9e3b4c35b809f055622fc1108563174a0a0a0c0c54d01bf126c24c80df0103012c15182a1053e020206fc49d0096125c0d982a10026037c0f78c6104f61d542f3824703020a34170827f8cfa25dc3fc4181854207bc02481d7053e0a54231811f0196086c0c0424785420a7c00980390cf60a3c23141f3968a0b8206fc29f00960a8400980df03e6125206fc49d053e012c24b856b122206cc15080131d16340c13f824701be0ad41b182e0856b1fe461c80fc84ff179c24b82a1053e16c400985bb08c6399482c8cd481030ad424e81131de1012e02582a1054609fc04080290b6207c42bc83a7053e004c501809c84ff004c02582a1053e2f3c745404b85420a7c0098051009506ce0d9849d092e16cc6e681b1051a09fa15ac013013208040268e8a8367125c15a85b100260b0c15c82a1053e06cc24e848b099207bc3e2427f85420a7c2d880130b76118c2458e64836706cc2d8801305860ae4151829f0b6607c4296896f05ae0b4c1b5848b04fd0b5e2d981b3054616c40f8852d00260b0c15c896f051a032a0d9c1b30b62004c16185bb175d0b0e2d88013048a185c15ac49d036106a6580825c830306a42e981810e8e159c76982ab11750a0e537900915d908864b488ae83db15ac0d882e101fa00146f48de11aa237b46cd820d083626c208cca231b6503f64468838813f07b445c401f83f2210c30580350eae007c032ca4b0ee9007e0fc8035003e00e430585d90b72019407680e1013e16342928f2f0569027e29584da80cb00d40fc801f0c16176403280131cf61e4426c406583f2007c01a852b045e0e3c2ac833f0c1617642dc82c30b36152c2928b8d03e22e2c04f822d01fa01943cd83e90232288c11040658ab217642dc80350a4a2e340fc833f003e14ac0f88b8b045a03f4032422184420a0a161c1f9003e00d442185590c1617642dc8eb70b1e149415acec1171a0ce40f880658c16176426c8064806b3fac01a85d90b72149c3a141e38a260e3201ac54d003e07e419f8541056a0abc296854b03c63fac197860b0e3619ec4218513081a08bc01c855900690aee24e84d8806b13f44a98125024e25cc0d88005006a166c2b98b0101be1aec4d540358b1e095401a80910bfa057c4d582230d75078e2d981e2856b080c299871a83c70ce40f142af8b1a4102143ca1f0fda292c33d41f9867e007c2ac88250a9615345b08843093a3ac40ae81f91a250a0e4e089b713321c5c4c3427f8992096200fc7a70f921e5c6a9827f0506150484087790f0a020400f82870ffe16fc2b282670f82075c14ec0131d150a1e14c84830e321e82141c54b0f5509fe3df80131d5a323a0edc067197e117c0ed81b684ef305c60c85f0838b071c0e285911d4d097e02b86ca84b7208c46681071155094e14681ea849b097402186f2849708ac06742498b6e32d427c8c38847310341e7422b8db63db41b8414b8c2e)) (q (ReplayFast.packedGroup 6 0x16e40a282c101421764184833106521534048854b04f2014c16e852703d1023662f86a5002a00042dc8e91051a0c2426c828b012e04342a5865d01190306146886704f1024631a831f0371017e14686170bb2176c50a805f01823d02021c5070b8e04c434f871f1d8a2a24554401f908616dc00989830085003e0078001003e00ec048854b0b25013e01d804e81230ed426b8001003e210c778811d1a6210dc35f847b1dd1003e24e8091091e02441da854b0a4a0ecc2a0882f001e0eec05185b91d0a1a743d5879105ba1a94148817281230574000805d208216045948d31003e08ec35280b10a9a09240a58001003e16e42a5858d048608bc24e809118da17e2121c04d0489052e000805d208216046988b29003e08ec35280b1049215342ec85b9093a126c12a83b70e1a0b7435d814b0a4e0724559824284ab125424d849d00022ca400f823b0d4a0a4416e885c8493209475842458bb2101a121c2a9098908f64e8826709c5017619885830f61012e2d8804b18e100de01b805c847300dc12f4235806e2772003c037000d075601b81d4802300dc0084221806e304a101c0370c55080601b8c0e83ff00dc73541f3806e3e320f7c0490965064e76b8202811b1dcc04640ef87360e5436c40cf8bae033a03dc5d702bd010e03d860903de010c58086090bb216dc0598583044a3df413480131df60962021cb01104a030c077859b012e07fc0c980430b3907be58085d90d862af44128193057209742bc86cf073d01ee421865b00f6320c4928f73018506ce2eb8248834724f40d189090a9e24ea0d1c9090346153449a87730ad9068e0d981ef0cae068c0fe8a86834707cc57b854715f216fc0d181aa83e70a6449a88830a8e077c2208936836707bc0f986570b9206ca0f9c1ef03e615a42b08a2883e728942b28b7c83df153448441bb83d615aa0d9c03b060e0bc414f83390a8e30d472641ab8b961d1c7698fdd11c9068e0ef899082db32a41ff823d1bed058e08684ba829f088c184908504f6097208cc4d10be103d67728ab3047101fe03f81a315fa1ec203fc29106bd01f60cb892680f711fc04b8cc080f30b8408b81b101fa046201bc7a50ac21e9403c80f5006e1c9c3a485cd0b96204c2df816c806f01e40a7879f006e15042b187f6806f03d403c814f0f3e15942a088130f863fbc0f7803700f601fc03e862f0e022e8c3f28307037a200c56e8b1d0ffa0914406414f80fe01f47f087ac80f301e407a8037069e00ec050c001003d01e60a7879f01421d1c392862f01ea00dc1a7803b00fe01f440880790a160ce43c9855e829f03d401b834f00762d3c05087470c5e150403c40a18ba603d201bc0f5006e053c05081ab02c5028607a80370f0e15b42b085cd014220620d5c0f5006e17340a787871026028635c80a0829f00dc0a780f482db15043cf41638fba17042e580f4829f1504050ced90f3d00de3c380370f3a15843d240798fa60bb43f24037835606ec03c80a1165206f407a822f0c2e00dc060cae511ee01de2a0814e806f03e416a828d060a096407a81bd045e16e403b82f902da00da050c7470e02185c000807902fe058c07a83050bba028415c822f03ae03020b1c07b00fe1f3c25f84dd16521f62060c7011da601ec03f8fa50fb62bd426040a18e8e01e42dc8617197600043808ed302c613643be8b730c2e16e465d874d0d261d1c392807f00fa1504390879f086610d47e9852d0ade14142af81b280f32ca407a8617000203e40508079045e3a941d88ae91a760304135854d0e1a3d3203cc6170b7232ec59480f90142194c03f807903e636842a0879f0efa07dc3b741f3886610d450f82890df9028603d807f00f201f46ee8da50a8207cc05041bb946203d430b8001030a06ec11781f3837a3e420ddc323177a0c141d88ae906e20b4c0d44185800216e451883230c2e2ef414f83050bba0a341138b4509e606147468621157a3d3439085410a560a1c19041ab8f061d1c31781aa82c701ec03f816283672aa43db41638f962b743e740fb822e16ec07d40f581ea1ea43b8856902c503d63d4849b0eee1ea407a87950f1e06cc0dd41ab85da1dda0b1c54b0f3903d63bb816304021ea43d687830c120c1c83081ab0f0e08043d680f50f321ea4304878f055a08d20b1c7a90eee07cc0b1878f020e06ea0b1c20104421eb43bb82ed0c5e03d43cc87a90c1212c40b18768846b1da425487a8840308043d4807f00fa1e9411a86af0d5215847f0879d0a861e7a11ac1ab00f601f43c18ba30f0d080610087a50ac61e2a110c1ab0f0d080618387a903de13445d541ef9fb230aa0d5c1ab09421ea20d5c1ab0f5212a43ca81ef0eee01fc03d8add0e061be451d876883e72de417641b3820e2c6a0d5c1ab03661ea20f8c4a9104107be24d878e8367152c0d987e1208906ce3099029051a175c2a2854f1872050c42d41ab8f521ddc0d981ef03561e0a0f7c2ed05321ab434a84af0edd06ce307877106121dcc830877d0f1e06cc0ddc4a90ed106ce0d58783162e3b1c17641ab86523f2a0d4c325091634ea0cac32b0dc106062dd84b282e7255c4538d6111dd05a6195832c829715ac490414589a23a4208fc3330ae9047624e883e802b126c00a41158daa095200ac0490bb2004c00a803b0c1e0ae424e85bb05ba045200ac49d0092) (q (ReplayFast.packedGroup 6 0x17cc03c83d7034615b449980ab0ada17244ec85cb0e8e3b4c37b8aad013d02ae24c80788153129c03c409f98fe29fa04ec54700f3268403c809d0c060ca411d857d0b0e15ac1a9831f06120a347e988fd023d027603c89a10c060ca411d857d0c1e148c02f40798d72268203bc5d9066a344a02fc60f1d82137c790402d9652017c03c87730ada00b403b80918ad6075c4df40798c1e1344625807880ef017c3b9856d165200b430787d500ee134403cccdf098e18147908fa7051501de3b9856d005a292202fc02d037613442638b2913e500d64768565112500b60168773165216e42ec85270cdd00b62dc822f09a2183c65d88148043133c55980f502de3e7a00ec00b004600b42958001003a00d401d401d8016000401185410a9600b405a80768017152c011802d0a8201e402f80010046152c005802d0a4e07940f381d70a820074048802112a6230404f809d16ca158c5d0409d92ae158c04e8b14813f2c2c2b18af280430fd40eb85b916721d1c7698701013e02a41558fdd0b4a0a542d0872d035632cc478401d803a008405b80b903260d2406580ab052a3932065c9530fd6206c40b87d7013a1fba048c02d01220a8c06e40ab96721d1c76982ab015322fc4568563123a29ec52c80978ae2022a048c541001600b429581e500261fd402f85270a9a152c01185b90b6a39342ef86a7012225ec0554091978a02a202fc00b005a150429581e5060e1fd42a5802300d600b42ee80ca80170244016852b000200d400540538b2e1634072400b812e0004011802d03ae0244066800b0a4e07940f385410b722e3420480532042174c3a3862f1da60aac45f805f14be15c42aa8b5f14a50336048800b005a032e29385b90481025e048800b005a149c2dc82410a96025c46040b58a5600d204bc54b11de152c01189010a9600b40eb854112a602442958001012e2e5404e8035173102762e1819c812f152c01681d71fba1a4472e854112a60244005852703ca079c00085b903f22e34204895b12ae17dc49d40918a96008c016854100f33d9403540779eca0242035c2db007601aa016c0230a82152c016807900760c1c03b87ed10da024616d806a805b00b403c8307011a01dc29680f9118e06f4066833708e210e404c845680ef01dc0168079037a3e44011802d00f20c1c46383b907520a9418082fd0452089c3f98f30811b0a3c8394079805a002c2dc8079011a14543b381d10b69023614e807980f215342a58001024a07ba03cc02d001616e403c80131df501e62a58077004600ec32483450a9a00fc016800b0a8216e403c8f6d0b2a094442a85f1085a0b6c7188e33137238bc08d8d6680f3150403c8c35049e1a1203cc54b004600ec4c440778c1600b400585b90026210c4638077012e258477d822480ef182c6f184da805b0004011854b005a0124117812500f101c6024872d09b100b62a5802305b600042a0854d00ee01c40168eed007e136a03bcc350a72081c7b6824f19a900b62a68001045e152c2a08071000a066c445800512a607dc0168abb158611940fa40718a821fb4102854b00460b6c117806b91b2001202fcf151172137452d808b149d014e2e987471da6230c7ee88f0804700042dc8c5f0612185c03b802300be01ac029816900e2278a029c28d00a63d340468541171d01c602484d880d70a340298f4d0046061403b806b0516025c5b887210a5610e2035c6170046317c2a681c100be00040b4809080bf0a340298f4d0ade008c2a68185011a152c30b8309000216e405a805f00160a142f88071033201ac16981ee80d705940af830d12223984489405f91ba416400c809d0219014e011854d030a0a34184800102161fb402f87b500a602d411988dc80bf008c1468617061216e4005805f1df60b4c065405f82161fb40118185051a185c18480010b72002c77d872100d60962029c54d00460a3418480010e1a12045a280e10dd1008e01180530016017a029c54b00a604640b2405380a609a403b86170b720c242f881091fa6008c2a58001051a317c18f8327104a136409880eb11c630e2098c49d05ba2192011c1091fa6042c3f68461011a152c2a08053000215340bf80770c2e0c242dc87210a5a03842d785b30be23bec04e84d90ad61ed4549801712a608cc0b8828100460bf418686b5170e158c5a4410b8a561db439041098a9604240a482dc8213042404680530a8209ac2c6854d0b72059461c8189069a3a145c7819902be042c08ec03f0e4104262b780530a8230d42a5854d011a21f4464810902ca001418681f712a6398459841098a960b7430b828d011a014c2a080c10b1a01dc62f80010b7204641fd8b8f02123a14114819903c6127426c843901320484014411983160b72060c26b16da1622029c00100ee185c18485b904f2152c060805f00a617c415d82dc818301dc046828d0b721534184825900163bec7a685410c2e17c42168683018205c400081c104f2317c04880dd04e20c041a640c1851a16e42a6830904b2002c77d8f4d0002023403b85410c2e1a0c0e0809104e20d341538f91060102460b28e89168901de2a686170b720c242ed85f102320234146809120be0d8c06080768123185c2dc83090bb617c408e81a50582046404880f905ee132a08ec001058205945a2854d1d11023630b8605011a) (ReplayFast.packedGroup 6 0x16e400380310b6e002405383bc800f0024018803300ae0044003805901a2015406e83db18ad015606e85b90b7611dc2c6816102fa037427683db00aa349c22a823481a300cc01885b70b76069a053c477034d01662db85bb034e13b402b8c5302fa009c66680d100aa34342c684511a3207fc33a8c5302fa16e42db85bb029213a42fa8cfb07420b1c4ec8c1c802300cc06e8031000e00242dc85b70b76069c0088d2280670fb4004403180120fb40198c4d19e6001c00485b90b7603740188477077a33941ed8ce6806303740be8027198a034402a85eb0b7217b42f285b70b76060409e827719ce0f6c67283bd084610540188ceb1df23054321403380121cbc013850d0066050c23e80270a1a03ac2f685e51d3900ce013850d0b6e00cc27f81808067009c0a1850c80230f6c23b83bd1a29001e5e880090b6e16ec200800707da12ca003cbc708a201640138bb70b7216dc2dd847d08ee13fc1de8ba9178605f41be80071f1213841ea400980122eec0048bc700b22f345e8844701a616dc0a480111786201c7c482dd058e03645df4011801205245e68bd1088e034c2f585b90bca16dc2dd83e709660ef43b084ed0a0610544b9846b02822efc3768bb1030608e2004c0270bca166c2dc85b70b76015454780a7001200cc1eb83dd07be035c1de8761082a042c69184b312e6111c2768cff002211aa019c0dd004e0f9c0728ce719ca33141be803306da08441078c6f08260012072c0270b6e0b7416382c901ca34346668d1519f632642228183041e0752072c027006603946918cd119fe32742238183041e080a072c03300aa009c222880706fa3e241b680e501b2336c1078ca681cb009c64a820f199103660c181f28013009c54785b71a6e33bc68f8451001203741f382dd1a220b1c16487531a0a328c7c48200801334dc2288cef004e335c54785eb0b7217942db85bb07ae0f6c2598d110a061d840a0897319463414107818309c20022053c4a70292029a008c0110dd9035e6868d1107ba2f0a069c027151e03645db40a78216037202bc5b70b7613fc743403199ca10c45f74027806216ac013858f0a7d009e01380570b720b24053825318dd029e0138057006214f479781d7051a03d2013c057006216ac053829118d61a942a3858f0b2e034c29f805706b603742dc81eb0b5a16dc2dd81cb1e0620040ee8019004e0f0c0498175133e059c09a83190ada27d44c981d914a1034e018854701ba165c2c785ab19de14fc673880107ba2eea02bc057014e1d942db82db0b7216ec0f58c6f133e1a2c0b380b7069604d418a8ce080af16b42db805704c609847264057814e2d5475e812500ad018679e8c6e80af16e40f585eb0b6e0b843608c4d0d16015c0334031806216e42db83f30aa100de4cf8c0c8063039408480310b6e029c2f585b903d61b04170899f00ce1a2c01b80e901da313402bc1971fe6108201bc5ad17ca0b4401d4031814e16e42d685b7052207ac018802d0d4a267c0428df5043a319a018c5b7021216e405381eb051216ec0188839133e2eb46378c29188204bc5504031814e16dc2dc81eb051209d41a9841500622eb45158c6f00aa163c2a880d318520d6c64483d71882047c6394031814e0394084810d0b7216ec09a805700620bd423c403180ae042415980e5006e0184018800480c3029c2dc82b3051203942db8c29006231142cb8551093e328c2cc8ca68063029c2dc80670b7a0d3c10680311e2a39840c18edd0ce615a4632895d0c3e0c6a018c20d00623b7433b8f4b0dba18dc2dc85b70b2e15441eb8c2517c6347a01bc5b9014e0d4c20a82890b6e00da02bc0a70b720d4c20a85b705120394030803797622eec02b8c290b2e163c2a88ba9179a2f541eb80d70cf200da030c0a70b72042403385bb128e16f41a984150512039402a811918520d6c094811b00c6018410685970b1e32546228cab1946047e0bd8036823716e405383530f66261475b8f3f19be26ea08cc5b90b5a0b44002830d041a39846738531139104362db85b903d616ec16e8bbb18de00144cf816700ce08342b689b310f22612085c1a119dd04262dc85b7094e1542072cc3304c2081c05385bb01ca02dc2c780f58b720b241678c6f19ee338467985f50269039605385b90b6e267c1648c6e81c314bc12540dd81ba243c2b2889681bb18cc00e890a819b045c6fd81b51b75032e496851d019a195c0658397117e222456381d2819b02dc2a789568197255c05bc0cb0a3a02dc2e987471da615842b39045123e22fc44481df1cda0aac4768295067206f44ef40cb8196028405b40cb816e24a445d859f024a32fa05cc56d117502de016803a813b32a40b682371b4d01e60db881c805b00b40118078805b01e40508b29013a08ec016809f9086163402f4077917e159405b895c805b00b403c85b91652210c03b809d013e10dc21c823b0b921764352805f0b1e20dc04a885d05ba02e42da8121161902e62dc85b3048a14b204fc079013a2ca411d802d0b72210c03b8eb10bb20e3c2a0805f013e14942b785cb0e8e1d3476986f70d261acc14a80ab016a229444e8f1b13d2147c03440b7917e22f428f89d2816b159425788be815721cc2b288888153117403b409f8b82186a04ec0791652150411781d7047a16fc42440798ee602a4016809d1652)))) (q (q (ReplayFast.packedGroup 6 0x7404b40d78ac20026004894c8193002446c40b9801220e205bc009033502d600480fc812f00244e1408b8012254a01fc0090c9100f60048a3e807700242c9403780121fea01ac009101d00c6004888a805b0024490402780122512010c009114d004600487b8801f00244ba400d8012255a005c03f0ca2058a004c0090a820084013800b001200340078bbd002200dc11740118ebe008c802400f804e202c006c0450ba61d1472e8011001e037c018802d006a174c3a38ed30aca003201ac0210eb6002a018c00b00460022013c027004300840044027801200442e4854d16c1002e0078009004e002c81b4027801e002401380df0016174c3a38ed3006a2f2c4528541112a22a404b88a2804f0044004800f01be0074013848d003a174c3a886bd0e9e1adc3a28e5d0e8e1bdc769854d037a03740228f1b18fe00f41c88541206e04140168565016a23fc3d1895912860a6c09f8a0b0a760c5c110402d914a22a444f85f71145009e004801d004e00dc812402780760a7c004801d0bba174c3a38ed3045e27444f081d70562040c79b8ab30a2a032438985ef031900460008008801b229445f8bcb11d90026822800f0012035c4a740098012035c4a5400981ae0024009800d004e00b41468707093e037c0c380110ad609e439080b908ee3edc04c8737006100b6013800d005a035c474856b08ee185406b810f11f500b624f801183ae18542e6874d0fbe003c06f85c90af2004405c80030aa2086413a8fdf0ade15fc3ae8e60801b009c30a800d1d75009e06b893f01ae00242e687451cba1d2406b8ebb004e23a4183829f037a01140f08e72804f3aec2e687470c5e035c01388fb01160c4c2aa901705d6056c02240278b9a1d1c3178ed301ae22ec8048fe703ae09e410d8741061a05941698049197d004606b8a49004e40243128b02801f02dc00a80b7001e02dc016902909ae004206fc0df0157007405540df81ae221a010c54d0041035e2b38561123e174c3a386f701ae037408c80df037a01145698561125904662b081fd0ba61d1c76988ed05e63f7208ac0492065037e06f903281af129c24c81fd0ba61d1c819811509aa035c2b08ed31f763a0c7f381df132d045623a8499016e07f42b685d30e8e3b4c8198115051a3d342b08547171e1a0c7dd81af1d063f9c5a281df0646265a08ac4990b920b840d881170a3a15844bb8fbb1b65043e2e987510d7a21ac5a9808a821b3e7c02240e78312300c418401180220c2c073410b8c2e01a2054c1eb022e05dc0ed8ece800f001c0544071800e01c2084c007066903d6003811481e3001c2c540ed800e073a074c0070525039e003896c81cb001c31040d9800e27b206bc00712c9034e0038e9081a3001c3a140b9800e0992053c0071df5026e00383888123001c7df4081800e1d2a036c007039101a600385f080c3001c2da40598032006c28d402180b2008405b801d0ba61d3434980610a2201b445f856500d101b62e9874d0d261d1c76980b700da085c46b406d8aca01b4439407789a20112030c0590a82016400e8021016e27f42e5874d0d26018429681d700ee22fc45e887511861bfc4554077816e27f42e587471da601dc7d2887680ef02dc4fe85cb0e9a1a4c03b80b713fa172c3a38ed30426159446b406180b200841c7801d016e27f42e5874d0d261d1c37b8ed30156018424385a5016a01de452806d9152228c37f889080d3007445f8f5900ed01863a686930e8e3b4c05b8069119a018446f8a8480c31d3434987471da602dc0fb82ef042614d4452402180b201842a085c901ba00ec1a7808100420ed426b8e771dd239542cb80f100da043c38d82dd040a001420288990e12155a036c6d7093a26a2010c00700b20004030800f007608bc0eb86170a8227f411e8e8500420ec47528ae91a76054c0ab81a88043016401d8061001e15044fe822f03ae008411e8f9105fe0c9401d805900c21724007854113fa08bc0eb823d0a56020413e82ff064e01b42cb80dd11c6057a036c05901020004787800700b21724030800f045e2acc01d80210a82075c30b89fd00d90206003803b0c2e0164030800f0a8227f42e480b301620a445c7859b09be03ac11781d715662ba4010806d80da071c1548e85060a12740404021800e133c742802080db00ec0b88f491a7608f2030c01d00b315b4004c0590012234a02cd045017201642b6809080b301642b6893f005a15b44a785cd0e9e1adc3a28e5d0612234c03087150089018600385db09a22c4202cc56d005a253c05c856d11a6252c14b85cd0e8e1d1472e84ad000e18bc2de8619061200344d688e9008a321c404831920b6156c25b405782be037202ac39701b90116413801d145e24e201bc01d01f2026c1da8e7702221b12006c007001900ce01f827b0e421e22018cfd3051a01b4273402785c62d642b08b6280232ad4004856d11a50026159803a800f001c00480e707e2193c0038075007e056401385ed04ba16e403040098012009c2f2859a80130044003800902b200cc0048007004e16e42f685b70b7609ec681825d144600c401b40338012001c0088159000e17ac13d89a70ad500c600385bb029a045a004c00900230fcc00340098b1a339c67780dd00120f646724009800e17ac2dc85bb008a0ef41e18387007e10ea003c0330b76) (ReplayFast.packedGroup 6 0x342a2854b0c2609ec0f5862d1ad20a3473e402189520032008c00d094222e42a7801100a222cc0108023004a00cc03b810a804b001c4618009116a00342a784a11172015478d86f70e1e15a45d2888f03221a22011c00d0042152c0f884a90a9e004c4b880190046010c2b4895c804707ac00481171a9e076c6ab402183f6003200fcd4f00a63722008c875001a128445c8011001a175c01180a4802300342a5800703e2153c02184a11172175c2a28021004635b46b780110b1a2a7c54c8d710bea023c00f8d6680470034254854f0012088c636908504f62a9c311814f1f82019422f4011801a04a42eb854b0952153c25080091ada165c0118d69081e004439d8d4f085e11ec21887210ed606543634023801a12a42a784a1001203bc02a847b08e21f340ca80c2804300342a285d70a9607c42a780430012051c0488d6d0b2e16345a8808f0e762a6454080551ad100762a7800c8033175c00640179ace37e41088e24802326bc006400f91ea01f4416400d812e007404c40098012126c04b4009893a002424d8499001a125c73b8541001e348477382dd014a149403080ff012204340958005017e2a4c05b821f00c60144016400f801a12542f0849d0a8239dc24b849909360024048800f01622a4c7e68102801f17bc2f082dd003a04ac00b8025014601cc55981030b2e1094072885d03d9003624e800d009a0074826400d8012003424e80f71a421ca434680bd1352044c1dd83030b6614b2006c00f00121ef40068013026e126424d83bb092e044402382dd06161ca40568597004e01ea007c009047603dc58684930a590036004849b001a04ec16e400d893600341da8009047603dc1dd8b0d003a419c3de8541001e131409b8113024600641a2803f002236a47b68c350056008200cc61706e500461a280ab007e26e2007c009047603dc00683ab077600a458684910b620734007868d137a04e473d859516a202aa007c5b1024603ea006c00901ee12740068ce305510036004823b01ee12441aa8061161a011c24e868d017a284c28a82091eee043405f8513056e126424b849b00d210f45498617009d0026004854b093a01040048049017200341d983b507563b9c24b8011001e00cc7ec831d0072100a008c0070106021405780bb0a8200d401b801101c628c4240808b00a2010c01e400f88b60022006c049001e00343b18494801b00242a6849700120eec00c80410092185c0358023001a011c0078494804701243aa800f89ae00ea006c019017200341188023057a165c00780431a820082011c023007500f60068d7b1ac615c401e402788c2008c0134041801201fc24b849d010e010403880b503620eec1708de91aa201746f54087810e002203fc00900fe021e73b80490075009e0168051004d01fe0938faa80f738ec6b6805d1c7d01c62a6800880d704945de816b035208b2004c49b022a0022031c0631c8501966d88e2b047e3802031ce450972377a02fc3d901b901761ed80dc80a70f7406e404587be0372021c06301b900e625a84108067176c0224031836603f2015c08902d9006e2f7801a8047135c72a401f84da03b200dc5e7034900562548622800f007c003802b003632e42a588a111a6033c4a44007806200ac00d8007004606f400a8cb90a3a15442b380330ad2283402189e6806715a44eb403180360412015c0310036001c01181bd002a152c4b340238bb232e400f854b0036001c7f5833d2082017407c858d0a9e00542eb8023095203740f58ee71e7a05da011c5d701ba07ac79e809305b212a403a8073018a00ac6fd8dff1bb2380c4758d9c803f3fac65c801b003e1b6c035401f80362ca4003401b8ee6006c2ec904101e2005455a830a8037028400d854f012d006e2ec8feb01a23fac30586010b1a006c03280dd0bde00540508cb9000217642d9897d00b200e4163801f05722d84040892b00f5007e26c80a307d6126c35d802c8037182c00d86050c02130c1c580e8803732e4043884301422a5468980530852006c06e8551095201cc03d401580be001c019801d0c1600540118ec1067a037c2a78329003d008e02f8007002a1634011887a802b182c302805f000e036400a8843067600cc183801d067a037c0618b010a9e036c06e83bd055e01ea02fc01d00be035c2a78ab50ee60074000860b0bb2012400985591756325c123801f09b201c43008cc30ee9017e00e894b002a032a02ec1710202043a019c01d060e325a003c007031e0322003c0c90936210c064823b0066027c2eb854f021201742a585d900be001c2c7808d00fe0b9c1998f210e6210dc04a809b078502362ec80c90a9e0424003823b0066027c06e85d70a9606b403d86a50152026c3678309011900ce064810501a6002c2a581eb077a03742eb84a9022e03340ed803281a70464064854b020a0ef465c88a10212000426c80d303d6175c5a883c50952046e08b80791b8d046611d86b0821f3ad40304109819219fc3ba85d902120542082c54f019332e430580c91fc61b6c76040c9813203f416d8cb90192001204cc0990019003e2b2800e8133159401040018942003400080d680a3119406e4023860e007464b81bd1ece15e40e280f900520264028843880170c24011800b0239040e06e82dd091e057a06dc0db049903f6011809681bf)) (q (ReplayFast.packedGroup 5 0x29402b8d570b2e3cf400980a709b5003600581270046000c010801d00120fa438e873b1a9e355c0ed802107d2353c0048023003a1cec6ab909f02f20294009800d0b8a00942fd400380420074004805b0056010c001801f00a6008c02b873b210637f4106806700520012001c00b0056049c001805b00420024011858d0b2e003c5f481eb00da004c2318c35007e0042007c00300b60074004800b16a2003c166805d00c2005c02c8080802f005c013402b8042002401b401b8042002c0948034802f35a41088e268023009441a803d1b65002e0048023004200740168001006e001c005883504b600bc0fb800500821b6c7b68f65002d002e01b81170022006c01c800b0056208201bc117004a01e401b8db28083340c72b81c31002027412b845e805f0ba412d8315005d00fe00280c7011e14c4692400f842a38a2005c00b001d00be005802e807b002c803403b8016012a01cc00b106500de0058884801b2eac006403580163ee2019c611001900a6009886c803f00342a7800d0952002c006801f094206c200fc00d094200346f780090052372c00f882d006600dc71d4033801a00242a5800b003e2074410873b1066077c70040298012045a00fc029003e35b2014c00d094a003409682231b6200a46f78cf118da3b9c13d8075210a372c71d8e01016638ac77f81470c8e0acc71f8e451f12307c1be845107aa082c29780ed000900a60968001004b002c0d8401f801604b400f8def000206c200fc00d00b604bc6e58155094a01ea00ac013030d0046006800b09421222005c00d0bae003400580110042002408b854f0062353c00a80431101005600686130a9e002c00880210012045c016881d10c6007c0998015060a03cc070884e80170034004802100f200442a78023005215a444d83091872002c0198165014a1cec0c480e500ad008e2a5800c802300342a78010803700c40124011801a006c0108009002200d4083854b005201542b4881f061200cc39d8022806f01540df4035801a184c0108009022e00b40188d4f003e04cc00a830501e608ac002820f1db5007e0048021022e007c018cee70c46371c6e5805f1b91006e006854f001a152c00d8021001201e408b81eb0f11006e006854b0042002408b807918320c2461c800b051a05946478bb30062353c0c4801b1d1a03940738dcb0e76011408d4033833e00b62a2800c805701540e94029801a00242548cbe802b003400a84a909fe03ac0374015801a001c2a58c39002a07ac2cb80ad005230dc5a84029801a152c61c81eb001212a408b80790f11005600a800c804f37f46fd805d1aad00960218d4e8047) (q (ReplayFast.packedGroup 2 0x35946a8845301aa35bc07a817d186a07fc4b58004801300340118003003a002400780111ad2015c6ab83c50b2e2d4461a85211e790046010801d002a008400e8c6d0062008c0048021197e15a422f400f801a00cc0018021003a002400786231a06421463681ad09b6166c01880c1013a117a007c023003a) (ReplayFast.packedGroup 1 0x640038001005a003400580230006008400e800903ae09ec0f5803b10d235ac6b48057002616342cb801b1ae2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35336 : (runProg 6 (evenMask 217) (s35336,get4 s35336 0) p35336).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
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
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h14 h23 h28 h30 h54 h64 h75 h78 h84 h90 h107 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u43 := (R u107 Z2189 107)
  have u105 := (R u108 (R u107 (R u75 Z2219 75) 107) 108)
  have u111 := (R u108 (R u107 (R u75 Z2222 75) 107) 108)
  have u99 := (R u108 (R u107 (R u75 Z2224 75) 107) 108)
  have u123 := (R u108 (R u107 (R u75 Z2225 75) 107) 108)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s35336 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4624,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z964 u67 67) u84 84),Z5256,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1894,(R Z6090 u111 111),Z1894,Z1894⟩,⟨(R (R Z3258 u111 111) u123 123),(R Z7526 u28 28),(R (R Z3258 u111 111) u123 123),(R (R Z3258 u111 111) u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1206 u23 23) u56 56),(R Z5377 u90 90),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨Z2078,Z6382,Z2078,Z2078⟩,Z3522⟩,⟨⟨(R u65 Z430 65),(R (R Z4989 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1498,Z5571,Z1498,Z1498⟩,⟨Z2500,(R Z6576 u99 99),Z2500,Z2500⟩,Z3735⟩,⟨⟨(R u7 Z720 7),(R (R Z5078 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R Z5828 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 Z2859 120),Z6887,(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R Z4065 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4735 u14 14) u78 78) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1046 u23 23),Z5276,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z1946 u46 46),Z6152,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z3321,Z7606,Z3321,Z3321⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4931 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u121 Z1276 121),(R Z5410 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6428,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3575⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R (R Z5010 u14 14) u78 78),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨(R Z1579 u23 23),(R Z5649 u117 117),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u54 Z2579 54),(R Z6636 u99 99),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3787⟩,⟨⟨Z783,(R Z5127 u84 84),Z783,Z783⟩,⟨Z1736,(R Z5871 u117 117),Z1736,Z1736⟩,⟨(R u57 Z2941 57),Z6965,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4104 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4762 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u54 Z1089 54),(R Z5315 u90 90),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1977,Z6294,Z1977,Z1977⟩,⟨Z3359,(R (R Z7753 u28 28) u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1369,(R Z5460 u117 117),Z1369,Z1369⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6484 u111 111),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3614⟩,⟨⟨(R u75 Z578 75),(R (R Z5037 u14 14) u78 78),(R u75 Z578 75),(R u75 Z578 75)⟩,⟨Z1598,Z5725,Z1598,Z1598⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6717,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3839⟩,⟨⟨(R u1 Z823 1),(R Z5170 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,Z5996,Z1761,Z1761⟩,⟨(R u57 Z3022 57),Z7107,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4216⟩⟩,⟨⟨⟨Z158,Z4857,Z158,Z158⟩,⟨(R u71 Z1161 71),(R (R Z5348 u90 90) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,(R Z6340 u111 111),Z2030,Z2030⟩,Z3446⟩,⟨⟨(R u71 Z364 71),(R (R Z4968 u14 14) u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5519,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2415,(R Z6534 u28 28),Z2415,Z2415⟩,Z3661⟩,⟨⟨(R Z620 u14 14),(R Z5059 u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1640,(R Z5748 u117 117),Z1640,Z1640⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6818,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z3884⟩,⟨⟨Z882,(R (R Z5204 u90 90) u117 117),Z882,Z882⟩,⟨(R (R Z1844 u44 44) u52 52),Z6044,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u126 Z3198 126),(R Z7401 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4645,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z969 u67 67),Z5261,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1902,Z6108,Z1902,Z1902⟩,⟨(R u126 Z3291 126),Z7541,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z247,(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),Z247,Z247⟩,⟨(R u120 Z1217 120),(R (R Z5393 u90 90) u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6398,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3546⟩,⟨⟨Z460,(R (R Z4994 u14 14) u78 78),Z460,Z460⟩,⟨(R u126 Z1541 126),Z5580,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2512 57),(R Z6592 u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3755⟩,⟨⟨(R u71 Z739 71),(R (R Z5087 u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),(R Z5834 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2877 u117 117),(R Z6891 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R (R Z4072 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4739 u14 14) u78 78),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1054,(R Z5288 u117 117),Z1054,Z1054⟩,⟨Z1955,Z6240,Z1955,Z1955⟩,⟨Z3326,(R (R Z7690 u28 28) u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z4936 u14 14) u78 78),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R Z1282 u90 90),(R Z5417 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6440 u111 111),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3589⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R (R Z5015 u14 14) u78 78),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨Z1583,Z5670,Z1583,Z1583⟩,⟨Z2596,(R Z6652 u99 99),Z2596,Z2596⟩,Z3806⟩,⟨⟨Z803,(R Z5137 u84 84),Z803,Z803⟩,⟨Z1744,Z5970,Z1744,Z1744⟩,⟨(R u121 Z2950 121),(R Z6992 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4115 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4792 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,(R (R Z5323 u90 90) u117 117),Z1107,Z1107⟩,⟨(R u7 Z1987 7),Z6304,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3380,Z7771,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4954 u14 14) u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u75 Z1375 75),Z5481,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R Z2346 u105 105),Z6498,(R Z2346 u105 105),(R Z2346 u105 105)⟩,Z3619⟩,⟨⟨(R u108 (R u75 Z582 75) 108),(R (R Z5042 u14 14) u78 78),(R u108 (R u75 Z582 75) 108),(R u108 (R u75 Z582 75) 108)⟩,⟨Z1603,Z5730,Z1603,Z1603⟩,⟨(R u116 Z2700 116),Z6734,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3860⟩,⟨⟨(R u65 Z847 65),(R Z5178 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1766,(R Z6004 u99 99),Z1766,Z1766⟩,⟨Z3071,(R (R Z7130 u28 28) u99 99),Z3071,Z3071⟩,(R Z4256 u90 90)⟩⟩,⟨⟨⟨Z164,Z4882,Z164,Z164⟩,⟨(R u71 Z1169 71),(R (R Z5359 u90 90) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2053 u56 56),Z6356,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3472⟩,⟨⟨(R u71 Z368 71),(R (R Z4973 u14 14) u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5531,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2426 u43 43),(R (R Z6544 u28 28) u99 99),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3672⟩,⟨⟨Z638,(R Z5063 u84 84),Z638,Z638⟩,⟨Z1646,Z5767,Z1646,Z1646⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6840 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R (R Z3975 u14 14) u78 78)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5212,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u108 Z1859 108),Z6052,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 Z3203 126),(R Z7445 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4679 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z982,Z5266,Z982,Z982⟩,⟨(R Z1922 u117 117),Z6120,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7578 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4922 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u120 Z1228 120),(R Z5398 u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 Z2175 108),(R Z6410 u28 28),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3563⟩,⟨⟨Z481,(R (R Z5000 u14 14) u78 78),Z481,Z481⟩,⟨Z1556,Z5601,Z1556,Z1556⟩,⟨(R u121 Z2535 121),Z6610,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3760⟩,⟨⟨Z758,(R Z5107 u84 84),Z758,Z758⟩,⟨Z1714,Z5845,Z1714,Z1714⟩,⟨(R u120 Z2914 120),Z6895,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R (R Z4084 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4744 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1074 u117 117),(R Z5299 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1963,(R Z6256 u28 28),Z1963,Z1963⟩,⟨Z3337,(R Z7735 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5429,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2284 108),(R Z6454 u28 28),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3595⟩,⟨⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R (R Z5020 u14 14) u78 78),(R (R (R Z569 u11 11) u28 28) u44 44),(R (R (R Z569 u11 11) u28 28) u44 44)⟩,⟨Z1588,Z5701,Z1588,Z1588⟩,⟨Z2632,(R Z6664 u111 111),Z2632,Z2632⟩,Z3821⟩,⟨⟨(R Z807 u78 78),(R Z5146 u84 84),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1751,Z5978,Z1751,Z1751⟩,⟨(R u121 Z2960 121),(R Z6996 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4818,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1116,(R Z5334 u90 90),Z1116,Z1116⟩,⟨(R u7 Z1995 7),Z6316,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3386,(R Z7816 u111 111),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4959 u14 14) u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1389 u123 123),(R Z5495 u117 117),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u126 Z2382 126),(R Z6506 u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3635⟩,⟨⟨(R u108 Z588 108),(R (R (R Z5047 u14 14) u78 78) u117 117),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1614,(R Z5734 u117 117),Z1614,Z1614⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6783 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3864⟩,⟨⟨(R u65 Z854 65),(R (R Z5189 u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1789 u43 43),(R Z6018 u111 111),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R (R (R Z3095 u28 28) u44 44) u52 52) u58 58),Z7146,(R (R (R (R Z3095 u28 28) u44 44) u52 52) u58 58),(R (R (R (R Z3095 u28 28) u44 44) u52 52) u58 58)⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4900 u117 117),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1175 71),(R Z5366 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2059 120),(R Z6364 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3501⟩,⟨⟨Z387,(R (R Z4978 u14 14) u78 78),Z387,Z387⟩,⟨Z1476,(R Z5538 u117 117),Z1476,Z1476⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6552 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3691⟩,⟨⟨(R Z647 u78 78),(R Z5068 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1654,(R Z5785 u117 117),Z1654,Z1654⟩,⟨Z2836,(R Z6847 u28 28),Z2836,Z2836⟩,(R (R Z4055 u14 14) u78 78)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5224,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u116 Z1863 116),Z6068,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R Z7450 u28 28) u111 111),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,Z4467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4719 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5271,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1928,(R Z6132 u28 28),Z1928,Z1928⟩,⟨(R u126 Z3306 126),(R Z7591 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z292,(R (R Z4926 u14 14) u78 78),Z292,Z292⟩,⟨(R u57 Z1242 57),(R Z5403 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6418,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3569⟩,⟨⟨(R Z490 u90 90),(R (R Z5005 u14 14) u78 78),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1566,(R Z5613 u117 117),Z1566,Z1566⟩,⟨(R u121 Z2548 121),Z6626,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3775⟩,⟨⟨Z778,(R Z5113 u84 84),Z778,Z778⟩,⟨Z1727,Z5852,Z1727,Z1727⟩,⟨(R u120 Z2924 120),Z6926,(R u120 Z2924 120),(R u120 Z2924 120)⟩,(R (R Z4095 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4749 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,Z5306,Z1079,Z1079⟩,⟨(R Z1973 u118 118),Z6272,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3352,(R Z7742 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1363 u28 28),Z5441,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,Z6464,Z2310,Z2310⟩,Z3609⟩,⟨⟨(R u75 Z574 75),(R (R (R Z5032 u14 14) u78 78) u117 117),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1592,Z5712,Z1592,Z1592⟩,⟨(R u116 Z2640 116),(R Z6680 u111 111),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3830⟩,⟨⟨Z811,(R Z5156 u84 84),Z811,Z811⟩,⟨Z1757,Z5988,Z1757,Z1757⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7084,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4834 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u118 118),(R Z5341 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2007 71),(R Z6324 u99 99),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3437⟩,⟨⟨(R u7 Z344 7),(R (R Z4964 u14 14) u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1439,Z5508,Z1439,Z1439⟩,⟨(R Z2396 u78 78),Z6516,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3647⟩,⟨⟨(R u108 Z592 108),(R (R (R Z5053 u14 14) u78 78) u117 117),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1635,Z5742,Z1635,Z1635⟩,⟨(R u54 Z2729 54),Z6798,(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z3880⟩,⟨⟨Z875,(R Z5198 u90 90),Z875,Z875⟩,⟨Z1819,Z6030,Z1819,Z1819⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7310 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1194,(R Z5371 u90 90),Z1194,Z1194⟩,⟨Z2071,(R Z6374 u99 99),Z2071,Z2071⟩,Z3512⟩,⟨⟨(R u65 Z418 65),(R (R Z4984 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1490,Z5561,Z1490,Z1490⟩,⟨(R u108 Z2493 108),(R Z6568 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3710⟩,⟨⟨(R u7 Z707 7),(R (R Z5073 u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1658,(R Z5819 u117 117),Z1658,Z1658⟩,⟨(R (R Z2849 u23 23) u56 56),(R Z6875 u111 111),(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩,(R (R (R Z4060 u14 14) u78 78) u90 90)⟩,⟨⟨(R Z938 u23 23),Z5234,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1882,(R Z6076 u99 99),Z1882,Z1882⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7522 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4540 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4627,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z5257,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1897,(R Z6092 u111 111),Z1897,Z1897⟩,⟨(R Z3259 u123 123),(R (R Z7528 u28 28) u111 111),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4913 u14 14) u78 78) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1207 u23 23) u56 56),(R (R Z5378 u90 90) u117 117),(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨(R u57 Z2089 57),Z6384,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3524⟩,⟨⟨Z440,(R (R Z4990 u14 14) u78 78),Z440,Z440⟩,⟨Z1499,(R Z5573 u117 117),Z1499,Z1499⟩,⟨(R Z2504 u111 111),Z6580,(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3737⟩,⟨⟨(R u7 Z725 7),(R (R Z5081 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1674 1),Z5830,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u120 Z2860 120),Z6888,(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R (R Z4067 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4736 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1047 u23 23),Z5285,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1951,(R Z6160 u111 111),Z1951,Z1951⟩,⟨Z3322,(R Z7633 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4932 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u121 Z1277 121),(R Z5411 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6430,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3577⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R (R Z5011 u14 14) u78 78),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨Z1580,Z5652,Z1580,Z1580⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z6642 u99 99) u111 111),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3789⟩,⟨⟨Z790,(R Z5128 u84 84),Z790,Z790⟩,⟨Z1738,Z5956,Z1738,Z1738⟩,⟨(R u57 Z2945 57),(R Z6972 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4105 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4764 u84 84) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,(R Z5319 u90 90),Z1103,Z1103⟩,⟨(R u7 Z1981 7),Z6296,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3372,(R Z7754 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u75 Z1370 75),Z5462,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2330,Z6492,Z2330,Z2330⟩,Z3615⟩,⟨⟨(R u108 (R u75 Z579 75) 108),(R (R (R Z5038 u14 14) u78 78) u117 117),(R u108 (R u75 Z579 75) 108),(R u108 (R u75 Z579 75) 108)⟩,⟨Z1600,Z5726,Z1600,Z1600⟩,⟨(R u116 Z2694 116),Z6719,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3854⟩,⟨⟨(R u65 Z840 65),(R Z5171 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,Z5998,Z1762,Z1762⟩,⟨(R u57 Z3029 57),(R Z7118 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4231⟩⟩,⟨⟨⟨Z161,Z4863,Z161,Z161⟩,⟨(R u71 Z1163 71),(R Z5351 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2035,Z6348,Z2035,Z2035⟩,Z3447⟩,⟨⟨(R u71 Z365 71),(R (R Z4969 u14 14) u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1447,Z5520,Z1447,Z1447⟩,⟨Z2417,(R Z6536 u28 28),Z2417,Z2417⟩,Z3663⟩,⟨⟨(R Z621 u14 14),(R Z5060 u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1642,(R Z5749 u117 117),Z1642,Z1642⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6824,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z3885⟩,⟨⟨Z887,(R Z5206 u90 90),Z887,Z887⟩,⟨(R u108 Z1855 108),Z6046,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u126 Z3199 126),Z7403,(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4393⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4648,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z971,Z5262,Z971,Z971⟩,⟨Z1919,Z6112,Z1919,Z1919⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7543 u111 111),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z268 u14 14),(R (R (R Z4919 u14 14) u78 78) u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1222,(R Z5395 u90 90),Z1222,Z1222⟩,⟨(R (R Z2161 u46 46) u58 58),Z6400,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3547⟩,⟨⟨(R Z461 u14 14),(R (R Z4996 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5582 u117 117),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u57 Z2518 57),Z6600,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3756⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z5096 u84 84),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u65 Z1704 65),Z5837,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6892,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,(R (R Z4079 u14 14) u78 78)⟩⟩,⟨⟨⟨Z35,(R (R Z4740 u14 14) u78 78),Z35,Z35⟩,⟨Z1070,Z5292,Z1070,Z1070⟩,⟨Z1957,Z6244,Z1957,Z1957⟩,⟨Z3328,(R Z7692 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4937 u14 14) u78 78) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5423,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2279 108),Z6446,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3591⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R (R Z5016 u14 14) u78 78),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1584,Z5685,Z1584,Z1584⟩,⟨(R u116 Z2602 116),Z6654,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3808⟩,⟨⟨Z804,(R Z5138 u84 84),Z804,Z804⟩,⟨Z1746,Z5972,Z1746,Z1746⟩,⟨(R u121 Z2951 121),(R Z6993 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4116 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4793 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R Z5326 u90 90),Z1108,Z1108⟩,⟨(R u7 Z1990 7),Z6308,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3382,(R Z7777 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4955 u14 14) u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u75 Z1379 75),Z5487,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R (R Z2347 u105 105) u111 111),Z6500,(R (R Z2347 u105 105) u111 111),(R (R Z2347 u105 105) u111 111)⟩,Z3620⟩,⟨⟨Z583,(R (R (R Z5043 u14 14) u78 78) u117 117),Z583,Z583⟩,⟨Z1604,Z5731,Z1604,Z1604⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6735,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3861⟩,⟨⟨(R u65 Z849 65),(R Z5181 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1771,Z6008,Z1771,Z1771⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7132 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨Z166,(R Z4890 u117 117),Z166,Z166⟩,⟨(R u71 Z1171 71),(R Z5361 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2054 u56 56),Z6358,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3489⟩,⟨⟨(R u71 Z369 71),(R (R Z4974 u14 14) u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5532,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2427 u43 43),(R Z6546 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3680⟩,⟨⟨Z641,(R Z5065 u84 84),Z641,Z641⟩,⟨Z1649,(R Z5770 u117 117),Z1649,Z1649⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z6841 u28 28) u99 99),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R (R Z3976 u14 14) u78 78)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5216,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 Z1860 116),Z6056,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z3205 126),(R (R Z7446 u28 28) u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z5267,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1923 u117 117),Z6124,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z3303 126),(R Z7588 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z285,(R (R Z4923 u14 14) u78 78),Z285,Z285⟩,⟨(R Z1229 u84 84),(R (R Z5399 u90 90) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 Z2177 108),(R Z6412 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3564⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5001 u14 14) u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1557,(R Z5604 u117 117),Z1557,Z1557⟩,⟨(R u121 Z2541 121),Z6612,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3762⟩,⟨⟨Z768,(R Z5109 u84 84),Z768,Z768⟩,⟨Z1723,Z5846,Z1723,Z1723⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6896,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,(R (R Z4089 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4745 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1075 u117 117),Z5301,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1965,Z6260,Z1965,Z1965⟩,⟨Z3339,(R Z7736 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4941 u14 14) u78 78) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1341,Z5435,Z1341,Z1341⟩,⟨(R u108 Z2294 108),(R Z6456 u28 28),(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3596⟩,⟨⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R (R Z5029 u14 14) u78 78),(R (R (R Z571 u11 11) u28 28) u44 44),(R (R (R Z571 u11 11) u28 28) u44 44)⟩,⟨Z1589,(R Z5703 u117 117),Z1589,Z1589⟩,⟨(R Z2634 u52 52),Z6670,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3823⟩,⟨⟨(R Z808 u78 78),(R Z5151 u84 84),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1752,Z5980,Z1752,Z1752⟩,⟨(R u121 Z2962 121),(R Z7072 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨Z87,(R Z4822 u117 117),Z87,Z87⟩,⟨Z1119,(R Z5335 u90 90),Z1119,Z1119⟩,⟨(R u7 Z1996 7),Z6318,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3388,(R Z7822 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4960 u14 14) u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1426,Z5502,Z1426,Z1426⟩,⟨(R u126 Z2386 126),(R Z6508 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3642⟩,⟨⟨Z589,(R (R Z5049 u14 14) u78 78),Z589,Z589⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5736,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2722 54),Z6794,(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z3866⟩,⟨⟨(R u65 Z856 65),(R Z5193 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1790 u43 43),(R Z6020 u111 111),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7147,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R (R Z4904 u14 14) u78 78) u84 84),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1177,(R Z5367 u90 90),Z1177,Z1177⟩,⟨(R u120 Z2064 120),Z6366,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3503⟩,⟨⟨(R u1 Z392 1),(R (R Z4980 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1481,Z5540,Z1481,Z1481⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6558 u28 28) u111 111),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3694⟩,⟨⟨(R Z650 u78 78),(R (R Z5069 u84 84) u117 117),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1655,Z5788,Z1655,Z1655⟩,⟨Z2837,Z6848,Z2837,Z2837⟩,(R (R Z4056 u14 14) u78 78)⟩,⟨⟨Z917,Z5227,Z917,Z917⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6070,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z3211,(R Z7491 u28 28),Z3211,Z3211⟩,Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4732,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z5272,Z1023,Z1023⟩,⟨Z1931,Z6136,Z1931,Z1931⟩,⟨Z3317,(R Z7592 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4927 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u57 Z1244 57),(R (R Z5404 u90 90) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6420,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3570⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5006 u14 14) u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1574 u23 23),Z5625,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R Z2556 u117 117),Z6628,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3780⟩,⟨⟨(R Z779 u14 14),(R Z5114 u84 84),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1729,(R Z5858 u117 117),Z1729,Z1729⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z6936 u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,(R (R Z4097 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4750 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u54 Z1080 54),(R Z5308 u117 117),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z1974 u118 118),Z6276,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3353,(R Z7743 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1364 u11 11) u28 28),Z5452,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6468 u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3610⟩,⟨⟨(R u75 Z575 75),(R (R Z5034 u14 14) u78 78),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1594,(R Z5713 u117 117),Z1594,Z1594⟩,⟨(R u116 Z2643 116),Z6688,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3833⟩,⟨⟨(R u1 Z814 1),(R Z5166 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,(R Z5990 u28 28),Z1758,Z1758⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7085 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4197⟩⟩,⟨⟨⟨Z141,Z4841,Z141,Z141⟩,⟨(R Z1127 u118 118),(R Z5344 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2013 71),Z6328,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3439⟩,⟨⟨(R u71 Z361 71),(R (R Z4965 u14 14) u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5513,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2403,(R Z6522 u111 111),Z2403,Z2403⟩,Z3649⟩,⟨⟨Z599,(R (R Z5056 u14 14) u78 78),Z599,Z599⟩,⟨Z1637,(R Z5743 u117 117),Z1637,Z1637⟩,⟨Z2732,(R Z6799 u99 99),Z2732,Z2732⟩,Z3881⟩,⟨⟨Z877,(R Z5201 u90 90),Z877,Z877⟩,⟨Z1822,Z6032,Z1822,Z1822⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7322 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4339⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1199,(R Z5372 u90 90),Z1199,Z1199⟩,⟨(R u120 Z2072 120),(R Z6376 u99 99),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3517⟩,⟨⟨(R u65 Z421 65),(R (R Z4985 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1495,(R Z5562 u117 117),Z1495,Z1495⟩,⟨Z2495,Z6570,Z2495,Z2495⟩,Z3713⟩,⟨⟨(R u7 Z713 7),(R (R Z5075 u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,Z5822,Z1659,Z1659⟩,⟨(R (R Z2850 u23 23) u56 56),Z6877,(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,(R (R Z4061 u14 14) u78 78)⟩,⟨⟨(R Z940 u23 23),Z5241,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1885,Z6080,Z1885,Z1885⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7523 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4633 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z5258,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1898,Z6098,Z1898,Z1898⟩,⟨(R (R Z3260 u111 111) u123 123),(R Z7530 u28 28),(R (R Z3260 u111 111) u123 123),(R (R Z3260 u111 111) u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1210,(R Z5381 u90 90),Z1210,Z1210⟩,⟨Z2136,(R Z6390 u111 111),Z2136,Z2136⟩,Z3525⟩,⟨⟨Z450,(R (R Z4991 u14 14) u78 78),Z450,Z450⟩,⟨(R u126 Z1530 126),Z5576,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2507,Z6582,Z2507,Z2507⟩,Z3739⟩,⟨⟨(R u71 Z733 71),(R (R Z5082 u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1675 1),Z5831,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2868,Z6889,Z2868,Z2868⟩,(R (R Z4068 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4737 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1049 u23 23),Z5286,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1952,Z6168,Z1952,Z1952⟩,⟨Z3323,(R Z7688 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4933 u14 14) u78 78) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1279 121),(R (R Z5413 u90 90) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6432,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3578⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R (R Z5013 u14 14) u78 78),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨Z1581,(R Z5659 u117 117),Z1581,Z1581⟩,⟨(R u116 Z2589 116),(R (R Z6644 u99 99) u111 111),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3803⟩,⟨⟨Z794,(R Z5130 u84 84),Z794,Z794⟩,⟨Z1739,Z5960,Z1739,Z1739⟩,⟨(R u57 Z2947 57),Z6976,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4107 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4768 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1104,(R Z5320 u90 90),Z1104,Z1104⟩,⟨(R u7 Z1984 7),Z6298,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3373,(R (R Z7760 u28 28) u111 111),Z3373,Z3373⟩⟩,⟨⟨Z334,(R (R Z4952 u14 14) u78 78),Z334,Z334⟩,⟨Z1372,Z5468,Z1372,Z1372⟩,⟨(R (R Z2342 u105 105) u111 111),(R Z6494 u28 28),(R (R Z2342 u105 105) u111 111),(R (R Z2342 u105 105) u111 111)⟩,Z3616⟩,⟨⟨(R u75 Z580 75),(R (R Z5040 u14 14) u78 78),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1601,Z5727,Z1601,Z1601⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6720,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3858⟩,⟨⟨(R u65 Z843 65),(R Z5172 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,Z6000,Z1763,Z1763⟩,⟨(R u57 Z3031 57),(R Z7128 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨Z162,Z4867,Z162,Z162⟩,⟨(R u71 Z1165 71),(R Z5352 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,Z6352,Z2041,Z2041⟩,Z3469⟩,⟨⟨(R u71 Z366 71),(R (R Z4971 u14 14) u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1461,Z5524,Z1461,Z1461⟩,⟨(R Z2423 u43 43),(R Z6538 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3668⟩,⟨⟨(R Z623 u14 14),(R Z5061 u84 84),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1643,Z5752,Z1643,Z1643⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6829 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z3886⟩,⟨⟨Z897,(R Z5207 u90 90),Z897,Z897⟩,⟨Z1857,Z6048,Z1857,Z1857⟩,⟨(R u126 Z3200 126),(R Z7413 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4651,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,Z5263,Z973,Z973⟩,⟨(R Z1920 u117 117),Z6114,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z3293 126),(R Z7547 u99 99),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z269 u14 14),(R (R (R Z4920 u14 14) u78 78) u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u120 Z1223 120),(R Z5396 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6404,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3548⟩,⟨⟨(R Z462 u14 14),(R (R Z4997 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1553,(R Z5583 u117 117),Z1553,Z1553⟩,⟨(R u57 Z2521 57),(R Z6602 u99 99),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3757⟩,⟨⟨(R u71 Z745 71),(R (R Z5098 u84 84) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1706 u99 99) u105 105),(R Z5839 u117 117),(R (R Z1706 u99 99) u105 105),(R (R Z1706 u99 99) u105 105)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6893,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R (R Z4081 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4741 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1072 u117 117),(R Z5294 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1959,Z6248,Z1959,Z1959⟩,⟨Z3333,(R Z7696 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R (R Z4938 u14 14) u78 78) u90 90),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5425,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2281 108),Z6448,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3593⟩,⟨⟨Z546,(R (R (R Z5017 u14 14) u78 78) u117 117),Z546,Z546⟩,⟨Z1585,Z5686,Z1585,Z1585⟩,⟨(R Z2611 u118 118),Z6656,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3813⟩,⟨⟨(R Z805 u78 78),(R Z5142 u84 84),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1749,Z5974,Z1749,Z1749⟩,⟨(R u121 Z2953 121),(R (R Z6994 u28 28) u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4119 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4795 u90 90) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1113,(R Z5328 u90 90),Z1113,Z1113⟩,⟨(R u7 Z1992 7),(R Z6310 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3384,(R Z7809 u111 111),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4956 u14 14) u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u75 Z1381 75),Z5492,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u126 Z2377 126),Z6502,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3632⟩,⟨⟨Z586,(R (R Z5045 u14 14) u78 78),Z586,Z586⟩,⟨Z1605,Z5732,Z1605,Z1605⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6737,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3862⟩,⟨⟨(R u65 Z851 65),(R Z5182 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u43 43),Z6010,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7134 u28 28) u111 111),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4896,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u71 Z1172 71),(R Z5363 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2055 u56 56),Z6360,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3498⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4975 u14 14) u78 78) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5534,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2454,(R Z6548 u28 28),Z2454,Z2454⟩,Z3689⟩,⟨⟨Z644,(R Z5066 u84 84),Z644,Z644⟩,⟨Z1650,Z5781,Z1650,Z1650⟩,⟨(R (R u54 Z2795 54) u56 56),(R Z6843 u28 28),(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩,(R Z3979 u84 84)⟩,⟨⟨(R Z913 u84 84),(R Z5218 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6060,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u126 Z3206 126),(R Z7447 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4707,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z5269,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1924,Z6128,Z1924,Z1924⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7589 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z286,(R (R Z4924 u14 14) u78 78),Z286,Z286⟩,⟨Z1235,(R Z5401 u90 90),Z1235,Z1235⟩,⟨(R Z2187 u105 105),Z6414,(R Z2187 u105 105),(R Z2187 u105 105)⟩,Z3566⟩,⟨⟨(R Z488 u78 78),(R (R Z5002 u14 14) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1560,Z5606,Z1560,Z1560⟩,⟨(R u121 Z2542 121),(R Z6618 u111 111),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3763⟩,⟨⟨Z775,(R Z5110 u84 84),Z775,Z775⟩,⟨Z1724,(R Z5848 u117 117),Z1724,Z1724⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6898 u111 111),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,(R (R Z4091 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4746 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,Z5302,Z1076,Z1076⟩,⟨Z1968,Z6264,Z1968,Z1968⟩,⟨Z3341,(R Z7740 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1352,Z5437,Z1352,Z1352⟩,⟨Z2295,Z6460,Z2295,Z2295⟩,Z3606⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5030 u14 14) u78 78),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1590,Z5709,Z1590,Z1590⟩,⟨(R Z2635 u52 52),Z6672,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3824⟩,⟨⟨Z809,(R Z5152 u84 84),Z809,Z809⟩,⟨Z1755,Z5984,Z1755,Z1755⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u123 123),Z7082,(R (R u121 (R Z2964 u105 105) 121) u123 123),(R (R u121 (R Z2964 u105 105) 121) u123 123)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4825,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5339 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1997 7),Z6320,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3390,(R (R Z7824 u99 99) u111 111),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4961 u14 14) u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1427,(R Z5504 u117 117),Z1427,Z1427⟩,⟨(R u126 Z2388 126),Z6512,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3644⟩,⟨⟨(R u108 Z590 108),(R (R Z5050 u14 14) u78 78),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5739 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2723 54),Z6795,(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z3868⟩,⟨⟨Z859,(R Z5195 u90 90),Z859,Z859⟩,⟨(R Z1791 u43 43),Z6026,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z3115 116),Z7158,(R u116 Z3115 116),(R u116 Z3115 116)⟩,(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨Z1182,(R Z5368 u90 90),Z1182,Z1182⟩,⟨(R u120 Z2068 120),Z6368,(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3505⟩,⟨⟨(R u1 Z395 1),(R (R Z4981 u14 14) u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1484,Z5559,Z1484,Z1484⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z6560 u28 28) u111 111),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3696⟩,⟨⟨Z651,(R Z5071 u84 84),Z651,Z651⟩,⟨Z1656,Z5817,Z1656,Z1656⟩,⟨Z2839,(R Z6849 u99 99),Z2839,Z2839⟩,(R (R (R Z4057 u14 14) u78 78) u90 90)⟩,⟨⟨Z921,Z5229,Z921,Z921⟩,⟨Z1871,Z6072,Z1871,Z1871⟩,⟨Z3231,(R Z7502 u28 28),Z3231,Z3231⟩,(R Z4500 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4733 u14 14) u78 78) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,(R Z5273 u117 117),Z1032,Z1032⟩,⟨(R u54 Z1936 54),Z6138,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z3318,(R (R Z7594 u28 28) u111 111),Z3318,Z3318⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4929 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u57 Z1248 57),(R Z5406 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6422 u99 99),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3572⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5007 u14 14) u78 78),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1577 u23 23),Z5631,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2560,(R Z6632 u99 99),Z2560,Z2560⟩,Z3784⟩,⟨⟨(R Z780 u14 14),(R Z5121 u84 84),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1734,(R Z5859 u117 117),Z1734,Z1734⟩,⟨(R u57 Z2939 57),(R Z6949 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4099 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4751 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,(R Z5309 u117 117),Z1082,Z1082⟩,⟨(R Z1975 u118 118),(R Z6284 u111 111),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3355,(R Z7747 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1365 u11 11) u28 28),Z5456,(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6472,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3611⟩,⟨⟨(R u108 (R u75 Z576 75) 108),(R (R Z5035 u14 14) u78 78),(R u108 (R u75 Z576 75) 108),(R u108 (R u75 Z576 75) 108)⟩,⟨Z1595,Z5715,Z1595,Z1595⟩,⟨(R u116 Z2646 116),(R Z6708 u111 111),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3835⟩,⟨⟨(R u1 Z817 1),(R Z5167 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1759,(R Z5992 u28 28),Z1759,Z1759⟩,⟨(R u57 Z3019 57),Z7096,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4200⟩⟩,⟨⟨⟨Z155,Z4842,Z155,Z155⟩,⟨(R Z1128 u118 118),(R Z5346 u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2019 71),Z6330,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3443⟩,⟨⟨(R u71 Z362 71),(R (R Z4966 u14 14) u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5514,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2404,(R Z6524 u111 111),Z2404,Z2404⟩,Z3651⟩,⟨⟨Z615,(R (R Z5057 u84 84) u90 90),Z615,Z615⟩,⟨Z1638,Z5745,Z1638,Z1638⟩,⟨Z2735,Z6801,Z2735,Z2735⟩,Z3882⟩,⟨⟨Z878,(R Z5202 u90 90),Z878,Z878⟩,⟨Z1825,Z6040,Z1825,Z1825⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7337,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4347⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1203 u23 23),(R Z5375 u90 90),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u120 Z2073 120),Z6378,(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3519⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R Z4986 u14 14) u78 78),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1496,Z5564,Z1496,Z1496⟩,⟨(R u108 Z2497 108),Z6572,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3715⟩,⟨⟨(R u7 Z714 7),(R (R Z5076 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R Z5824 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2856 120),Z6885,(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R Z4063 u14 14) u78 78)⟩,⟨⟨(R Z942 u23 23),(R Z5243 u117 117),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1888,Z6082,Z1888,Z1888⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7524 u28 28) u99 99),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,Z4567⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4636 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z968 u67 67) u84 84),Z5260,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1899,Z6100,Z1899,Z1899⟩,⟨(R (R Z3263 u111 111) u123 123),(R Z7539 u99 99),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1212 120),(R Z5391 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6392 u111 111),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3545⟩,⟨⟨Z456,(R (R Z4992 u14 14) u78 78),Z456,Z456⟩,⟨(R u126 Z1535 126),(R Z5577 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2509 57),Z6584,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3754⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R Z5086 u84 84) u90 90),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R u65 Z1692 65),(R Z5833 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2869,Z6890,Z2869,Z2869⟩,(R (R Z4071 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4738 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1051,Z5287,Z1051,Z1051⟩,⟨Z1954,Z6236,Z1954,Z1954⟩,⟨Z3324,(R Z7689 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4935 u14 14) u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1280 121),(R (R Z5414 u90 90) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6438 u111 111),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3579⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R (R Z5014 u14 14) u78 78),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨Z1582,Z5661,Z1582,Z1582⟩,⟨(R u116 Z2590 116),(R Z6650 u99 99),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3805⟩,⟨⟨Z801,(R Z5132 u84 84),Z801,Z801⟩,⟨Z1743,Z5968,Z1743,Z1743⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6982 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R (R Z4108 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4778,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R Z5321 u90 90),Z1105,Z1105⟩,⟨(R u7 Z1986 7),Z6300,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3375,(R Z7769 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4953 u14 14) u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u75 Z1373 75),(R Z5469 u117 117),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R (R Z2344 u105 105) u111 111),(R Z6496 u28 28),(R (R Z2344 u105 105) u111 111),(R (R Z2344 u105 105) u111 111)⟩,Z3618⟩,⟨⟨(R u108 (R u75 Z581 75) 108),(R (R Z5041 u14 14) u78 78),(R u108 (R u75 Z581 75) 108),(R u108 (R u75 Z581 75) 108)⟩,⟨Z1602,(R Z5728 u117 117),Z1602,Z1602⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6721 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3859⟩,⟨⟨(R u65 Z845 65),(R Z5176 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1764,(R Z6002 u99 99),Z1764,Z1764⟩,⟨(R u57 Z3033 57),(R Z7129 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4248⟩⟩,⟨⟨⟨Z163,Z4881,Z163,Z163⟩,⟨(R u71 Z1167 71),(R Z5353 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2052,Z6354,Z2052,Z2052⟩,Z3471⟩,⟨⟨(R u71 Z367 71),(R (R Z4972 u14 14) u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5525,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2425,(R (R Z6542 u28 28) u99 99),Z2425,Z2425⟩,Z3670⟩,⟨⟨Z625,(R Z5062 u84 84),Z625,Z625⟩,⟨Z1644,(R Z5764 u117 117),Z1644,Z1644⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6839 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R (R Z3973 u14 14) u78 78)⟩,⟨⟨Z909,Z5211,Z909,Z909⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6050,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u126 Z3202 126),(R Z7434 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4405 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4668,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z976,(R Z5264 u117 117),Z976,Z976⟩,⟨(R Z1921 u117 117),Z6116,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z3294 126),(R Z7568 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z270,(R (R (R Z4921 u14 14) u78 78) u90 90),Z270,Z270⟩,⟨(R u120 Z1224 120),(R Z5397 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 Z2173 108),Z6408,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3550⟩,⟨⟨Z470,(R (R (R Z4998 u14 14) u78 78) u117 117),Z470,Z470⟩,⟨Z1554,Z5586,Z1554,Z1554⟩,⟨(R u57 Z2522 57),(R Z6604 u99 99),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3759⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z5104 u84 84),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1712,(R Z5843 u117 117),Z1712,Z1712⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6894 u99 99),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z4083 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4743 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1073 u117 117),Z5296,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1961,Z6252,Z1961,Z1961⟩,⟨Z3335,(R Z7733 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5427 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2283 108),Z6452,(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3594⟩,⟨⟨Z557,(R (R Z5019 u14 14) u78 78),Z557,Z557⟩,⟨Z1586,Z5691,Z1586,Z1586⟩,⟨Z2613,(R Z6662 u111 111),Z2613,Z2613⟩,Z3818⟩,⟨⟨(R Z806 u78 78),(R (R Z5144 u84 84) u117 117),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1750,Z5976,Z1750,Z1750⟩,⟨(R u121 Z2958 121),(R Z6995 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4120 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4803,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R Z5332 u90 90),Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R Z6312 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3385,Z7811,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4958 u14 14) u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u75 Z1384 75),Z5494,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u126 Z2380 126),Z6504,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3633⟩,⟨⟨(R u108 Z587 108),(R (R Z5046 u14 14) u78 78),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1606,Z5733,Z1606,Z1606⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6738 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3863⟩,⟨⟨(R u65 Z853 65),(R (R Z5188 u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,Z6012,Z1788,Z1788⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7136 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4899 u117 117),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u71 Z1174 71),(R Z5365 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,(R Z6362 u28 28),Z2058,Z2058⟩,Z3500⟩,⟨⟨Z386,(R (R Z4977 u14 14) u78 78),Z386,Z386⟩,⟨Z1474,Z5536,Z1474,Z1474⟩,⟨Z2463,(R Z6550 u28 28),Z2463,Z2463⟩,Z3690⟩,⟨⟨(R Z646 u78 78),(R Z5067 u84 84),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1653,Z5782,Z1653,Z1653⟩,⟨Z2825,(R (R Z6845 u28 28) u111 111),Z2825,Z2825⟩,(R (R (R Z4051 u14 14) u78 78) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5222,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u108 Z1862 108),(R Z6062 u28 28),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u126 Z3209 126),(R Z7448 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4716 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z5270,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1925,(R Z6130 u28 28),Z1925,Z1925⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z7590 u28 28) u99 99),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z289,(R (R Z4925 u14 14) u78 78),Z289,Z289⟩,⟨(R u57 Z1239 57),(R Z5402 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6416,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3568⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5004 u14 14) u78 78),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1563,Z5611,Z1563,Z1563⟩,⟨(R u121 Z2547 121),(R Z6620 u111 111),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3764⟩,⟨⟨Z777,(R (R Z5111 u84 84) u117 117),Z777,Z777⟩,⟨Z1726,(R Z5849 u117 117),Z1726,Z1726⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6900,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R (R Z4092 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4747 u14 14) u78 78) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,Z5305,Z1077,Z1077⟩,⟨(R Z1971 u118 118),(R Z6268 u99 99),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3351,(R (R Z7741 u28 28) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1359,(R Z5439 u117 117),Z1359,Z1359⟩,⟨Z2308,Z6462,Z2308,Z2308⟩,Z3608⟩,⟨⟨(R u75 Z573 75),(R (R Z5031 u14 14) u78 78),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1591,Z5710,Z1591,Z1591⟩,⟨(R Z2638 u52 52),(R Z6678 u111 111),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3825⟩,⟨⟨(R Z810 u78 78),(R Z5155 u84 84),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1756,Z5986,Z1756,Z1756⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7083,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4175 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4828,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1125 u118 118),(R Z5340 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1998,(R Z6322 u99 99),Z1998,Z1998⟩,Z3412⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4962 u14 14) u78 78) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1430,(R Z5505 u117 117),Z1430,Z1430⟩,⟨(R u126 Z2391 126),Z6514,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3645⟩,⟨⟨(R u108 Z591 108),(R (R (R Z5052 u14 14) u78 78) u117 117),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5741,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2726 54),(R Z6796 u28 28),(R u54 Z2726 54),(R u54 Z2726 54)⟩,Z3875⟩,⟨⟨Z864,(R Z5197 u90 90),Z864,Z864⟩,⟨Z1818,Z6028,Z1818,Z1818⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7297 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4906 u14 14) u78 78) u84 84),Z194,Z194⟩,⟨Z1193,(R (R Z5369 u90 90) u117 117),Z1193,Z1193⟩,⟨(R u120 Z2070 120),Z6370,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3506⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R Z4983 u14 14) u78 78),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1487,Z5560,Z1487,Z1487⟩,⟨(R u108 Z2491 108),(R Z6566 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3708⟩,⟨⟨Z705,(R Z5072 u84 84),Z705,Z705⟩,⟨Z1657,Z5818,Z1657,Z1657⟩,⟨Z2842,Z6851,Z2842,Z2842⟩,(R (R (R Z4059 u14 14) u78 78) u90 90)⟩,⟨⟨Z926,(R Z5231 u117 117),Z926,Z926⟩,⟨Z1879,(R Z6074 u99 99),Z1879,Z1879⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7512 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4734 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1044 u23 23),Z5275,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1937,Z6148,Z1937,Z1937⟩,⟨Z3319,(R Z7596 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z296,(R (R Z4930 u14 14) u78 78),Z296,Z296⟩,⟨(R u121 Z1274 121),(R Z5407 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6424 u99 99),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3574⟩,⟨⟨(R u75 Z522 75),(R (R (R Z5008 u14 14) u78 78) u117 117),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R Z1578 u23 23),(R Z5639 u117 117),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R u54 Z2567 54),(R Z6634 u99 99),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3786⟩,⟨⟨(R Z782 u14 14),(R (R Z5123 u84 84) u117 117),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1735,(R Z5865 u117 117),Z1735,Z1735⟩,⟨(R u57 Z2940 57),(R Z6961 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4103 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4752 u84 84) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,Z5312,Z1088,Z1088⟩,⟨(R Z1976 u118 118),Z6292,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3357,(R (R Z7749 u28 28) u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1368,Z5458,Z1368,Z1368⟩,⟨(R (R Z2319 u46 46) u61 61),Z6476,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3613⟩,⟨⟨(R u75 Z577 75),(R (R Z5036 u14 14) u78 78),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1597,Z5716,Z1597,Z1597⟩,⟨(R (R Z2665 u99 99) u123 123),Z6713,(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,Z3837⟩,⟨⟨(R u1 Z821 1),(R (R Z5168 u84 84) u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1760,Z5994,Z1760,Z1760⟩,⟨(R u57 Z3020 57),(R Z7097 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4212⟩⟩,⟨⟨⟨Z157,Z4848,Z157,Z157⟩,⟨(R u71 Z1158 71),(R Z5347 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2024 u99 99) u111 111),Z6332,(R (R Z2024 u99 99) u111 111),(R (R Z2024 u99 99) u111 111)⟩,Z3445⟩,⟨⟨(R u71 Z363 71),(R (R Z4967 u14 14) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1445 u84 84),(R Z5517 u117 117),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2409,Z6532,Z2409,Z2409⟩,Z3656⟩,⟨⟨Z618,(R Z5058 u84 84),Z618,Z618⟩,⟨Z1639,Z5746,Z1639,Z1639⟩,⟨(R Z2745 u61 61),(R Z6808 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3883⟩,⟨⟨Z879,(R Z5203 u90 90),Z879,Z879⟩,⟨Z1831,Z6042,Z1831,Z1831⟩,⟨(R u126 Z3195 126),(R Z7357 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1205 u23 23) u56 56),(R Z5376 u90 90),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u120 Z2076 120),Z6380,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3521⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R (R Z4987 u14 14) u78 78) u117 117),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1497,Z5565,Z1497,Z1497⟩,⟨(R u108 Z2498 108),(R Z6574 u99 99),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3733⟩,⟨⟨(R u7 Z719 7),(R (R Z5077 u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5827,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 Z2857 120),Z6886,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R Z4064 u14 14) u78 78)⟩,⟨⟨(R Z943 u23 23),Z5246,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1893,Z6084,Z1893,Z1893⟩,⟨Z3246,(R Z7525 u28 28),Z3246,Z3246⟩,Z4572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35336 ok35336)
