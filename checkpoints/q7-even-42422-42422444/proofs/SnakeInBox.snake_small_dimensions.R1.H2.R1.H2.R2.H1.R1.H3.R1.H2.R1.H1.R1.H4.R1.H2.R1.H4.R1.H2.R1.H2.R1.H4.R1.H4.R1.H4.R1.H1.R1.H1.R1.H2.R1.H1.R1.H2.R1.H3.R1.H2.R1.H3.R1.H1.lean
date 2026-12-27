import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s43203 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126450682494987) (lf 882790196339834906) (lf 90117)) (node (lf 22542605918217) (lf 126450951569432) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124504285601153036) (lf 7114129466) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 974951) (lf 138003608305758) (lf 974951) (lf 974951))) (node (node (lf 79791760533807327459983364) (lf 94562832187403) (lf 855785095410728998) (lf 79791760533807327459983364)) (node (lf 12819243183) (lf 117658213859404) (lf 12819243183) (lf 12819243183)) (node (lf 1777753) (lf 126450951569480) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 738665112659066888) (lf 3244301) (lf 3244301))) (node (node (lf 14295408787) (lf 136347495497739) (lf 130854232637544) (lf 14295408787)) (node (lf 34638576115755) (lf 119852807847976) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810649) (lf 1130507969470382092) (lf 1810649) (lf 1810649)) (node (lf 3506491) (lf 6493920523659648335884) (lf 3506491) (lf 3506491))) (node (node (lf 6375858207) (lf 5100601368) (lf 6375858207) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 9150539918246993887276) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030211084363) (lf 1130500274499485732) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391851) (lf 747678908983590932) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335429) (lf 10469572619) (lf 972878685319921696) (lf 1335429)) (node (lf 58827831894059) (lf 94568469446700) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916691) (lf 1117018059967332410) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583272) (lf 5903624711100845686792) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1663115) (lf 1035927976698888203) (lf 8191246172719034187814) (lf 1663115)) (node (lf 11215908654132681310224) (lf 126454307045478) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16711885013) (lf 981902373625217110) (lf 16711885013) (lf 16711885013)) (node (lf 3227927) (lf 7231889363602151653384) (lf 3227927) (lf 3227927))) (node (node (lf 18143619768341) (lf 1117009263874179083) (lf 1071964470836527172) (lf 18143619768341)) (node (lf 35738356211759) (lf 1035953265466703912) (lf 35738356211759) (lf 35738356211759)) (node (lf 59930430971973) (lf 1130514567077117972) (lf 59930430971973) (lf 59930430971973)) (node (lf 3260743) (lf 6493947545257412608012) (lf 3260743) (lf 3260743))) (node (node (lf 10805829789) (lf 100059450884120) (lf 10805829789) (lf 10805829789)) (node (lf 1026937276495052932) (lf 963870381587251254) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693613) (lf 1130525563401519142) (lf 7315693613) (lf 7315693613)) (node (lf 3408249) (lf 747685501624123414) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2483101701) (lf 136349911965816) (lf 747687705076613156) (lf 2483101701)) (node (lf 24741897609229) (lf 981884784794615862) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530389) (lf 7896161332227578953792) (lf 119311307530389) (lf 119311307530389)) (node (lf 16779149532) (lf 855758700152012808) (lf 16779149532) (lf 16779149532))) (node (node (lf 253963) (lf 7114014731) (lf 891806191687614506) (lf 253963)) (node (lf 12416606357) (lf 100060390408232) (lf 12416606357) (lf 12416606357)) (node (lf 122610245066907) (lf 138001460928574) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162407) (lf 101164197412872) (lf 3162407) (lf 3162407))) (node (node (lf 10404368998033136959498) (lf 1035953267681312868) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738356260897) (lf 94562832302124) (lf 35738356260897) (lf 35738356260897)) (node (lf 61029942616135) (lf 138003608223766) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375445) (lf 7453250294686092181516) (lf 3375445) (lf 3375445))) (node (node (lf 15235113123) (lf 105557948629016) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 954863182198407222) (lf 57729259987013) (lf 57729259987013)) (node (lf 1958065) (lf 1130514568956166192) (lf 1958065) (lf 1958065)) (node (lf 3383707) (lf 91266444738582) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 117657073008680) (lf 891802893152731172) (lf 13221798021)) (node (lf 1062946280693907596) (lf 105563585871936) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232641372183) (lf 7114162248) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 6493974564656153624584) (lf 3293443) (lf 3293443))) (node (node (lf 3288473609) (lf 5100863499) (lf 882809992917844030) (lf 3288473609)) (node (lf 135802505339063) (lf 105558217064488) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832803997) (lf 1130512367248523272) (lf 14832803997) (lf 14832803997)) (node (lf 3457325) (lf 8191246156226359771144) (lf 3457325) (lf 3457325))) (node (node (lf 121506572181645) (lf 10469457944) (lf 121506572181645) (lf 121506572181645)) (node (lf 4765294659) (lf 9150449846254446313516) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846534) (lf 1130534358689366042) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490139) (lf 720657306387398676) (lf 3490139) (lf 3490139))) (node (node (lf 56628540153895) (lf 136347495497752) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979623499) (lf 1116992771199942710) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023603) (lf 138001460822078) (lf 2023603) (lf 2023603)) (node (lf 94560952975371) (lf 999906875724562454) (lf 94560952975371) (lf 94560952975371))))) (node (node (node (node (lf 155655) (lf 10469310475) (lf 7969732118148251156512) (lf 155655)) (node (lf 57727112241161) (lf 10469457960) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989323) (lf 7114162234) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 630578716099051528) (lf 7986798647) (lf 7986798647))) (node (node (lf 9195012228) (lf 1026915282369413164) (lf 972878685722574886) (lf 9195012228)) (node (lf 16040452267) (lf 10469851212) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882121) (lf 1035944469373550668) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211535) (lf 828753600028393480) (lf 3211535) (lf 3211535))) (node (node (lf 954848892909928580) (lf 117656804573260) (lf 7969885257028256448574) (lf 954848892909928580)) (node (lf 11584834534455804051498) (lf 981901273039798312) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 122060556402848) (lf 137998105378828) (lf 122060556402848) (lf 122060556402848)) (node (lf 3309887) (lf 7305577262904345001996) (lf 3309887) (lf 3309887))) (node (node (lf 12819095707) (lf 126450682626072) (lf 12819095707) (lf 12819095707)) (node (lf 55530505183301) (lf 8412697176895033917484) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076801099) (lf 1130514568150859812) (lf 61030076801099) (lf 61030076801099)) (node (lf 3211631) (lf 101165002719252) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1335431) (lf 10470121548) (lf 7305793446681575456800) (lf 1335431)) (node (lf 90068884532267570048622602) (lf 954857689472204844) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698569875) (lf 105558217130048) (lf 14698569875) (lf 14698569875)) (node (lf 16712122584) (lf 7231790284410349322248) (lf 16712122584) (lf 16712122584))) (node (node (lf 81000834017446539126980612) (lf 1116992772475125814) (lf 7010555475006696325162) (lf 81000834017446539126980612)) (node (lf 12953460909) (lf 94561892663336) (lf 12953460909) (lf 12953460909)) (node (lf 52233044189211) (lf 9150612001129799385178) (lf 52233044189211) (lf 52233044189211)) (node (lf 3490073) (lf 8191120055436793167880) (lf 3490073) (lf 3490073))) (node (node (lf 48930482233367) (lf 1035945568885194763) (lf 8191327255104513048646) (lf 48930482233367)) (node (lf 4228341815) (lf 1117019159478976552) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076771388835266596) (lf 137999044263958) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457353) (lf 7305631306099873546252) (lf 3457353) (lf 3457353))) (node (node (lf 1335331) (lf 1026920777309929496) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 100062672142390) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676909) (lf 138001058709546) (lf 15906676909) (lf 15906676909)) (node (lf 3506553) (lf 891800691847462934) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630618117) (lf 94567328481320) (lf 828759099465662500) (lf 4630618117)) (node (lf 90673421238059478307651596) (lf 1116992773615976502) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510599237781) (lf 9150539929242110165056) (lf 121510599237781) (lf 121510599237781)) (node (lf 210014640652382) (lf 972852292208476168) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 647215) (lf 105562176553024) (lf 999892582744703018) (lf 647215)) (node (lf 12349489300) (lf 1026920777309929512) (lf 12349489300) (lf 12349489300)) (node (lf 9224371956933029609626) (lf 1130480481410842632) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326247) (lf 7969849198544423469064) (lf 3326247) (lf 3326247))) (node (node (lf 120407194837147) (lf 1117018061242564708) (lf 120407194837147) (lf 120407194837147)) (node (lf 11806208975238779502624) (lf 981879282807029804) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 61029808365607) (lf 1130493676758532122) (lf 61029808365607) (lf 61029808365607)) (node (lf 3539285) (lf 7231916387398939181068) (lf 3539285) (lf 3539285))) (node (node (lf 55528357437477) (lf 981890277923356696) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259986953) (lf 1035927976699035702) (lf 57729259986953) (lf 57729259986953)) (node (lf 958563) (lf 1130534360165761072) (lf 958563) (lf 958563)) (node (lf 3506559) (lf 972874282441244694) (lf 3506559) (lf 3506559)))) (node (node (node (lf 188423) (lf 125353654517800) (lf 1071946878650482724) (lf 188423)) (node (lf 3288719403) (lf 1026926278626541632) (lf 3288719403) (lf 3288719403)) (node (lf 103367511405016791359471638) (lf 1035944469373550664) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3449251) (lf 7305631303900850290696) (lf 3449251) (lf 3449251))) (node (node (lf 1812111379) (lf 117656804573256) (lf 104465953521726) (lf 1812111379)) (node (lf 1107989974287311026) (lf 105560230330408) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 6376087583) (lf 74774643277832) (lf 6376087583) (lf 6376087583)) (node (lf 3244337) (lf 909801898499457032) (lf 3244337) (lf 3244337))) (node (node (lf 990878240020267148) (lf 116558702215192) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6644359235) (lf 981879282807144492) (lf 6644359235) (lf 6644359235)) (node (lf 1108016365720617126) (lf 1130500274231050272) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277151) (lf 855765297221779476) (lf 3277151) (lf 3277151))) (node (node (lf 88859811120682653817520134) (lf 136347495530520) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291179273090748661770) (lf 963875879145439290) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859795) (lf 1130534361507938372) (lf 1859795) (lf 1859795)) (node (lf 105557411430411) (lf 108858631045142) (lf 105557411430411) (lf 105557411430411))))) (node (node (node (node (lf 548875) (lf 94568470110252) (lf 7305658338692754096160) (lf 548875)) (node (lf 57727649128457) (lf 116558702215208) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449862223) (lf 116555346772026) (lf 7449862223) (lf 7449862223)) (node (lf 16712130743) (lf 6272523563778688778248) (lf 16712130743) (lf 16712130743))) (node (node (lf 1138699) (lf 1116987274916986924) (lf 7305766428382346068006) (lf 1138699)) (node (lf 1450033) (lf 116558702395476) (lf 1450033) (lf 1450033)) (node (lf 48933972287513) (lf 125351439925324) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326223) (lf 7453232278088559411208) (lf 3326223) (lf 3326223))) (node (node (lf 47830836387863) (lf 9329000524) (lf 1071961172301643838) (lf 47830836387863)) (node (lf 4362575931) (lf 1026938369496236072) (lf 4362575931) (lf 4362575931)) (node (lf 7181492323) (lf 1130491477332590612) (lf 7181492323) (lf 7181492323)) (node (lf 3440961) (lf 666609717644263436) (lf 3440961) (lf 3440961))) (node (node (lf 1318945) (lf 864785690750451736) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 1026915280154820652) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13355938164705535475754) (lf 1130496976098770982) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3482023) (lf 7969885233938512265236) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 119857237147659) (lf 7969885240535582031904) (lf 1597579)) (node (lf 95669055742090) (lf 1035922482765021228) (lf 95669055742090) (lf 95669055742090)) (node (lf 51132995625029) (lf 1026926274868215872) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056411) (lf 666607518621007880) (lf 2056411) (lf 2056411))) (node (node (lf 774704907278172292) (lf 9328754746) (lf 792726999885283370) (lf 774704907278172292)) (node (lf 3959840803) (lf 963864884028997672) (lf 3959840803) (lf 3959840803)) (node (lf 52232909840411) (lf 1117018059967381604) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 7305703361494888349704) (lf 3244315) (lf 3244315))) (node (node (lf 48929945329673) (lf 1026940571136852058) (lf 972888577166475338) (lf 48929945329673)) (node (lf 864796144030826654) (lf 819749695013699628) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 130307497435301) (lf 138000118136854) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244363) (lf 738667311682322444) (lf 3244363) (lf 3244363))) (node (node (lf 11208532131) (lf 5100748824) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 7822284278442500816950) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7449960527) (lf 1130514568553513002) (lf 7449960527) (lf 7449960527)) (node (lf 3375485) (lf 765702099425329174) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10000343173) (lf 105557411561483) (lf 8781442902787499622436) (lf 10000343173)) (node (lf 97318390292621) (lf 116558702215226) (lf 97318390292621) (lf 97318390292621)) (node (lf 990910679573217428) (lf 9150611986836148224064) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3162371) (lf 6272586614173472079880) (lf 3162371) (lf 3162371))) (node (node (lf 1302663) (lf 1026926277485690944) (lf 101166881767472) (lf 1302663)) (node (lf 34638307680295) (lf 4832313384) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241869901) (lf 1130491476527284232) (lf 6241869901) (lf 6241869901)) (node (lf 3195179) (lf 7305793433487435923464) (lf 3195179) (lf 3195179))) (node (node (lf 981870491076804746) (lf 1117019159478976523) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115691389089) (lf 864785691287486508) (lf 106115691389089) (lf 106115691389089)) (node (lf 108203214782563847118798918) (lf 138001058578458) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178841) (lf 792710507210866700) (lf 3178841) (lf 3178841))) (node (node (lf 15369281699) (lf 1116998268757737496) (lf 15369281699) (lf 15369281699)) (node (lf 57730333745161) (lf 8412670160794827784246) (lf 57730333745161) (lf 57730333745161)) (node (lf 974899) (lf 138003608961118) (lf 974899) (lf 974899)) (node (lf 117656804573195) (lf 118759604551702) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 1368199) (lf 9060565032) (lf 7305676356389798494246) (lf 1368199)) (node (lf 3154468903) (lf 116558702215240) (lf 3154468903) (lf 3154468903)) (node (lf 122609976631495) (lf 1035945568885194824) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178761) (lf 6272631650169745866760) (lf 3178761) (lf 3178761))) (node (node (lf 14161191059) (lf 125351037042695) (lf 972886383511928902) (lf 14161191059)) (node (lf 12953526455) (lf 117653516124200) (lf 12953526455) (lf 12953526455)) (node (lf 14967070879) (lf 137998104707084) (lf 14967070879) (lf 14967070879)) (node (lf 3408183) (lf 999873891047030792) (lf 3408183) (lf 3408183))) (node (node (lf 2214846487) (lf 126454307012632) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 1116987273641525292) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498665) (lf 1130512368859136032) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391845) (lf 6493974571253223391252) (lf 3391845) (lf 3391845))) (node (node (lf 127005875298467) (lf 1117009263874179096) (lf 127005875298467) (lf 127005875298467)) (node (lf 14631395466) (lf 105560230330426) (lf 14631395466) (lf 14631395466)) (node (lf 991349) (lf 1130534361642156102) (lf 991349) (lf 991349)) (node (lf 9328754712) (lf 828753601236353050) (lf 9328754712) (lf 9328754712))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10470121530) (lf 792721502327144480) (lf 77978150488493595035746308)) (node (lf 32438747504683) (lf 126454307012648) (lf 32438747504683) (lf 32438747504683)) (node (lf 6107619411) (lf 1026940568519524410) (lf 6107619411) (lf 6107619411)) (node (lf 1117028512710705334) (lf 7305541231908302716936) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 614411) (lf 864791193341919286) (lf 7969876236634862157862) (lf 614411)) (node (lf 35737416572945) (lf 119857237278810) (lf 35737416572945) (lf 35737416572945)) (node (lf 12691900403601495359512) (lf 9150548947436481200212) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3277077) (lf 8781397851398063046664) (lf 3277077) (lf 3277077))) (node (node (lf 84023517438318590189256710) (lf 981901276328181844) (lf 8191327254005001420868) (lf 84023517438318590189256710)) (node (lf 35738356244535) (lf 1026940568519524392) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007363) (lf 1130500273425743892) (lf 15504007363) (lf 15504007363)) (node (lf 3342661) (lf 765688905285681164) (lf 3342661) (lf 3342661))) (node (node (lf 1297054836638023696) (lf 981879282806915096) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 125358554259650) (lf 864791188308705334) (lf 125358554259650) (lf 125358554259650)) (node (lf 7315742821) (lf 1130511269750145062) (lf 7315742821) (lf 7315742821)) (node (lf 3473779) (lf 999880488116797460) (lf 3473779) (lf 3473779)))) (node (node (node (lf 7158066364012550996100) (lf 10469851147) (lf 828753601907441700) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 864791194482769974) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726248130400632852) (lf 963875879145537600) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1711431637323710524) (lf 747672307484508168) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 139275) (lf 125353654517818) (lf 7453340383171314171946) (lf 139275)) (node (lf 1466515) (lf 94565113888808) (lf 1466515) (lf 1466515)) (node (lf 12765570287405265141786) (lf 137999045009434) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211553) (lf 855785093397463048) (lf 3211553) (lf 3211553))) (node (node (lf 1269787) (lf 119853881704455) (lf 1071978764487688286) (lf 1269787)) (node (lf 864796144030826654) (lf 8412535047308448284716) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1062975421309026468) (lf 138001863180310) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3375437) (lf 747674510937079820) (lf 3375437) (lf 3375437))) (node (node (lf 11476983971) (lf 125351036928024) (lf 11476983971) (lf 11476983971)) (node (lf 126457193447558) (lf 8486367065097252634678) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040911023) (lf 1130534359763107882) (lf 16040911023) (lf 16040911023)) (node (lf 3473789) (lf 765703198936973334) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11074117765) (lf 5100601355) (lf 855774096133701668) (lf 11074117765)) (node (lf 130304007577741) (lf 126454307012666) (lf 130304007577741) (lf 130304007577741)) (node (lf 1761367) (lf 117653516157000) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 7453178234893030866952) (lf 3227907) (lf 3227907))) (node (node (lf 1140957193) (lf 105562445267008) (lf 7969885249331675054128) (lf 1140957193)) (node (lf 11437512784544503578662) (lf 126450682773544) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832853205) (lf 1130500272620437512) (lf 14832853205) (lf 14832853205)) (node (lf 3326251) (lf 882780300735184904) (lf 3326251) (lf 3326251))) (node (node (lf 86322065875085) (lf 136348770959466) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624272032) (lf 8043645201829859950636) (lf 106115624272032) (lf 106115624272032)) (node (lf 127008828350631) (lf 1130514567479771162) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359067) (lf 7969876222341210996748) (lf 3359067) (lf 3359067))) (node (node (lf 1026915284114751620) (lf 119852807815192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101532535098123517960) (lf 8486484158687564480566) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13651122103079349665842) (lf 1130512370872401982) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 10470121496) (lf 972881979022753814) (lf 10470121496) (lf 10470121496)))) (node (node (node (lf 40133852274697) (lf 136348770959400) (lf 828759099599880230) (lf 40133852274697)) (node (lf 7449468967) (lf 126454307012680) (lf 7449468967) (lf 7449468967)) (node (lf 1108007568621101266) (lf 1117012562409111624) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3293449) (lf 7231862342004387381256) (lf 3293449) (lf 3293449))) (node (node (lf 1220629) (lf 126450682888203) (lf 972888582535184458) (lf 1220629)) (node (lf 136352328261814) (lf 7114129448) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967087265) (lf 1130494775330652172) (lf 14967087265) (lf 14967087265)) (node (lf 3359035) (lf 5903624713299868942348) (lf 3359035) (lf 3359035))) (node (node (lf 4228112411) (lf 100059182333976) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 7896161321232462676012) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738633) (lf 137999447556128) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539301) (lf 720657311219318804) (lf 3539301) (lf 3539301))) (node (node (lf 1035927981061849222) (lf 119853881704472) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 117653516124218) (lf 42336231399437) (lf 42336231399437)) (node (lf 991351) (lf 1130534361910591562) (lf 991351) (lf 991351)) (node (lf 119856096296984) (lf 8191102050933888303130) (lf 119856096296984) (lf 119856096296984)))))) (node (node (node (node (node (lf 155653) (lf 7113736203) (lf 972862188887408666) (lf 155653)) (node (lf 57727112241189) (lf 136347495776280) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939107644646129676) (lf 136347495497786) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974935) (lf 1130534363252768862) (lf 974935) (lf 974935))) (node (node (lf 79791760605864921497911300) (lf 94567328710700) (lf 882806693175001126) (lf 79791760605864921497911300)) (node (lf 16040468655) (lf 119857237147724) (lf 16040468655) (lf 16040468655)) (node (lf 48934106603593) (lf 1117019159478976584) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260685) (lf 8781388844198808289288) (lf 3260685) (lf 3260685))) (node (node (lf 10537312389) (lf 136348770959432) (lf 7305793463174249873470) (lf 10537312389)) (node (lf 34638576115739) (lf 125351037075496) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832836769) (lf 1130512367516958732) (lf 14832836769) (lf 14832836769)) (node (lf 3522875) (lf 828743704692031500) (lf 3522875) (lf 3522875))) (node (node (lf 10805829787) (lf 116553870016536) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 8043744281021662281772) (lf 1613893) (lf 1613893)) (node (lf 61030211084331) (lf 138001058660388) (lf 61030211084331) (lf 61030211084331)) (node (lf 3441003) (lf 7969786154746709934100) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597573) (lf 10470121544) (lf 101165808025632) (lf 1597573)) (node (lf 58827831861283) (lf 864785696924631084) (lf 58827831861283) (lf 58827831861283)) (node (lf 14698602707) (lf 126450951569466) (lf 14698602707) (lf 14698602707)) (node (lf 1693419988264583256) (lf 6124985639985762959368) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1155085) (lf 1035927979182309430) (lf 891803992664358950) (lf 1155085)) (node (lf 106114751783085) (lf 1117019161895043174) (lf 106114751783085) (lf 106114751783085)) (node (lf 136354006221012) (lf 9150611998930776129622) (lf 136354006221012) (lf 136354006221012)) (node (lf 3277079) (lf 7305676339897124077576) (lf 3277079) (lf 3277079))) (node (node (lf 13745439023113) (lf 1117009265149542484) (lf 7969903275824812474438) (lf 13745439023113)) (node (lf 4362592311) (lf 125351439925288) (lf 4362592311) (lf 4362592311)) (node (lf 57731139018789) (lf 1130522263658627092) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293511) (lf 7231817308207136849932) (lf 3293511) (lf 3293511))) (node (node (lf 12953329823) (lf 864791188308672536) (lf 12953329823) (lf 12953329823)) (node (lf 125358554259588) (lf 981884780365168694) (lf 125358554259588) (lf 125358554259588)) (node (lf 7315497005) (lf 137999850209318) (lf 7315497005) (lf 7315497005)) (node (lf 3424633) (lf 792721498568917014) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630585349) (lf 94560953106439) (lf 7010528450110397169700) (lf 4630585349)) (node (lf 26941055082509) (lf 1026920781068402742) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330785941) (lf 8412670166292385923136) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986864191) (lf 882780298318888968) (lf 7986864191) (lf 7986864191))) (node (node (lf 385035) (lf 9329000506) (lf 8781541985277836836906) (lf 385035)) (node (lf 12013838485) (lf 100060658843688) (lf 12013838485) (lf 12013838485)) (node (lf 122610245001371) (lf 138002266234954) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227943) (lf 7231979435594699227144) (lf 3227943) (lf 3227943))) (node (node (lf 10404369013426501148682) (lf 1035953265466703883) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 35738356162593) (lf 94563100737580) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616103) (lf 16845176854) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391829) (lf 7969759128750899150860) (lf 3391829) (lf 3391829))) (node (node (lf 8338730055520019054755) (lf 105558217064472) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 963870381587365942) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941681) (lf 1130522265537675312) (lf 1941681) (lf 1941681)) (node (lf 3408255) (lf 792726996127137814) (lf 3408255) (lf 3408255)))) (node (node (node (lf 7231862348606289805445) (lf 119852807553031) (lf 8191327236412815376420) (lf 7231862348606289805445)) (node (lf 1062944631225090188) (lf 954868684588482624) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65427317907479) (lf 136347495530568) (lf 65427317907479) (lf 65427317907479)) (node (lf 3318163) (lf 828750301493461000) (lf 3318163) (lf 3318163))) (node (node (lf 3288604689) (lf 116553870278663) (lf 891817192172601406) (lf 3288604689)) (node (lf 135802102669479) (lf 954868679756480552) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 1130514566271811592) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 891787499989942280) (lf 3522861) (lf 3522861))) (node (node (lf 720662262378037388) (lf 105563585773592) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033730115) (lf 94563100852268) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720846502) (lf 1130493677161185312) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539291) (lf 747678904554274836) (lf 3539291) (lf 3539291))) (node (node (lf 30239724199971) (lf 116553870311448) (lf 30239724199971) (lf 30239724199971)) (node (lf 58829979639883) (lf 105557948629050) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056419) (lf 1130534361105285182) (lf 2056419) (lf 2056419)) (node (lf 94567328481304) (lf 107759119400982) (lf 94567328481304) (lf 94567328481304))))) (node (node (node (node (lf 286727) (lf 10470121512) (lf 738678306798600224) (lf 286727)) (node (lf 26940786647049) (lf 105563585773608) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731147) (lf 136347495530554) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 5682227753418909384712) (lf 7986667575) (lf 7986667575))) (node (node (lf 9195012228) (lf 1035922479140667403) (lf 999900283486847014) (lf 9195012228)) (node (lf 12819226791) (lf 136349911810124) (lf 12819226791) (lf 12819226791)) (node (lf 48934106505241) (lf 1117009263874179148) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244303) (lf 7010510420318724866056) (lf 3244303) (lf 3244303))) (node (node (lf 30238247673875) (lf 119856096297036) (lf 891817186803892286) (lf 30238247673875)) (node (lf 11584834534455804051482) (lf 1026937269984591912) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1859683) (lf 1130534357749841932) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 7453151215494289850380) (lf 3350935) (lf 3350935))) (node (node (lf 14966579355) (lf 7113867288) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 8486484153190006341676) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076604459) (lf 1130525563267301412) (lf 61030076604459) (lf 61030076604459)) (node (lf 3285391) (lf 7231979442191768993812) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597575) (lf 116558702215179) (lf 7969876233336327274528) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 963864888726962220) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8043744303020015894674) (lf 954868679756546112) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712122552) (lf 7305577260705321746440) (lf 16712122552) (lf 16712122552))) (node (node (lf 9887797121270329483274) (lf 105557411708939) (lf 7305703380186586021930) (lf 9887797121270329483274)) (node (lf 105564995961004) (lf 864785690750451752) (lf 105564995961004) (lf 105564995961004)) (node (lf 51133398212635) (lf 1035947768177016922) (lf 51133398212635) (lf 51133398212635)) (node (lf 3522841) (lf 765686710423339016) (lf 3522841) (lf 3522841))) (node (node (lf 48929945346057) (lf 1117010364392734806) (lf 972886378143219782) (lf 48929945346057)) (node (lf 96111964126363120197550110) (lf 136347495776296) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 107598678076773038304034852) (lf 137999446966294) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3490121) (lf 720652913172807692) (lf 3490121) (lf 3490121))) (node (node (lf 2617548835) (lf 100062672109592) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 1116992771199549494) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 1130507971483648042) (lf 1957999) (lf 1957999)) (node (lf 3539321) (lf 972865486348091414) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483200005) (lf 100064886702120) (lf 7010555471708161441828) (lf 2483200005)) (node (lf 90673421238057828838834188) (lf 105563585773626) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311307415701) (lf 8412697187890150195264) (lf 119311307415701) (lf 119311307415701)) (node (lf 210014640652350) (lf 999873890375352328) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 81605370723245044590002182) (lf 105557948629003) (lf 855785096081817648) (lf 81605370723245044590002182)) (node (lf 11946721428) (lf 100062672109608) (lf 11946721428) (lf 11946721428)) (node (lf 9224362949183415074970) (lf 1130484879457419272) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3457321) (lf 8191210127429340741640) (lf 3457321) (lf 3457321))) (node (node (lf 711654513434574986) (lf 126450951569419) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1441187619047604256) (lf 1026915279751823404) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 65428391780391) (lf 1130494776270176282) (lf 65428391780391) (lf 65428391780391)) (node (lf 3359063) (lf 7305703363693911605260) (lf 3359063) (lf 3359063))) (node (node (lf 10773096719422698307588) (lf 1026926274868150296) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57730333745221) (lf 100062672257078) (lf 57730333745221) (lf 57730333745221)) (node (lf 958547) (lf 138001461477438) (lf 958547) (lf 958547)) (node (lf 3539327) (lf 96764002959382) (lf 3539327) (lf 3539327)))) (node (node (node (lf 319495) (lf 126452897726504) (lf 6494019617145101828134) (lf 319495)) (node (lf 3288719399) (lf 105563586117696) (lf 3288719399) (lf 3288719399)) (node (lf 119311441748167) (lf 116555346772040) (lf 119311441748167) (lf 119311441748167)) (node (lf 3514795) (lf 7969714090555602108424) (lf 3514795) (lf 3514795))) (node (node (lf 1812127763) (lf 117657073008712) (lf 891820490707484740) (lf 1812127763)) (node (lf 1107986675685277862) (lf 1116998268757737512) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6376054863) (lf 137997836943368) (lf 6376054863) (lf 6376054863)) (node (lf 3260721) (lf 8191327221019652587528) (lf 3260721) (lf 3260721))) (node (node (lf 990879889489035404) (lf 117658213859352) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5570650179) (lf 1026915279751938092) (lf 5570650179) (lf 5570650179)) (node (lf 9076870067985174806694) (lf 138001058627616) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 972858889278242836) (lf 3318163) (lf 3318163))) (node (node (lf 88859811120685952419553286) (lf 963886874261880856) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291233317385788735498) (lf 981890277923356730) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 1130514570432561222) (lf 1859763) (lf 1859763)) (node (lf 9060286488) (lf 118754235842582) (lf 9060286488) (lf 9060286488))))) (node (node (node (node (lf 286739) (lf 100066027552779) (lf 7969741125347505913888) (lf 286739)) (node (lf 10920940892388331929636) (lf 117658213859368) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1728595) (lf 1117009263874179130) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 6493884492663606050824) (lf 16577781975) (lf 16577781975))) (node (node (lf 106507) (lf 100059450884103) (lf 7453340380972290916390) (lf 106507)) (node (lf 35737416622121) (lf 1117009266290393172) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526426865689) (lf 1117018059967332428) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178773) (lf 7969741112153366380552) (lf 3178773) (lf 3178773))) (node (node (lf 47832447000599) (lf 136347495530507) (lf 7969885260326791331908) (lf 47832447000599)) (node (lf 4094124077) (lf 1035945568885194792) (lf 4094124077) (lf 4094124077)) (node (lf 15504023779) (lf 1130493676355878932) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 8781316788803793485836) (lf 3522881) (lf 3522881))) (node (node (lf 35736342749209) (lf 94562832187416) (lf 35736342749209) (lf 35736342749209)) (node (lf 97926681115941660810297348) (lf 9150611975841031946284) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13355929156955920744490) (lf 1130500274633703462) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3359091) (lf 8191246162823429537812) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335443) (lf 119857237549146) (lf 891800694129475616) (lf 1335443)) (node (lf 94569476931722) (lf 94568469839916) (lf 94569476931722) (lf 94569476931722)) (node (lf 51133264076869) (lf 1035933474257174592) (lf 51133264076869) (lf 51133264076869)) (node (lf 893021) (lf 693629111150755848) (lf 893021) (lf 893021))) (node (node (lf 85771370446980) (lf 116557561364538) (lf 855785095679164458) (lf 85771370446980)) (node (lf 3959840787) (lf 981879282806915112) (lf 3959840787) (lf 3959840787)) (node (lf 50033349713947) (lf 1117019159479009382) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277083) (lf 7969786148149640167432) (lf 3277083) (lf 3277083))) (node (node (lf 48930482233353) (lf 1035947770123173978) (lf 999910174930747466) (lf 48930482233353)) (node (lf 105565935550638) (lf 819749695282135084) (lf 105565935550638) (lf 105565935550638)) (node (lf 129757741859012) (lf 138000520839190) (lf 129757741859012) (lf 129757741859012)) (node (lf 3260747) (lf 6494001588452941152268) (lf 3260747) (lf 3260747))) (node (node (lf 11476967587) (lf 116553870163992) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 7896071254737473241142) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960495) (lf 1130522265135022122) (lf 7449960495) (lf 7449960495)) (node (lf 3391869) (lf 792723697592205334) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11074084997) (lf 105562444922920) (lf 101166076461092) (lf 11074084997)) (node (lf 95119232770189) (lf 117658213859386) (lf 95119232770189) (lf 95119232770189)) (node (lf 972894631594852500) (lf 9150620994035402981440) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3187075) (lf 6493947543058389352456) (lf 3187075) (lf 3187075))) (node (node (lf 1433735) (lf 1035933474257109003) (lf 855780693203468336) (lf 1433735)) (node (lf 30239992635415) (lf 116553870164008) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820749) (lf 1130493675550572552) (lf 6241820749) (lf 6241820749)) (node (lf 3244331) (lf 7453367386077380771848) (lf 3244331) (lf 3244331))) (node (node (lf 981871590588432522) (lf 1117019160754192486) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691323553) (lf 864785691555921964) (lf 106115691323553) (lf 106115691323553)) (node (lf 108203214782563847118798886) (lf 1130507970409906202) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227993) (lf 101164465848332) (lf 3227993) (lf 3227993))) (node (node (lf 11611185285) (lf 5100863512) (lf 11611185285) (lf 11611185285)) (node (lf 12101532535098123534404) (lf 8486466144289054965814) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 811091) (lf 16845832296) (lf 811091) (lf 811091)) (node (lf 126452897726475) (lf 12348882966) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 1630343) (lf 7113867275) (lf 7453250308979743342630) (lf 1630343)) (node (lf 4228243499) (lf 117658213859400) (lf 4228243499) (lf 4228243499)) (node (lf 135804653068487) (lf 117654858416200) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211529) (lf 6493992579054663139336) (lf 3211529) (lf 3211529))) (node (node (lf 12013756563) (lf 125353386082376) (lf 999907981276201030) (lf 12013756563)) (node (lf 16711622839) (lf 119852807815208) (lf 16711622839) (lf 16711622839)) (node (lf 14967038111) (lf 1130488178260787212) (lf 14967038111) (lf 14967038111)) (node (lf 3424567) (lf 1071931485487693832) (lf 3424567) (lf 3424567))) (node (node (lf 4228128799) (lf 10469851160) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 1026915279751970860) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755017) (lf 1130514567882424352) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424613) (lf 828750302298767380) (lf 3424613) (lf 3424613))) (node (node (lf 127005875364007) (lf 1026938369496236056) (lf 127005875364007) (lf 127005875364007)) (node (lf 119860392116362) (lf 1116998268757737530) (lf 119860392116362) (lf 119860392116362)) (node (lf 958565) (lf 1130522267282505802) (lf 958565) (lf 958565)) (node (lf 116557292929048) (lf 7010510430214329516058) (lf 116557292929048) (lf 116557292929048))))) (node (node (node (node (lf 1106053) (lf 105563585773575) (lf 855785095008075808) (lf 1106053)) (node (lf 58827026571307) (lf 10469851176) (lf 58827026571307) (lf 58827026571307)) (node (lf 14430150867) (lf 1035947767908483130) (lf 14430150867) (lf 14430150867)) (node (lf 2039929) (lf 7453115184498247565320) (lf 2039929) (lf 2039929))) (node (node (lf 1155211) (lf 100064618414134) (lf 882796793409601574) (lf 1155211)) (node (lf 91880723694654925561987088) (lf 1117012564825276506) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14564384981) (lf 8486484175180238897236) (lf 14564384981) (lf 14564384981)) (node (lf 3326229) (lf 6494019600652427411464) (lf 3326229) (lf 3326229))) (node (node (lf 84023517546404981246148614) (lf 1026937272333533268) (lf 972885278631592004) (lf 84023517546404981246148614)) (node (lf 35738356244527) (lf 1035947767908483112) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007331) (lf 138001058529300) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 792710503452557324) (lf 3162439) (lf 3162439))) (node (node (lf 1297071879269629968) (lf 1026915279751708696) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 116561454579844) (lf 100060390441014) (lf 116561454579844) (lf 116561454579844)) (node (lf 7315742797) (lf 1130512369261789222) (lf 7315742797) (lf 7315742797)) (node (lf 3506547) (lf 747682203089190934) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1089541) (lf 10470121578) (lf 7010510435711887654948) (lf 1089541)) (node (lf 33538393350187) (lf 100066027700278) (lf 33538393350187) (lf 33538393350187)) (node (lf 102762974726246480931749908) (lf 1035933474257207360) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056429) (lf 765686706262425608) (lf 2056429) (lf 2056429))) (node (node (lf 253969) (lf 126450682773515) (lf 855777394668585002) (lf 253969)) (node (lf 12282388643) (lf 1116987273641295912) (lf 12282388643) (lf 12282388643)) (node (lf 122610379350171) (lf 137999447662624) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244321) (lf 882806691161735176) (lf 3244321) (lf 3244321))) (node (node (lf 50031738740763) (lf 119856096428122) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015575691422) (lf 819749697295401004) (lf 105015575691422) (lf 105015575691422)) (node (lf 129757741613220) (lf 138001997414422) (lf 129757741613220) (lf 129757741613220)) (node (lf 3391821) (lf 6494019602851450667020) (lf 3391821) (lf 3391821))) (node (node (lf 12013854883) (lf 126450682773528) (lf 12013854883) (lf 12013854883)) (node (lf 126458200121478) (lf 864791191127326774) (lf 126458200121478) (lf 126458200121478)) (node (lf 16040902830) (lf 138001058758704) (lf 16040902830) (lf 16040902830)) (node (lf 3506557) (lf 792724797103849494) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221601413) (lf 116553870016523) (lf 7969876235535350530084) (lf 13221601413)) (node (lf 130303739076749) (lf 10469851194) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775721031) (lf 119852807848008) (lf 52232775721031) (lf 52232775721031)) (node (lf 3252619) (lf 8191047997842755108872) (lf 3252619) (lf 3252619))) (node (node (lf 2214731789) (lf 1116998268757737483) (lf 891809490222497840) (lf 2214731789)) (node (lf 11437512784544503578646) (lf 7114014760) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853149) (lf 138001058430984) (lf 14832853149) (lf 14832853149)) (node (lf 3375405) (lf 8781532959386884407304) (lf 3375405) (lf 3375405))) (node (node (lf 88521223348365) (lf 10469310488) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624206496) (lf 8412580083304722071596) (lf 106115624206496) (lf 106115624206496)) (node (lf 135805726941351) (lf 1130522264061280282) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391835) (lf 882782499758440460) (lf 3391835) (lf 3391835))) (node (node (lf 1368103) (lf 125351037042712) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 981884781439172662) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 1130514569895690302) (lf 2056439) (lf 2056439)) (node (lf 9060024344) (lf 999903577189629974) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 40134926016521) (lf 94561892663303) (lf 7305703377987562766374) (lf 40134926016521)) (node (lf 7449600047) (lf 10469851208) (lf 7449600047) (lf 7449600047)) (node (lf 1108004270019068102) (lf 1035953265466703944) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3326217) (lf 7453223270889304653832) (lf 3326217) (lf 3326217))) (node (node (lf 1243006692703223812) (lf 126453166161992) (lf 111063023288394) (lf 1243006692703223812)) (node (lf 34638710399019) (lf 136347495497768) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827033) (lf 1130496974353940492) (lf 1827033) (lf 1827033)) (node (lf 3391803) (lf 6051198665889813790732) (lf 3391803) (lf 3391803))) (node (node (lf 6375596059) (lf 3892641816) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 8412670155297269645356) (lf 15235342531) (lf 15235342531)) (node (lf 66527500738601) (lf 1130534359092019232) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408231) (lf 6494001592850987663380) (lf 3408231) (lf 3408231))) (node (node (lf 1035927981531652230) (lf 1117012562409111576) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 51132458688525) (lf 119852807815226) (lf 51132458688525) (lf 51132458688525)) (node (lf 8121147495) (lf 1130525566756962392) (lf 8121147495) (lf 8121147495)) (node (lf 125353386082328) (lf 101165405372442) (lf 125353386082328) (lf 125353386082328)))))) (node (node (node (node (node (lf 286725) (lf 136348502523928) (lf 6125057710773940551712) (lf 286725)) (node (lf 26940786663433) (lf 94568469332008) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249124504285601103884) (lf 125351037075514) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 974903) (lf 138004682096744) (lf 974903) (lf 974903))) (node (node (lf 79791760605869319544422404) (lf 94567328743468) (lf 891813892429758502) (lf 79791760605869319544422404)) (node (lf 11745452199) (lf 125354795368524) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882133) (lf 136347495776328) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293453) (lf 6272640657369000624136) (lf 3293453) (lf 3293453))) (node (node (lf 14295474325) (lf 116557292929100) (lf 7969876249829001691198) (lf 14295474325)) (node (lf 34638576050203) (lf 7114162216) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810593) (lf 1130514566540247052) (lf 1810593) (lf 1810593)) (node (lf 3244351) (lf 7010429357724455305228) (lf 3244351) (lf 3244351))) (node (node (lf 12819112095) (lf 117653515862040) (lf 12819112095) (lf 12819112095)) (node (lf 55530505150531) (lf 8412679162496524402732) (lf 55530505150531) (lf 55530505150531)) (node (lf 59930565173291) (lf 1130507971080994852) (lf 59930565173291) (lf 59930565173291)) (node (lf 3457387) (lf 792714905257377812) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1138823) (lf 10469605383) (lf 7231979448788838760480) (lf 1138823)) (node (lf 90067113590792198824411146) (lf 94568469561388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430134467) (lf 1117019159478976570) (lf 14430134467) (lf 14430134467)) (node (lf 1693419988130267224) (lf 6493920521460625080328) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 9887652990688889487364) (lf 100064618692662) (lf 8781559997477323096102) (lf 9887652990688889487364)) (node (lf 11879702701) (lf 136349911810154) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 1117010363385987158) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 7453250292487068925960) (lf 3293463) (lf 3293463))) (node (node (lf 48929945346069) (lf 981902375571374166) (lf 909835983359918150) (lf 48929945346069)) (node (lf 4362592287) (lf 1117018059967332392) (lf 4362592287) (lf 4362592287)) (node (lf 107598678076773038304280644) (lf 1130525562193559572) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342663) (lf 7305604284502109274124) (lf 3342663) (lf 3342663))) (node (node (lf 12953329821) (lf 100060390408216) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 1026920777309962294) (lf 1630279) (lf 1630279)) (node (lf 1941733) (lf 1130534359494672422) (lf 1941733) (lf 1941733)) (node (lf 3449251) (lf 101165807435798) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 94567060045864) (lf 7969759141945038684196) (lf 1409392645)) (node (lf 59926672416805) (lf 1035927980323160118) (lf 59926672416805) (lf 59926672416805)) (node (lf 117112149942421) (lf 8486457142587358347328) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986733119) (lf 891787497707847688) (lf 7986733119) (lf 7986733119))) (node (node (lf 385055) (lf 136347495383051) (lf 909820590197129258) (lf 385055)) (node (lf 12416491669) (lf 954863182198259752) (lf 12416491669) (lf 12416491669)) (node (lf 9224371956933029675210) (lf 138003608412254) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260711) (lf 7305766411889671651336) (lf 3260711) (lf 3260711))) (node (node (lf 85232590957989897410068490) (lf 1035953267949748324) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1441187619047702576) (lf 954857684640153644) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 65427989127207) (lf 138004682096662) (lf 65427989127207) (lf 65427989127207)) (node (lf 3424597) (lf 765688909446594572) (lf 3424597) (lf 3424597))) (node (node (lf 1351717) (lf 954868679756480536) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 981884780365283382) (lf 57730333745223) (lf 57730333745223)) (node (lf 15973843120) (lf 1130525564072607792) (lf 15973843120) (lf 15973843120)) (node (lf 3441023) (lf 909820588183601174) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1105927) (lf 119856096297000) (lf 972867686445547556) (lf 1105927)) (node (lf 1062946280693858444) (lf 963875883843240000) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 65426780905495) (lf 963886874261880904) (lf 65426780905495) (lf 65426780905495)) (node (lf 3350935) (lf 7010483398720960593928) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 116557292929096) (lf 972881985465417790) (lf 1204243)) (node (lf 855785096552530086) (lf 981890277923356712) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 6376087639) (lf 1130522262853320712) (lf 6376087639) (lf 6376087639)) (node (lf 3178801) (lf 8781541966586139164680) (lf 3178801) (lf 3178801))) (node (node (lf 990879889489084564) (lf 10469572632) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5033746499) (lf 954857684640268332) (lf 5033746499) (lf 5033746499)) (node (lf 1071983720075411622) (lf 1130494776672829472) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3195229) (lf 792714901499068436) (lf 3195229) (lf 3195229))) (node (node (lf 88858040197222780681601030) (lf 119852807847960) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979607107) (lf 105558217064506) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056403) (lf 1130514570298343492) (lf 2056403) (lf 2056403)) (node (lf 100064618266648) (lf 972886377069330454) (lf 100064618266648) (lf 100064618266648))))) (node (node (node (node (lf 155659) (lf 94568469331975) (lf 6494001599448057430048) (lf 155659)) (node (lf 57727649128485) (lf 10469572648) (lf 57727649128485) (lf 57727649128485)) (node (lf 6375989319) (lf 1026937269984591930) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 6051162634893771505672) (lf 16712130791) (lf 16712130791))) (node (node (lf 9195012228) (lf 94567328989228) (lf 101166210678822) (lf 9195012228)) (node (lf 16040452263) (lf 963886878959517780) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882073) (lf 1035947767908483148) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260687) (lf 7231871349203642138632) (lf 3260687) (lf 3260687))) (node (node (lf 47830433718291) (lf 125353386082380) (lf 972881980096708670) (lf 47830433718291)) (node (lf 11584834534455803985946) (lf 116555346772008) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6913040483) (lf 137998641578004) (lf 6913040483) (lf 6913040483)) (node (lf 3375425) (lf 7969660049559096819724) (lf 3375425) (lf 3375425))) (node (node (lf 14966841503) (lf 136347495235608) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 981879283881033772) (lf 55531042086981) (lf 55531042086981)) (node (lf 58830516477995) (lf 137999715991588) (lf 58830516477995) (lf 58830516477995)) (node (lf 3309935) (lf 7305793440084505690132) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1204363) (lf 116558702665812) (lf 8191237162221244547104) (lf 1204363)) (node (lf 783720904639398026) (lf 981879287236476972) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1744981) (lf 963875879145504832) (lf 1744981) (lf 1744981)) (node (lf 136905708208312) (lf 7969660047360073564168) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 9887797121270128132100) (lf 105562444922938) (lf 7453277332776530870314) (lf 9887797121270128132100)) (node (lf 1466419) (lf 94562832187432) (lf 1466419) (lf 1466419)) (node (lf 52232909905995) (lf 9150621008329054142554) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162395) (lf 828759097586614280) (lf 3162395) (lf 3162395))) (node (node (lf 18143619751945) (lf 1117010363385823243) (lf 999907975907491910) (lf 18143619751945)) (node (lf 106115691372719) (lf 819749694074175532) (lf 106115691372719) (lf 106115691372719)) (node (lf 130307497681093) (lf 137999715434518) (lf 130307497681093) (lf 130307497681093)) (node (lf 3162443) (lf 7010501415318493364236) (lf 3162443) (lf 3162443))) (node (node (lf 2885984291) (lf 105557411708952) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 864791188845625398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960551) (lf 1130511270018580522) (lf 7449960551) (lf 7449960551)) (node (lf 3187075) (lf 87967909806102) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 9060171816) (lf 7969786163542802956324) (lf 4630683653)) (node (lf 90673421238059478307602444) (lf 10469572666) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510330671253) (lf 981890278997311552) (lf 121510330671253) (lf 121510330671253)) (node (lf 210014640521278) (lf 74773770190856) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1302667) (lf 981890281211904064) (lf 891813893100847152) (lf 1302667)) (node (lf 12349374612) (lf 1116992771199516712) (lf 12349374612) (lf 12349374612)) (node (lf 1810525) (lf 137997836271624) (lf 1810525) (lf 1810525)) (node (lf 3522857) (lf 855758702970912776) (lf 3522857) (lf 3522857))) (node (node (lf 8043492070650799079562) (lf 126453166194790) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1441187618913386528) (lf 94565114003500) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 61029808136231) (lf 1130496975293464602) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 7453277316283856453644) (lf 3424599) (lf 3424599))) (node (node (lf 11611185315) (lf 1035933474257109016) (lf 11611185315) (lf 11611185315)) (node (lf 48933166948361) (lf 1116992771199664182) (lf 48933166948361) (lf 48933166948361)) (node (lf 958515) (lf 138001998348358) (lf 958515) (lf 958515)) (node (lf 9059893259) (lf 104465953177622) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 581639) (lf 126450682626059) (lf 828755801064947750) (lf 581639)) (node (lf 4228259887) (lf 1116998271174115392) (lf 4228259887) (lf 4228259887)) (node (lf 122610110881991) (lf 1117009263874179144) (lf 122610110881991) (lf 122610110881991)) (node (lf 3547567) (lf 720650714149552136) (lf 3547567) (lf 3547567))) (node (node (lf 10403094675) (lf 119855827861576) (lf 972885284000301124) (lf 10403094675)) (node (lf 1107989974287311014) (lf 5100863528) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12913148743045081579550) (lf 1130534357481406472) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309873) (lf 972852293282758664) (lf 3309873) (lf 3309873))) (node (node (lf 1302559) (lf 119857237147672) (lf 1302559) (lf 1302559)) (node (lf 6644392003) (lf 1035922479140896812) (lf 6644392003) (lf 6644392003)) (node (lf 66527500755045) (lf 1130507970812559392) (lf 66527500755045) (lf 66527500755045)) (node (lf 3514795) (lf 81370839957524) (lf 3514795) (lf 3514795))) (node (node (lf 88859811120685952352403462) (lf 981901273039798296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119860392116362) (lf 1026926274868150330) (lf 119860392116362) (lf 119860392116362)) (node (lf 1728691) (lf 1130525565549002822) (lf 1728691) (lf 1728691)) (node (lf 9328721944) (lf 130849266532374) (lf 9328721944) (lf 9328721944))))) (node (node (node (node (lf 548883) (lf 100066028249142) (lf 747685506053357600) (lf 548883)) (node (lf 10920940892388331913224) (lf 119857237147688) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5839167571) (lf 981902372551442490) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 7010393326728413020168) (lf 16577781943) (lf 16577781943))) (node (node (lf 221195) (lf 100064886734902) (lf 8191210143922015158310) (lf 221195)) (node (lf 35737416605737) (lf 1117010365802020950) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426767385) (lf 136347495776332) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195157) (lf 8191102041038283653128) (lf 3195157) (lf 3195157))) (node (node (lf 47832446984211) (lf 136348770959436) (lf 891820485338775620) (lf 47832446984211)) (node (lf 4362575917) (lf 117654858416168) (lf 4362575917) (lf 4362575917)) (node (lf 15369789635) (lf 1130494775867523092) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 738667307118805004) (lf 3547567) (lf 3547567))) (node (node (lf 35736342700049) (lf 94563100622872) (lf 35736342700049) (lf 35736342700049)) (node (lf 125908377182403) (lf 9150620983040286703660) (lf 125908377182403) (lf 125908377182403)) (node (lf 13355938164155175485482) (lf 138001058676774) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3391859) (lf 891794097059708948) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597587) (lf 125354795688036) (lf 972865487422292000) (lf 1597587)) (node (lf 95668988559498) (lf 1116987276057837612) (lf 95668988559498) (lf 95668988559498)) (node (lf 48933972254741) (lf 105560230395968) (lf 48933972254741) (lf 48933972254741)) (node (lf 892989) (lf 720650709317632008) (lf 892989) (lf 892989))) (node (node (lf 94567463469188) (lf 119856096297018) (lf 101166479114282) (lf 94567463469188)) (node (lf 1499315) (lf 1026915279751708712) (lf 1499315) (lf 1499315)) (node (lf 12765570287955625001034) (lf 137997837049864) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3293467) (lf 792708308187611144) (lf 3293467) (lf 3293467))) (node (node (lf 10330573011789929414664) (lf 1035947767908483083) (lf 999917871512141912) (lf 10330573011789929414664)) (node (lf 105565935550622) (lf 7822239236948668891180) (lf 105565935550622) (lf 105565935550622)) (node (lf 129757741858980) (lf 16845832214) (lf 129757741858980) (lf 129757741858980)) (node (lf 3293515) (lf 828753600296828940) (lf 3293515) (lf 3293515))) (node (node (lf 12013838499) (lf 117653516009496) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 8043645207327418089526) (lf 127008023044291) (lf 127008023044291)) (node (lf 7449927759) (lf 1130525563669954602) (lf 7449927759) (lf 7449927759)) (node (lf 3416479) (lf 972867685371379734) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221568645) (lf 9060286504) (lf 7231979450987862016036) (lf 13221568645)) (node (lf 97318390243469) (lf 119857237147706) (lf 97318390243469) (lf 97318390243469)) (node (lf 990909030104334484) (lf 1116998268758081600) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3195139) (lf 7010456377123196321800) (lf 3195139) (lf 3195139))) (node (node (lf 1433759) (lf 105562176831552) (lf 7969876242132420296752) (lf 1433759)) (node (lf 34638307581975) (lf 119852807700520) (lf 34638307581975) (lf 34638307581975)) (node (lf 1567303803656110156) (lf 1130494775062216712) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3260715) (lf 7969876220142187741192) (lf 3260715) (lf 3260715))) (node (node (lf 88521223397525) (lf 136347495776263) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115288670369) (lf 7822284272944942678060) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526599) (lf 1130511268944838682) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277145) (lf 7231979437793722482700) (lf 3277145) (lf 3277145))) (node (node (lf 15369347237) (lf 116553870278680) (lf 15369347237) (lf 15369347237)) (node (lf 12101460469257547055112) (lf 963870382929657910) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 811059) (lf 138004682702958) (lf 811059) (lf 811059)) (node (lf 136348770959367) (lf 882809985133166614) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1122313) (lf 9329000488) (lf 8191120071929467584550) (lf 1122313)) (node (lf 7449468971) (lf 119857237147720) (lf 7449468971) (lf 7449468971)) (node (lf 9076798002144061571270) (lf 1117010363385823304) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227913) (lf 828752500516749320) (lf 3227913) (lf 3227913))) (node (node (lf 14161240211) (lf 125351037042699) (lf 108864000032838) (lf 14161240211)) (node (lf 136902151184567) (lf 125351037042728) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610177982622) (lf 1130491476795719692) (lf 122610177982622) (lf 122610177982622)) (node (lf 3506487) (lf 666609712141336588) (lf 3506487) (lf 3506487))) (node (node (lf 6375612447) (lf 136349911810072) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 94565114150956) (lf 15235326147) (lf 15235326147)) (node (lf 66527500754985) (lf 1130522264463933472) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457381) (lf 7305631310497920057364) (lf 3457381) (lf 3457381))) (node (node (lf 819750800901554310) (lf 117654858416152) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119860392116362) (lf 5100863546) (lf 119860392116362) (lf 119860392116362)) (node (lf 958549) (lf 1130525565817438282) (lf 958549) (lf 958549)) (node (lf 116557561364504) (lf 7305658335394219212826) (lf 116557561364504) (lf 116557561364504))))) (node (node (node (node (lf 1138821) (lf 105563585773579) (lf 882806692772347936) (lf 1138821)) (node (lf 58826892337187) (lf 136349911810088) (lf 58826892337187) (lf 58826892337187)) (node (lf 14698586323) (lf 119853881704506) (lf 14698586323) (lf 14698586323)) (node (lf 66528440295513) (lf 630578721601978376) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1269899) (lf 981884783653765174) (lf 7453376409769309945894) (lf 1269899)) (node (lf 11215841098488869093392) (lf 125354795417700) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136903762043093) (lf 9150611997831264501844) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162391) (lf 828755799051681800) (lf 3162391) (lf 3162391))) (node (node (lf 84023517546408279848181766) (lf 1026937272601968724) (lf 8781623064364780814404) (lf 84023517546408279848181766)) (node (lf 35738356244511) (lf 119853881704488) (lf 35738356244511) (lf 35738356244511)) (node (lf 1035953273856082082) (lf 1130507970007253012) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211591) (lf 6125012663782550487052) (lf 3211591) (lf 3211591))) (node (node (lf 10625612834976808763408) (lf 94565113888792) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 125357547602052) (lf 100060658876470) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315742765) (lf 1130514568285077542) (lf 7315742765) (lf 7315742765)) (node (lf 3252619) (lf 855768595756695574) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 136349911810055) (lf 7969741127546529169444) (lf 872488965)) (node (lf 26941055131661) (lf 100066027733046) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726248130400518164) (lf 105560230428736) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056413) (lf 792708304429301768) (lf 2056413) (lf 2056413))) (node (node (lf 385041) (lf 126453166161978) (lf 7969876238833885413418) (lf 385041)) (node (lf 12282388627) (lf 100059450884136) (lf 12282388627) (lf 12282388627)) (node (lf 121510733373595) (lf 138000118751274) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277089) (lf 891813890416492552) (lf 3277089) (lf 3277089))) (node (node (lf 50031738707987) (lf 1117012562409111563) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581121) (lf 9150404810258172526636) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 138002265882646) (lf 1892455) (lf 1892455)) (node (lf 3440973) (lf 7010528436916257636364) (lf 3440973) (lf 3440973))) (node (node (lf 15235080355) (lf 7114014744) (lf 15235080355) (lf 15235080355)) (node (lf 1035945575395639430) (lf 9150449851752004452406) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958125) (lf 1130507971886301232) (lf 1958125) (lf 1958125)) (node (lf 3539325) (lf 101166210138134) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11074183301) (lf 116557561364520) (lf 882795693897973796) (lf 11074183301)) (node (lf 792728653582860428) (lf 136349911810106) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232775720983) (lf 125351037075528) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260675) (lf 6051252706886319079432) (lf 3260675) (lf 3260675))) (node (node (lf 3288473613) (lf 1116998270033264704) (lf 972874283515314224) (lf 3288473613)) (node (lf 101717107957927) (lf 136347495383080) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810645) (lf 1130507969201946632) (lf 1810645) (lf 1810645)) (node (lf 3391789) (lf 7453376393276635529224) (lf 3391789) (lf 3391789))) (node (node (lf 121506840682645) (lf 94568469331992) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115221553312) (lf 8486367059599694495788) (lf 106115221553312) (lf 106115221553312)) (node (lf 131407143297191) (lf 1130525562596212762) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440987) (lf 891789699013197836) (lf 3440987) (lf 3440987))) (node (node (lf 30239321546787) (lf 126450682888216) (lf 30239321546787) (lf 30239321546787)) (node (lf 50033081294923) (lf 9150611981338590085174) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023651) (lf 1130522266477199422) (lf 2023651) (lf 2023651)) (node (lf 2684551179) (lf 891820483057057814) (lf 2684551179) (lf 2684551179)))) (node (node (node (lf 40134926082057) (lf 94567328596012) (lf 7969786164642314584102) (lf 40134926082057)) (node (lf 11879702699) (lf 136349911810120) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568621101254) (lf 125351439925320) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3178765) (lf 7969732104954111623176) (lf 3178765) (lf 3178765))) (node (node (lf 10182981044251920580612) (lf 9060565064) (lf 118759604682840) (lf 10182981044251920580612)) (node (lf 34638710399003) (lf 116553870311464) (lf 34638710399003) (lf 34638710399003)) (node (lf 14967054497) (lf 1130500272888872972) (lf 14967054497) (lf 14967054497)) (node (lf 3440955) (lf 6124985642184786214924) (lf 3440955) (lf 3440955))) (node (node (lf 4228112407) (lf 105557411561496) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 8486457131592242069548) (lf 14161633475) (lf 14161633475)) (node (lf 57731139051561) (lf 1130494776941264932) (lf 57731139051561) (lf 57731139051561)) (node (lf 3457383) (lf 828753600833699860) (lf 3457383) (lf 3457383))) (node (node (lf 8486322024707295297670) (lf 125351439925272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710733) (lf 125351037042746) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121147479) (lf 138003205652568) (lf 8121147479) (lf 8121147479)) (node (lf 125353654517784) (lf 8191210137324945391642) (lf 125353654517784) (lf 125353654517784)))))) (node (node (node (node (node (lf 548869) (lf 136348770959384) (lf 6493992592248802672672) (lf 548869)) (node (lf 57727649128487) (lf 100066027552808) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302214727) (lf 126450682921018) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 5460866824533992112136) (lf 7986798679) (lf 7986798679))) (node (node (lf 79791760605869320014209030) (lf 981879286095626284) (lf 909828290939273254) (lf 79791760605869320014209030)) (node (lf 12819226795) (lf 126454307012684) (lf 12819226795) (lf 12819226795)) (node (lf 48934106603545) (lf 1026937269984591948) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162383) (lf 6494001586253917896712) (lf 3162383) (lf 3162383))) (node (node (lf 14295408773) (lf 116557561364556) (lf 882809987549134910) (lf 14295408773)) (node (lf 32439015923739) (lf 136347495530536) (lf 32439015923739) (lf 32439015923739)) (node (lf 1777825) (lf 1130525561656688652) (lf 1777825) (lf 1777825)) (node (lf 3277119) (lf 7231790286609372577804) (lf 3277119) (lf 3277119))) (node (node (lf 14966595743) (lf 125351036780568) (lf 14966595743) (lf 14966595743)) (node (lf 46734412161093) (lf 9150548925446248644652) (lf 46734412161093) (lf 46734412161093)) (node (lf 59930564976683) (lf 1130512369127571492) (lf 59930564976683) (lf 59930564976683)) (node (lf 3506539) (lf 972878684514615316) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1204359) (lf 10469605387) (lf 7305766425083811184672) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 94568469594156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134419) (lf 136347495776314) (lf 14430134419) (lf 14430134419)) (node (lf 136905775325369) (lf 828743704423596040) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9887797105876965343236) (lf 100064887128118) (lf 972868785957175334) (lf 9887797105876965343236)) (node (lf 12953460911) (lf 819749693805658152) (lf 12953460911) (lf 12953460911)) (node (lf 52233044189259) (lf 8486529214475047567450) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326231) (lf 7969759126551875895304) (lf 3326231) (lf 3326231))) (node (node (lf 18143619768329) (lf 1035945571099918422) (lf 8781560015069509140550) (lf 18143619768329)) (node (lf 34638576148527) (lf 126450951569448) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076773038304280612) (lf 1130534358286712852) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375433) (lf 7453178237092054122508) (lf 3375433) (lf 3375433))) (node (node (lf 105563922088092) (lf 954863182198259736) (lf 105563922088092) (lf 105563922088092)) (node (lf 47834058006599) (lf 1035927976698921014) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941677) (lf 1130500274902138922) (lf 1941677) (lf 1941677)) (node (lf 3473785) (lf 855771894291628054) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2483134469) (lf 94560953106443) (lf 765702103586127908) (lf 2483134469)) (node (lf 90673421238059478307651620) (lf 100066027978806) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510599237829) (lf 954868681233039424) (lf 121510599237829) (lf 121510599237829)) (node (lf 7449862207) (lf 909801896485765128) (lf 7449862207) (lf 7449862207))) (node (node (lf 647199) (lf 136348770959418) (lf 972870984980430890) (lf 647199)) (node (lf 12349489316) (lf 981884780365135912) (lf 12349489316) (lf 12349489316)) (node (lf 9224371956933029675162) (lf 138004682154094) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309863) (lf 7453340364479616499720) (lf 3309863) (lf 3309863))) (node (node (lf 87421711769747) (lf 1117018059967332363) (lf 87421711769747) (lf 87421711769747)) (node (lf 1441187619047702560) (lf 963864884029112364) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 57731273252903) (lf 1130491477735243802) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490133) (lf 7010555458514021908492) (lf 3490133) (lf 3490133))) (node (node (lf 55528088969251) (lf 963875879145439256) (lf 55528088969251) (lf 55528088969251)) (node (lf 48933166964745) (lf 1026920777310076982) (lf 48933166964745) (lf 48933166964745)) (node (lf 974965) (lf 138000521297968) (lf 974965) (lf 974965)) (node (lf 3473791) (lf 101166881308694) (lf 3473791) (lf 3473791)))) (node (node (node (lf 73735) (lf 125351036780555) (lf 8781623046772594769956) (lf 73735)) (node (lf 1433647) (lf 981890282352754752) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 1026937269984591944) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3416479) (lf 7231844327605877866504) (lf 3416479) (lf 3416479))) (node (node (lf 1543675923) (lf 116553870278667) (lf 999903583229689918) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 1026926274868150312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376087631) (lf 1130525561388253192) (lf 6376087631) (lf 6376087631)) (node (lf 3211569) (lf 8191264170624869285896) (lf 3211569) (lf 3211569))) (node (node (lf 990879889489084556) (lf 10469605400) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5570617411) (lf 963864884029227052) (lf 5570617411) (lf 5570617411)) (node (lf 1108012517094375590) (lf 1130496975696117792) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3211615) (lf 101165002047508) (lf 3211615) (lf 3211615))) (node (node (lf 88859811084653856798556166) (lf 7114162200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 954868679756480570) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056371) (lf 1130525565414785092) (lf 2056371) (lf 2056371)) (node (lf 9328607256) (lf 999907975236206614) (lf 9328607256) (lf 9328607256))))) (node (node (node (node (lf 286731) (lf 94568469331979) (lf 828753601639006240) (lf 286731)) (node (lf 57727112224777) (lf 10469605416) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731143) (lf 1035944469373550650) (lf 7449731143) (lf 7449731143)) (node (lf 16712130775) (lf 6124949611188743929864) (lf 16712130775) (lf 16712130775))) (node (node (lf 1122438) (lf 1116987273641295883) (lf 1071957877524906022) (lf 1122438)) (node (lf 16040583343) (lf 981901277469032532) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865737) (lf 1035953265466703948) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293455) (lf 7305658325498614562824) (lf 3293455) (lf 3293455))) (node (node (lf 30238650343447) (lf 126450682920971) (lf 999903577860980798) (lf 30238650343447)) (node (lf 11584834533905444192282) (lf 1117009263874179112) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7181475939) (lf 1130488178797658132) (lf 7181475939) (lf 7181475939)) (node (lf 3408193) (lf 8191020978444014092300) (lf 3408193) (lf 3408193))) (node (node (lf 999903581619609754) (lf 94561892663320) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 55530505150469) (lf 8486529189186280128556) (lf 55530505150469) (lf 55530505150469)) (node (lf 13355938164705535475786) (lf 1130534359360454692) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3342703) (lf 7969876226739257507860) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1335435) (lf 117658213859339) (lf 882793494874718240) (lf 1335435)) (node (lf 783720904639398026) (lf 1026915283510263852) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48933972369477) (lf 981890277923422272) (lf 48933972369477) (lf 48933972369477)) (node (lf 16711876792) (lf 8191020976244990836744) (lf 16711876792) (lf 16711876792))) (node (node (lf 95118293049477) (lf 9060286522) (lf 7969786166841337839658) (lf 95118293049477)) (node (lf 3959873587) (lf 954857684640038952) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905947) (lf 9150621013826612281444) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195163) (lf 7010555456314998652936) (lf 3195163) (lf 3195163))) (node (node (lf 48930482233365) (lf 1117010364661170262) (lf 1071965570348154950) (lf 48930482233365)) (node (lf 106115691372703) (lf 7084369473998944649260) (lf 106115691372703) (lf 106115691372703)) (node (lf 125909316706469) (lf 137999849668630) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195211) (lf 7969732107153134878732) (lf 3195211) (lf 3195211))) (node (node (lf 2886000675) (lf 4832313368) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821732469624815622) (lf 864791189114060854) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030076833871) (lf 1130512369530224682) (lf 61030076833871) (lf 61030076833871)) (node (lf 3219847) (lf 747687700647411734) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 9328607272) (lf 792723701350400036) (lf 9463472261)) (node (lf 97318390292645) (lf 10469605434) (lf 97318390292645) (lf 97318390292645)) (node (lf 990910679573217476) (lf 1026926275271098432) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 210014103650366) (lf 1071931485487022088) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1433739) (lf 1026926274868150283) (lf 972878686393663536) (lf 1433739)) (node (lf 1499191) (lf 105557411708968) (lf 1499191) (lf 1499191)) (node (lf 6241869909) (lf 1130488177992351752) (lf 6241869909) (lf 6241869909)) (node (lf 3162411) (lf 8781505937789120135176) (lf 3162411) (lf 3162411))) (node (node (lf 981871590655615114) (lf 1117019160485757030) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115691389105) (lf 1116987273641410604) (lf 106115691389105) (lf 106115691389105)) (node (lf 65427854647335) (lf 1130500273828397082) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490135) (lf 7969786150348663422988) (lf 3490135) (lf 3490135))) (node (node (lf 125905692565667) (lf 105560230330392) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259970569) (lf 1026920777310109750) (lf 57729259970569) (lf 57729259970569)) (node (lf 974931) (lf 138002266783818) (lf 974931) (lf 974931)) (node (lf 10470121479) (lf 107764488110102) (lf 10470121479) (lf 10470121479)))) (node (node (node (lf 1122439) (lf 126453166161960) (lf 7010528451209908797478) (lf 1122439)) (node (lf 7449485359) (lf 10469605448) (lf 7449485359) (lf 7449485359)) (node (lf 135804250415303) (lf 1026938369496236104) (lf 135804250415303) (lf 135804250415303)) (node (lf 3383707) (lf 6125057697579801018376) (lf 3383707) (lf 3383707))) (node (node (lf 12013707411) (lf 119856096297032) (lf 107764488405060) (lf 12013707411)) (node (lf 1107989974220161190) (lf 116553870278696) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14967070935) (lf 1130484879725854732) (lf 14967070935) (lf 14967070935)) (node (lf 3359031) (lf 8781623031379431981064) (lf 3359031) (lf 3359031))) (node (node (lf 2214846491) (lf 125354795368472) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 94565114118188) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498697) (lf 1130511269347491872) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375461) (lf 6125039689778361270292) (lf 3375461) (lf 3375461))) (node (node (lf 100617059360931) (lf 116555346771992) (lf 100617059360931) (lf 100617059360931)) (node (lf 13624688778) (lf 1035933474257109050) (lf 13624688778) (lf 13624688778)) (node (lf 1126035161941164210) (lf 138001997692998) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 9060319256) (lf 6272640667264605274138) (lf 9060319256) (lf 9060319256))))) (node (node (node (node (lf 548899) (lf 10469457931) (lf 7305703374689027883040) (lf 548899)) (node (lf 1400875) (lf 125354795368488) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 117654858416186) (lf 6107603027) (lf 6107603027)) (node (lf 16577650871) (lf 7231754255613330292744) (lf 16577650871) (lf 16577650871))) (node (node (lf 352267) (lf 864791188308672523) (lf 7305793449980110340134) (lf 352267)) (node (lf 26941055115281) (lf 1026940572277702746) (lf 26941055115281) (lf 26941055115281)) (node (lf 12691760790363645214744) (lf 963886875604074580) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3227925) (lf 747672311913824264) (lf 3227925) (lf 3227925))) (node (node (lf 84022336846697872777953286) (lf 963886877550231636) (lf 909834883848290372) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 1117010363385823272) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 1130496974890811412) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 747674506507763724) (lf 3195205) (lf 3195205))) (node (node (lf 10625612834976808763408) (lf 954857684640038936) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 125908377182341) (lf 1116987273641803820) (lf 125908377182341) (lf 125908377182341)) (node (lf 1941613) (lf 1130507971215212582) (lf 1941613) (lf 1941613)) (node (lf 3424627) (lf 972858890352525332) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597603) (lf 126454307012619) (lf 6494001601647080685604) (lf 1597603)) (node (lf 1417261) (lf 100066027585590) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632900) (lf 1116998268757803072) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 761917) (lf 738665108095549448) (lf 761917) (lf 761917))) (node (node (lf 94568470126730) (lf 125351036928011) (lf 7231979454286396899370) (lf 94568470126730)) (node (lf 1466531) (lf 1035922479140667432) (lf 1466531) (lf 1466531)) (node (lf 12765561280206010400794) (lf 16845283350) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3178785) (lf 8781442887394336833544) (lf 3178785) (lf 3178785))) (node (node (lf 10330573015638421438472) (lf 1035947770391609434) (lf 1071975465952804952) (lf 10330573015638421438472)) (node (lf 105565935485086) (lf 8043600165833586163756) (lf 105565935485086) (lf 105565935485086)) (node (lf 125909249589412) (lf 138001460477974) (lf 125909249589412) (lf 125909249589412)) (node (lf 3342667) (lf 7453232280287582666764) (lf 3342667) (lf 3342667))) (node (node (lf 15235063971) (lf 119852807700504) (lf 15235063971) (lf 15235063971)) (node (lf 117661100425350) (lf 8412580088802280210486) (lf 117661100425350) (lf 117661100425350)) (node (lf 13503516619794991923246) (lf 138000118644778) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3441021) (lf 90166933094422) (lf 3441021) (lf 3441021)))) (node (node (node (lf 10000375941) (lf 9328721960) (lf 7969849213937586257956) (lf 10000375941)) (node (lf 130304007577765) (lf 125354795368506) (lf 130304007577765) (lf 130304007577765)) (node (lf 990910679573102740) (lf 116553870311496) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3219847) (lf 7305604282303086018568) (lf 3219847) (lf 3219847))) (node (node (lf 95668115947654) (lf 105560230330379) (lf 882802290967740464) (lf 95668115947654)) (node (lf 65424633159703) (lf 125351036928040) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810651) (lf 1130496974085505032) (lf 1810651) (lf 1810651)) (node (lf 3309867) (lf 8191237149027105013768) (lf 3309867) (lf 3309867))) (node (node (lf 88521223397517) (lf 136347495776267) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115624272048) (lf 7896071249239915102252) (lf 106115624272048) (lf 106115624272048)) (node (lf 131407143526567) (lf 1130512368456482842) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342681) (lf 855760901994168332) (lf 3342681) (lf 3342681))) (node (node (lf 15369281669) (lf 117653516124184) (lf 15369281669) (lf 15369281669)) (node (lf 99135754527523827993837576) (lf 8412697182392592056374) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 679987) (lf 1130511271360757822) (lf 679987) (lf 679987)) (node (lf 10470088728) (lf 891817184522125334) (lf 10470088728) (lf 10470088728)))) (node (node (node (lf 22541666230281) (lf 136347495235595) (lf 8781415882289246978086) (lf 22541666230281)) (node (lf 4228243495) (lf 125354795368520) (lf 4228243495) (lf 4228243495)) (node (lf 999917878962176198) (lf 119853881704520) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3260681) (lf 7010501413119470108680) (lf 3260681) (lf 3260681))) (node (node (lf 945853788618653843) (lf 126452897726536) (lf 1071965575314260038) (lf 945853788618653843)) (node (lf 16711688377) (lf 126450682888232) (lf 16711688377) (lf 16711688377)) (node (lf 1827037) (lf 1130493675819008012) (lf 1827037) (lf 1827037)) (node (lf 3522871) (lf 5682263784414951669772) (lf 3522871) (lf 3522871))) (node (node (lf 2080595991) (lf 94560953106456) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 1116987273641558060) (lf 13624729795) (lf 13624729795)) (node (lf 57731273269289) (lf 1130525562998865952) (lf 57731273269289) (lf 57731273269289)) (node (lf 3506533) (lf 7969714097152671875092) (lf 3506533) (lf 3506533))) (node (node (lf 1035923583015338118) (lf 1117010363385823256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132458688581) (lf 116553870278714) (lf 51132458688581) (lf 51132458688581)) (node (lf 2023543) (lf 138002266128458) (lf 2023543) (lf 2023543)) (node (lf 117656804573208) (lf 7453232287984164061210) (lf 117656804573208) (lf 117656804573208))))) (node (node (node (node (lf 1204357) (lf 10470088776) (lf 891813892027105312) (lf 1204357)) (node (lf 58827831877675) (lf 819749700650844204) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916739) (lf 125351439925306) (lf 14295916739) (lf 14295916739)) (node (lf 13872496543863466164312) (lf 666607513118081032) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1400971) (lf 1026920779927552054) (lf 7969885243834116915238) (lf 1400971)) (node (lf 11215908654132681342992) (lf 1117018062383415396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711885015) (lf 1117009263874359380) (lf 16711885015) (lf 16711885015)) (node (lf 3211543) (lf 7010528434717234380808) (lf 3211543) (lf 3211543))) (node (node (lf 84023517546408279781031942) (lf 1035944469373550603) (lf 999906876395864132) (lf 84023517546408279781031942)) (node (lf 4362592315) (lf 1117012562409111592) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 1130512368053829652) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 6272586616372495335436) (lf 3227975) (lf 3227975))) (node (node (lf 106113677910173) (lf 1116987273641295896) (lf 106113677910173) (lf 106113677910173)) (node (lf 1026937276495052932) (lf 954863182198292534) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693645) (lf 1130522264866586662) (lf 7315693645) (lf 7315693645)) (node (lf 3375481) (lf 999883785980035094) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1409359877) (lf 136349911810059) (lf 8191102056431446442020) (lf 1409359877)) (node (lf 59926672416811) (lf 954863187030343734) (lf 59926672416811) (lf 59926672416811)) (node (lf 119311307530437) (lf 1116998268757835840) (lf 119311307530437) (lf 119311307530437)) (node (lf 1941725) (lf 101164196741128) (lf 1941725) (lf 1941725))) (node (node (lf 647185) (lf 9060565050) (lf 882798992432857130) (lf 647185)) (node (lf 12416606373) (lf 864791188308672552) (lf 12416606373) (lf 12416606373)) (node (lf 122610245066955) (lf 138000521404464) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195173) (lf 972878683709308936) (lf 3195173) (lf 3195173))) (node (node (lf 10404224882845061103626) (lf 1117012563684425818) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356260913) (lf 864785690750566444) (lf 35738356260913) (lf 35738356260913)) (node (lf 57731273482279) (lf 138003205521430) (lf 57731273482279) (lf 57731273482279)) (node (lf 3490125) (lf 7231889365801174908940) (lf 3490125) (lf 3490125))) (node (node (lf 12013887651) (lf 136347495383064) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 100060658991158) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040960177) (lf 1130512369932877872) (lf 16040960177) (lf 16040960177)) (node (lf 3359103) (lf 972868784883023894) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221666949) (lf 117656804573224) (lf 8191246171619522560036) (lf 13221666949)) (node (lf 1062946280693907620) (lf 105563585839168) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48934106488855) (lf 126450682921032) (lf 48934106488855) (lf 48934106488855)) (node (lf 3285391) (lf 6125039683181291503624) (lf 3285391) (lf 3285391))) (node (node (lf 2214731785) (lf 9060319304) (lf 1071953475720249392) (lf 2214731785)) (node (lf 105015777091751) (lf 105557948629032) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810589) (lf 1130511267736879112) (lf 1810589) (lf 1810589)) (node (lf 3440941) (lf 7969885227341442498568) (lf 3440941) (lf 3440941))) (node (node (lf 121506840682637) (lf 100066027552792) (lf 121506840682637) (lf 121506840682637)) (node (lf 1597507) (lf 864785693569187884) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 137999044902938) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473755) (lf 972854492306014220) (lf 3473755) (lf 3473755))) (node (node (lf 30239724216359) (lf 7114129432) (lf 30239724216359) (lf 30239724216359)) (node (lf 50032947060803) (lf 1035927976967716918) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023635) (lf 1130525565012131902) (lf 2023635) (lf 2023635)) (node (lf 9328459800) (lf 972885277557686294) (lf 9328459800) (lf 9328459800)))) (node (node (node (lf 79790579942186610048679940) (lf 94567060275244) (lf 792724800862027814) (lf 79790579942186610048679940)) (node (lf 11879702695) (lf 116558702215244) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568553951430) (lf 1117018059967332424) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195149) (lf 8191093033839028895752) (lf 3195149) (lf 3195149))) (node (node (lf 10537312403) (lf 136348502523976) (lf 122058139566174) (lf 10537312403)) (node (lf 33539064422427) (lf 117653516156968) (lf 33539064422427) (lf 33539064422427)) (node (lf 1826977) (lf 138001058463756) (lf 1826977) (lf 1826977)) (node (lf 3473723) (lf 6272559594774731063308) (lf 3473723) (lf 3473723))) (node (node (lf 6375596055) (lf 4832165912) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 954857686116761644) (lf 15235375299) (lf 15235375299)) (node (lf 66527500509225) (lf 1130496975964553252) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359083) (lf 7969741118750436147220) (lf 3359083) (lf 3359083))) (node (node (lf 26940786663461) (lf 1117018059967332376) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132458639373) (lf 126450682888250) (lf 51132458639373) (lf 51132458639373)) (node (lf 8121147447) (lf 1130534362850115672) (lf 8121147447) (lf 8121147447)) (node (lf 126452897726488) (lf 7969876230037792391194) (lf 126452897726488) (lf 126452897726488)))))))
set_option maxRecDepth 524288 in
private def p43203 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c8fac6530d6e066232fc26906760cdc16f833d1a8a3694093865ea3e7062433751f18cbe049c6a2465f840a038c8ec81970d7a197c37582a0a3df01ac0f286c10ca619c407091d923de049c001807ea3df01ac0938205022e07948f6c6a323d71e2c36251e9822e01fc8f3c69d23bb1eb433840c18182034c8f340c1a3ba0bc406088431b7218f419b80cd031206141558dc9047208f46c78d0b058a01640b280b0a3cf477416f8da51a8a03044218db90502372411c823d1b1e342c16280591a4e02246768123040a25ec10f898aa3bb03044218db90c7a0ccc8d1833d06a20d3c6bd8dc923b2038c11c823d1b1e342c162809b00b202c4693808902ca33b40c4866f025a00fc072819701f6221e35c83358f5e1a52060c335110e375417891a3067647740604887866a479c19b4335866a221a8f3c0c101a6477614582811b4a372410281ff19da363c8e7c0530111221e31888870bca176c0c68189030a380c6a291cf1bf2322c6f8847f08c22e0a8e8cd7b16970d446ea4845869e3752421c09f23b9193e33186c6866b18c4066818d0312380c6b084b107e237e2060c6310bca176c55980c1031a06247018d6109ca12c45588df90447322c23f40c195722aa442491dd1b7208841118b4b066a16642878843108a211c3188ab301820c5c8e88333066e0b3c14582811b4a37240f286c30cb61a2c32780cb01ba03846858ced23cb013c044464fa3960f8c327858f23c71f0c8f0c7b50f0147466ea833d15722aa442491dd1b7208840608351069e35ec8e88dc8a3bf1b1c06586630d1d47761438230a3b713fc70140c1818235840bb8d44818347646bd816d018202ec318809d029e054c0aa8157003e03946938d0b1a8a011405286810cb61a5c07d8123133547660b88d4496b706bc0f24b4b9696468c5ad51d78536475606586e523a71eb434351d181c60a6c375865f0d7a066a8e7cd610c7a18c42588a2d02ce059402b80b4a39b015c05851cb8c62103420491a59be2322c6fc51a381a2034c19d4b5b8c762d6c14085c496b72d2c199833b030a35146bd8b5b19da049c4bb8dd5069e3724102820b1b4a45365c78d8e96b72d6c0444cc780e20a2c5c7c1b103e92e16179862a96f701c414581b103ed2d6e31d85e300a6015429c4b4b8c7618c42f185350a662d2c8b48b6916de37e41f08b62969701844cd8e050bc6176c1e48df122ce1d042b1499ba2c633b2444c05522c519be3188669813a054a333c5f922990cd66638317066a2e4c2fc864b0f7e19bc3cf86670cd11d0616f8dd48cd318c45c48b910cd2322c6fc83e116e519a66a28dff0bca176c23d8df108be2e12333c5f90902188a19ac6311712331c18b86671c06193c3df87c50cde19a43a0874d066a120424f84a109fa2e144cd8b7b1af6180c20c84670242133c21c4335862e0cd4333864f0f7e19bc3868b4b237637fc5ad8311068e266c0948d448ccf18c45c485e50bb6138c2728b850b0b127c23c43358b0a2e4c1998631171218f419a833b031a068c701850909ca127c5c2433596720a2c6d291a50bc6176c2b14333866a03541994585967218145a5863117122e4444483170c961efc3e1866f0cce1ec43ca858501aa0cd44448b910c622e245a58b39062e181432587bf0cde1ec43e186670f2a161414585e30bb6468c2b18b8e8b0b0abc118833b1b7206340c48e031ac212a425782ff0b09468e18b8b390c0a192c3e186670f2a2d2c157863117122e44663863d0a22176420b841916f62e1424d91a3067606340d18508a3470a2c8d18da48def0a3c2dd466d8cda1bda8e4c1bb037a17ba335c4390e8e188c33587a8a38f1c341a351c58f3e19bc3df91c38bf219328ced19d0df147063d186690e220d128dfc2b5059146f630882f30c5946ee30882f50c5946e60da8038a36f19bc38651b58e1a19bc3df91b0a367106c24e91aca363181432651af883613848d6c10508a146ae1a382db23531c34377c7c10ddd469e1da8380a34b2e3c8d1c1e1156946862f88622a33f044c16d47978f2e17623a2c7a50e891aa633586a88eb31f043ac519d8f821e7a8cdc6690de60b6a3a5c7c10e95466615380d6a32f044c2335195850a08ba8c9c4a10c514646302832305b1463e2fa8483082a10da8c6c01f006a0e6a7accf59048643528c5c09f03664626143822e991702841bb83f4990f2bf4645857b190d461e14e91858d821eb4372518380e60ee430983b6a3031c848bfc78b0d4545f62f9852b22f718e43b987a50f6d06d60da81b70bdd11de309847722f301cc1dc517780e60eda215c0f1085545d62ee85e908f145ce27f916c87db02841f6447d88fa177c23b51718a0a19028b7c4f70c8145b667184b119cd45ae23c84770c26459a8b4c0a106e20fb28b3c07306de0ee28b2c06f0771458e037808aa2c3109421385ed22ba0b1a8afc639068a1ecc3da870ea2bb075c0e880388b0b17c42ff86390b0a17628adc4d107c2166c25a86390eb245663e087b0845b06e411651578be2188429391558f421dc63da8770a2a7139c25c840b0c91454626883e1096d453e2f6810305914536310914b8c9645263cf91478f821efa8a2c5f10bfa123431151438bd2177c2b38561051a07d28a0c5f10bfe188a89fc41f084200e289ec2af06320c44184513b83c2084a30fc5f10c3d) (q (ReplayFast.packedGroup 6 0x49fc0709186a52b05bc06580a725271a1c3d6867ca523022c947c63d009e01440b4528d8816103c6f546658e4a032c33286908cc71b0436386530cc619c4391924aa5171a2c065528981961a1c34586530cb619c438f924ba496020a943c0cb075a1a2c942c79d0e3d4a0e035806d1b354a060d48234a4ff06bc0f3527d813649ee31883f0a4f3179c2ed82eb06ba0cca93bc36508c20eca93ac66f050e49ce0198234a4e30a1c11a526fa3e235a292ec6310816103c91acdc1191636fa005c097047a0374005520d991637b232fd20d242a210c060865f246a36a292dc6a1022d48ee07280eb23e6353291ac0c1241a197c1458071012e48d492e835d06660cdc167816d031a062469a8d6b2476496c090808900a2346a936cd571916356292ed2350182483432f92150516061492e8cfea4d701fc0018116a4bb01c492e5269811201440298d12a4bb08f406b80a1111a162c6e752578f5e1b9a91ac0c1241a197c6dd523380a20222918c0a101ad197e90a8843051601c431e863105be47ec199833b03ea0cf4066816d031a06240108037035206c40b383f52462197c6a78cfd1b02369c6e28dc109620904516465f80d248dc32f9233047208f467b465f80d2362491a865ea46f18f40b3863119f635fc6a68db11b6a090c2588a2ca463033442192311a6148361458071241a06c491b920d0516030492b816d031a06240c2835d06660b3c92e5267a4c2032a92cd259019549963ce86a0a4bb026c9168dbb24ba0164931c071011148ee1378d351ad6354403480eb01c6045c91d92618d42497e3ce868aa4bb491c69a925b99b601a413780e11ad6354491d812701d64966346917f022d495692a8cdaa4af0a2c04d807101ad49561088dd2a4a7032c347829f24a3198c376524fa49a35740bf8d28a49b05dc0bd8d40a497001c1d6400b84de18c414d91d70dca002c034806d0ca634c469d86cf1916089c924c58b1a79491e04a80971a9949166a681771a61473604d815b239948be3d6869ca41b483414580710bce48bc0fa524380d247e2920c0690082037c093923f80fe474e06591d30ce148f6230811ea47734d46e880690822032a91cc28b00e248de16f81f48d671e2c3595235841608e4919808919c548ce13a80970c62102c2c58b8d044e1b4432b86890196038c6a384b11aed48c601991f3006e18c40c683f51a6634b46948d3d1a8208e42c584b1171948be16f82c695b3087c2d68ad8a4572ae42d68ab6a41b008431d828b013648b412f80b48cbf09d404b8dc11b1235cc6fa823901c610448eb40c18c760304906809b0cbe2114145922b04be48b60dc8234a457211490e8dd4a44b14f41d95223867a065a90ec34f23b30b7c19948458cbe363c9068da5108a080491148458cbe363c6d281ab00d6030411b863b108a02ec062816d23b235ec9048dc904be0a1c19d8337242f0b3c19e9216908b3694906809b243a37241409225108a0cdc914c34f244f47fc06b4845818248341288db904e2025c035818d1c06472c065868b0cb61b0c5ad82cf10894896906921d1b9248246bd80df244733b4910c04f22c521164228332a43b197c6c78da50356483404d80c1046e18ec148825f050e08d401991f31ac2025490e874101c635ec8fd8dd4a43b0a1c906809b046a00a48e580d7031a380a3a0c26b00d6032c8eb868b067a196c19986c3059e079232fd20d018208dc129825500b236e46e4809704d2197c068816d031a06147018d451af6472c03480e301961a2c32d86c30e82369490e91d716b6487e19e82cf06654876102808919d947be02c91dd813602ca8edd1dd0d8147468eb91cb23b51d06038828b03621d040fa4b4b82ee045a32fcb4b059e483406082551b9247bc67680e100ce197c6bd82531b7209a48e88337034e0a2c0ad8da51a4e08145ad803f0d82194c338807f024635128e8c65f23a147c60ab92049697197c6bd8b4b066547be906805922c5197e32f80d323de487467651efa41a03041298db90cbe0a2c6d282551b9209a48f78333067a47c28f7d20d018209546e4820504a636e40d78269059e47bc6a2521da41a01640445217853646140f2499b8f5a1b0232fc191241a030412a8dc904a636e402c833706ba197c4cd520da41a033490e520d9a16030490a92091af6036c14080930c76485c6dc8263241a4874068818d0312380c6a28d612442049c090921ea44303ac03491cb23b247dc06582711b4a07d4167811723eb47d434e521d81824854140921ca43f349c676805d22c5483606092150502483490ec845066d483668580c1242a48246bd803323e6358490b8db90c76098c0d88da504e201ac01b80db23b2024c318818d07ea380c6a28df9239603ac258920ca4371ebc35752179a16030490a92091af6036c8ec8281012608dc318824f046a363c0198037008e47cc6b080a50cfa194c3569217066e06341fa8e031a8a37e407592198962050290bc0c1108a485631d826104ca027c1439210a4270994908c1b30469483e3d6871aa41b050406586af24171ebc3445209830a0a041a98336818303046ea5207a3a61ada902c631240702740a7520186660cec140835ca3ff179c2ed807105d6468a8fec6530ce201fa8fdc18506a20cda32fc06701c6476413480970cbe06347018d452396049c8fcc0cb23ef) (ReplayFast.packedGroup 6 0x48dc9749297230e0b7c95b8cd504160b146be5187828e0a4493a923725d24a5c14791fb257a210c923863123460ccc19d833d031a461c6978d9125a63684034826924a64b66206840925b1461e0fa80210362458c8c38ceb0416363294bc28f23f618f431885db0bca059494b807105be0cec0fd818d0aba11fc4ae8a2d143e28ac08984e51a814a5e31e81651a5e359494b8d14a5d30a4493a828f03124ba2973c20b1af948de148814724ea0a3c8fd8977246e4b9c0c491f30676007c16f91631a5e35940938cd4a5cf47ec31e8165140948de0a3829124ea0a3c8fd863d25ca48dc02b8167140948de972923714094b9607691f2a46f18f4148814724ea0a3c8fd8167109202d28c3c20d04220b146694147828e4be414791fb052218f48b1801f009e014402992e723e6059c8c392e51a2604846965187a51e25720a3d2f9051e47ec421863d2586051c00f91f3246e461c10292ed19a2333402c805d02ce332c94bc12112b9051e421814723e64be414791fb258648dc8c3820525da3344666929702424c0e1628ccaa52f18f44ae82c502c948de66b8d671a6208140938976a30f0a3c135806b0b7614f48c3927e828f4be414791fb25864c0c13581db00d6210c31885e70bca00b401a9305031a16ec1fa853d028e0624058924701ee0b1497692370c622acc55c91d507c64a5a0a3c5e70bca051c07f80f6a60b4be414792e8a6074be4147816d25d14c066b981711a794ba6974833aa57b4af4694816f1a554bfe6b381711a614bf62b58c8b252d4bee08b80eb01ce343a2dac06b0d1a1b1406585b503d94be614892baa5ef089c977c0cb24161b42975c7ad0d9d33de9758cf719f54ba61788336a57f13ec23d47dd881601bc9638741a3ca3412329c657018249d432987410816103c96b4741818249d432b865301c61d0466b8097164e081c6754741813e0a1c1188235046e4854129803303524bb48f98741012a333a329c0e3040a194c04f8287046a00a4019803723e64afc96e80950fba049c69452bf8c62102c20883f51bea196e0c680d68ca7081432d865308164b1c69e81270b62262a8b9c6311b62322c6d7465b812e1f740938d308ca70814071806b04de032c343868b0ca6196c33886c3164e34c4093807f131600142d681e6964f01ac13780cb0d16196c36186870ca61b948b94657a4ea01ac060826f0cbe18c42f185db25d2195c9618cd1040a4afc6b98c8b0ad635c4207854d10da2c9c96e8d6715b2475295fc06b04de026420580cb0d0e1a2c329865b0dca1b0c95f8d6725bb027c1438231046a08dc0d48740a57f01ac1379173a5ba2d6a32bd2e904de18c40c291fb06a2033c1438333034e0b3c97b92bf242a47c41f8865725de038466b8ccf22e6162c626829916394bbe92392ee8caf491c6ac8d3d19c603ac0708656a5ef102c208927b259713fc6fa52bf86a20ccc16791fb050e033c035826f0c624afc1ed8c8b07ea4b2c01a91f3248e032c345865b0d864bd41028cd725ae06bc2a681eca5eb01ac5ad81eb0a9a36ba95fc35106660b3c8fd828700d609bc95f8ce31b62038410280970196497c5ad52c18f3a1b0a95fc35106660b3c8fd8287030a01ac137809925ea47c495f858b25824bbe9778205199a333c0758656a58318c40708ccf22e62c7414b8b8c8caf01ac31880cb25de4b54344820508b2195c66784f50d5e45b40a052bf9a6248ec95f92c0a5eb02640c2806b04de4bc406586890d16195c32d86d10d421b0c97b8d3124764b040aa92f4a5ef0264035826f035e2d6c2c58205044e08f466452f59a62345c66b92f38246045a978c0e101ba3322977d24700d6032c345865b0d862d6c698923b258236c2976c1ff040a334a975c243047a35fa974c06f25d206141a881a701124a3c00f866ea5d301bc04492e78c7a007c027805323e6485467a81671ac6090c972c1ff14094b8e35d92e18f3a19d296bc63119c6322c67052b580d6081495a52c981961a1c32986b7033549d632f927525a634bc964817102fe4b5c6b252758122025404b8d4b1b22062493a52d381c2335403792d2a593197c69792c900d2030496d826f0c62032c343868b0ca6196c35b86a125c235940c2835106660b3c96a845909ea368422e85071b3d4b8697081270242335495b8d14a5c34b240348117059e488c19952df8b16367296ec2cf06660cf415052db8c62102c20792d99b3a322c6cd52d789fe368296ac0690196498408f52d381c2037466a91e519f14b2607280eb25914b46318845908c213d46d052cf8f821be2966c5430a9a37ba965c0e101ba49f466452c9a3e6352a963c631258b02841f852c381c6038466852c1813218c49228d4d01961a2434586570cb61abc3508141023e12c422c84f51b694afe42180e101ba335c9108cfaa57b05c40bb8d46a4af1b4492b829ca57718ec2e252b988ba328267bc23919ed4ade0289162a56b00fc03f52b38bce176c0c291fb05d60cea958cd9d0a9a37aa957c7af0cfd47568ea829ca55b0b3c5ad52ab8c62352c6ac854d1916355a8acc5d90c7245643c952a9a54a1932953c5f123864a9631c91590f7d45ce8b98cd0a547016405852a1a3ca33ea94fc09900d61a2434586570cb61abc36181e70026050294ec7af0da1497e92f86c2a53706941ae529980d649fa94bcd9d19c6))) (q (ReplayFast.packedGroup 6 0x229619488a4a69f305c37c932d267602bc6949349269e4adc667534f824e35446a383551a9e082c9a5c2c51a914d2619489aaa67f034491953258b820d6a8e3c35b031635048a2c647198317046a24c17982e34d437c932d267602bc17b8c27180215fc6a14c178df22ea416a8605117e230c3188c1d265a4cec18b89bd0226305c660835906b60bdc613914501f219ac6088105020205446a381290936356a335c5f1082e124c267866aa28b179c1658d231aca048468a4d2384fe2e3a660cba9137a044c60b88c30c621be4996933b268e1be45d482d5117e176c2f28d4b267e0a340fd855d17ab13fc23f46f98df22ba258ac63d01aa060c9a482aa8e1b0d3c19946f98df222fc461870d058a2f541998cc113791c3637c85e705961c3469b8d1d162a26f2386c5e705961be419989bd238e451237cc70d0df22eec9a58ae9069e348c5dd83511a8e229469489ab011e4c929a5cdcb1a6e1be45ea82c51a3a2c544d548d58bf2188237cc70d11aa1be41998dcb1a6e0b1468e8b15139d1be637c8ae8a65f179c98546f991aa18c416282f7265e34dc6a98d1d013a2c5450186f9268e0d6a37ccd371a3a2c54157863d06aa4d2c18586f90e061f0438a879f0f9645048e18481269b138c284534b8c7a0c4c4ce8973269309540b5532f91aa0d448e3932ea68b49d46c9532f858a18f48a2816512e5235638680af0bce0b1c16588d517aa4b941a78d491a9e08346af4bd58bce0b2c05786311aa6361404e80ed02a219bc08180d10112337446cc20f1bc1235617c82f70666236446a89cf17aa354a3adc7b50eb52c5658a812300a633728e3c34f1a470624691833aa2a704b466651459aa6343c1a88d47025a346e9848cce998303e45ea8d5306a21efc6a381272466333a5eac63101da4b940a88d3702aa040c6b68089024e3372574c5e71a36372a386c31115d20abc18587030e2a1f2c19e8333015e372c17c91b10b0a0c44157830b0dfa1e9437986f90f821c346e58d37265e46441a381ff024236141628d1c8b0b138c31885db0bca27e4272858513e92ba619e83331b96354c04e8d370c6226ac17c8ae91bbe062c0a9801f01da347458ac12322c63372574c63117b6176c2f284e309ca16145ea487580d20d141a38295052605c411381170caf499436940af95b602bc0c88b1515d20c7c1888657159621c698786f90f82471a32bd3490c6221d4057818302a603b456d8b1515d20c4418f91450322179c2ed865719820ba468e83470e1e1c443da87a50df61e8c185898b0ba2049431193448caf0b3c3188875015e4d240c1815301ca007c8f88adb162a2ba4188831f228a064458e887310e2179c2ed9209066e099c145828f05d60d1c38787130f6a1c5437d875b0f960c2c04485d70ba2454c326817f09ca195c96a8cfd01b233629a4cadb162a2ba418f80af1aa648240c28d23066d2c560578b152692354c1a88d50a69302bc3188875268f060c0d2814e962b2b6c2f385db062e0ca45658b1505d14d0e3d287a2a28b451469a523d8d1e032a8a2c0af15b62c5469b920923f6348e14792ba962b0c7c194934315d12ae69049214815f2b6c0578317063e0ca45748acb05e20d62057d347015e351c97291f31a56344400f8871131602240918cd0815f262c057934710e21efc0968d29199a47cc00f80888f7f34a49728d0c815f4d1c3188b1d015e0cf4199898b0252048455c8d23247a2c5430184e50c9a1efc3e0879f228a4d161798b2a9a47356c9728d22a47b127c24d8b2b161a17c42fc8623082e133c3d084390e871ed43a140afa68e2ba405785e71a370b249728d50957304846a892e51a3502be1a780af268a4d2491e40af95b621c41898ab91436485405780891316049c0908ccf25ca332a9a4c5f90be21be43e0879f0c4604a44c553479ada34dc438898b024e048466e92331a394d1656d930f26870bc4565534187ea376a998c2351b554cb619e933126594cfe6b0864709fe357299ecb4d063e2d7a99dd33117e14ce66b093378c8e357299ac06b16b607949408d4ca6670d3c6a8533186520c7c5dd532f86224c3c8dbc345236e1be2996c32317514cae0d2835aa65308ac36986d10f3a1ebc36186e7264f2d6c19182a0a64b049c66753239bb6102c6f1531d813a4c72990c1b304654c7e0c4833aa63b08cc118803301aa19ba98dc3cf0086020a98cc18323e14c5e2b69156a62b47341ae5311813a18c49885313813a18c401e803f1a023474988c0ed02b20542987c2af06520c2a986c127024634448f88ceea47b0bdc595522b8d2a1ebc33941478522178c2ed923d0182197c0a3856324554c2e97282c8a52f35342c58d58828f0a4491e865f028e4c2a91ec147247a4a5c985cd9503fe08146c18cdb2613014c8b15307a2da333a94bd297051e051c8ff884901ad4c1609d84e91ab948f61479297066e051c8ff85bb05220d742ae84ff247a495406b92d3803a458a91ec6311566176c2f2847f247a2ac294bc28f028e210c14886310bb617940b68189031a06142dd924706ba49e42ae833308fe0b3c94b8dcd1ba24b4c974cab309ca2ac2969c40d05260a6469a8d5108c203ac96a52978c622d645ab923d89ca374291dc26904d6364291bc0691b6a36bc91d817f2479461e0348cd71b6e36bc09383c9010d051e148814724ea) (q (ReplayFast.packedGroup 6 0x98c3d14d0fa3b233fc13f937500e218f41628d2326960b3c0b58d1326da343c1598d11024e3432687c63d02d6343c03380810ce21eb434e92fb1a6233c469b8097264a258410f9368a5f718c497d8117013a03940a84d0f82da481495e4cffa6ea01c40338d811b4e36f46b481b1058a025c0b9827301be346401f812d010219c43d686870d3a032c92e8dc9051a07d41678d3301ce045a34cc211041215ec2bf820f13522ba4033937119fe36046998d4f058a060c68c91f1007e048c0738cfd01f603649b5869899ff0844107857b0afe08244d48ae926e2476430d827f05f20aac3658d4919fe354c16281d51a1e4d3c18f89caa6e3186c8ec93750c7a04e467f937d04fe0be415582cf27060c146c28d37058a4d2c9b88d1ca70709fc09c91d926ea18f46bf8d31058a4d2c68b937182d2048c9b8537d9b4e0c146de5375813e305a67fccff1a6636041628d19024626ba67fc63d04fe0aac67f82c5269607540b48a56869b4d6c1a64cff8bc618ec29a8bfc95d3179c2ed82c71b2a36ec0388d2315d248241744ae98bce0b1c13f81b126f636a404b8d6b0bce0b1c69a8127055608dc12a8cff007a4da24d4c5e7067a4dd403889a9058e36ec69182cf26fa0c5c9048ae91ad634d49c0c0eb26ff049c3df537d8bce176c174537b813e093c11949a980e218ec17889a91b0206c40fa9379851a17124d4c0710bc618ec691921d06aa14d46c28d6313524dde0938d2c935326a419489b8a6eb0cf40338d951afa364c16282f10e1a0d5468a8d971aca00fc09680df02e64b8c04042b382460aca971d2e3032d48e60d892389a7f35d469f53719a264dc29b9c305027d4dc611b809500ce4da49b88d8504aa34029b8c5e30c764dcc29a825526e203ac678537394d20c7c52b537182f20254127825519e233ec97d830526df1a7c90d813ea6d3019c06c9368a6db037c06c8d691ac6471c67a4d13807a00fc6898cef238e34629b5c0810f1619da9b4c0a501024b84340536781d6045a9a8c30504494d260388d2296bf0624500c281066d1b2e0c1866f004e02742f385db2412235417742b1812e0892057c6f9197202bc50082b08427229410986cb0f4d2ae69a880ca940302742f385db0c76060c33791f1004e2ae41778c1704c2235613f80d6914b17c446a47a384fe0aaa0a7c66f01da05aa057ccb9013a02bc37c86310bce1e8c1588183029e055416482f3140601f464247a3856202bc65c85f1013a1be431885e70322060c0a78155059222945af87110f4a1e8c46a8a010422082490482df1b252d7e9a48b5e9403179c2ed82ef0bf217c446a8623042215d49b39325140236f40f982aaa6cf04c40958d0ca6934d2403e8c3526cb0c5414a834ca69326f499289cf06260d1a5afcb4d267a2d7c1888346a61b0c4418f8344a61718ec1328263245b09f411a45d18d1e032c204927b1ae50ac637c82b105e2174243ac17f02fa470c18588038f861bee3da86fa8f7f019c06f8171032e045c93286ba8b0b0274318814f0c7a19bc076816b014616122e8ccb90df2179c2ed930b05d116169868d0d056704b469542b199721be42f385db05620ba4175818905160cda158ccb90df20b3c05787bf264a26f440189cf062216141a28291042208141798a030be2199c46a85ab0f4249d43da8d370df60c2c18682b1056621d22c2c9bd0c7a1c3c38887130f6a1e9438a86fb0f461f2c18585cd0ba2193427185851406188c24085088f7f02742f385db0c764d249b2812d024e34343df922d1a654d9604e85e70bb618ec6b48d2b02463444972922da6220bbc13f922d05560b14131534984164d246958d6302460b146885349825a049c68682c51a5932e665c8d0f256e333c9a48d5ea6c71b5c9b0c76b0d094d7e6a4934b84aa0aaa9a4ccb91a1e02bc107934b1aa1471e04d82552545346e9048d4e997335449a48d491a36471c65c86f9015e0bcc9a789bd139e280c18f83111aa60b7c6a5820504120d1446a935ba6861c429a7c12d0262351c2838d5aa69303e42f39347838a0b2a992c9bd063e273a8e3c0f9114a1be260bc1b9050a08d2452c5e705e20b2237cc6f9268e22949a78d0f182e4d249ad812d199d229637c934703224d3c60b863d0c62027445293250316053c0b580a3238e4d249ad930d1995471e37c8c17269e4d1c8e388a4a64b1be460b934f268e229419493251a4a04844d5532583224cb499d83170c8e4c9469391c782424d22452c191265a4cec18b91c71149198636b80190ed619828a9c6471a89229668688a50cde007c9a4808922a54d7613f81f4a6a7188431c87a10f6a1eca365c7910d954d1e9a38c1706521be29a3d353114e18c49a786f9265a4cec9ae93471a1d4d7637c8c1726924d74996933b015e048c69a835526be353c1088d5ea6bf229c3189346a6bb4d7437c88a70c624cb499d9347199d4d769a78c170df24d6e45285e701124d6602982caa6a7229c9a786f9182e229431e86311a8e3444695935319a202249abc01f009e4d560b58150a6a7048c4d5534f8df2305c996933b062e02bc318934f013a03b40a8866f02aa062c9a4933f26a64d540938d770c8e4c946bd535599ce4cb499d83170c8e4c946765353999a01f41948bcaa6a31e2c3464d759aea34ac0998ccc9aeb04ac0948cd09a7f34fc6ba812719c9) (ReplayFast.packedGroup 6 0x343c09c80af02da019c04b827301961a1c34587ad0f3a19c438f93931b3a162c6d28da300fe08442e08d92a77b00f401f8cf9262234529d3c06700860f3c040539381864b642e880cd00ce18c464583f51b360d7c1b8846107560f0c6cc52d98c624b6246cc0d5019a18c446c938d8812104420691cb0b7615746c3c3f11bd523662e881830312019c6c3871b0f5a19c49d38041271a35b406f812711b201fa9c6d3a70082361c38d87ad0ce24dd42e8818300ce4e4c6b380df024e4e3403f53bb84f636e29c9cd870e3e1e743458139015e060c0b6806700ea025c13980cb01be4b0c6b493932773162c9d653a79b0e1c7c3ce868b059e060c0c4816d00ce2e3c9d38d851ac6025c13980df01954ede9ba863b0b8a15746d78dbf1ae2376413980e1276b0d0c15053a7a6ea2e3c6bf4d879b0e4e4a912c0d501a203343188ddb19160fd46ec803706be118491281fca7274dd416785d1030606240b680d501a20334033863103ea00dc1fa8d731bb636c406f8127012e09cc06586870f5a1adc19181969b0f4dd416785d1027202bc0c1818902da02646c3858b1b56359c13d8b8f1afe49049c6c20f1b6d2e3e06a80d1171d361e16785d101aa0344033938d27264e9c29e9277229a15745c78d86a29b0b3c06a80d122994e9e06a80d103fa16ec0d88d8ea72702649ba85d1030606240b680d5274e16ec04c937500ce14f493b855d1bb235c49c98daea74f378c6bd8db9272709cc920538d81aa034403381f503f606c429e9277271a363c1078e04a71b15746c3820f1bdd492e10582111b19454e1e183ac8ba3062c6a09389031234dc0618d2f26ea34c413981831a56037c0b68067012e032c345879d0e3e1a1c3d686710ba2225c8a951458a7a07da44bc0d500ce16ec2ae853d1a76350c1e4924a8ba3174469982111a8517460c58d410312451469b40c38306062c0c4816d01aa019c06185d11a5634dc6a080df04ee4e2444b938d01961a2c3ce86c32502080469693211a6206bc0f6853d0b76454a940c0d5019a2d6c0f292811a61225e0c485d11a6e09dc0c18d2b01be030c2f385db03b60bbc033835b1a6608141a18897272517460c18075274e17449d5c0df258635a22e8d3a7018604e40578183031605b406a80670ba208141008d69264a4e143c593a08ba3030c0c1818b02da033403393ab04ee47a415981271a2235dc9888cf501264ecc363876b0ba14ece06a80cd16b607949d7d2811acd47a6033926b0ed61b1c0f28013000a47a29d3c0c30306062c0b680d5019a019c9d393ab04ee4ecc9d78d77024e49ac3b586c716b607949408db4a4d7019c33c86a524d54ece9d393ab04ee030c0c1816d01aa019c06f80d919ea4c441288d111ace048c0738b5b23da045a9d7d3a7275609dc061816d01aa019c9d7878b0d1a1b140f281eb001e14f406585bb276310448e553afa74e4eac9d093aea4bf497c0f553af8306191c9d6c5c11af54eae0c4818302da019c9898d6d01be049c03f93a98cea1e7435d8198a74f03540c1820104124e540618139015e062c0b68067273a4e143c58183274235e29d2c631063e2e8a9d1cd73191635c29d0c6bd02da4e7e0938198a73b36349908db6a737191c6dc53998f161c1a9cbcd672642358a9cac0df1af122ae0b68127032d030e0c488ab05aa030c903c2091bc12c560659207033922ae0c1818900ce34ac69b80df04ee2c541ad9223040a0d0c9c9832911554e4e0c18d2b031234dc1a1818b1a824e240b6939181961a1c3d686e505412c560c58d412712062469b8277030634ac06f8139015e05b406a80cd00ce18c49c680cb0d0e1eb433e8b1519e200f4052823707e24c7469e938f9a62162c6604b15831635049c481891a6e09dc0c18d2b01be05b403380d5271a032c34387ad0d6e19c49888d0d007e04b403f82011a5a2c548e3538d812e024c698938b84a233c29c4c6310812103469e8c8b1a75030e0c1818901aa019c16a93131ada037c093807f0ce219cc3d687af0d0e1a7433f9389018609ac1388dbd1b564c741288237014a34029c4c189030635b409380df0316377c0b680670c624e2468e80e7023211846ec8c8b1bb6026420480caa71306240c18d6d01be062c6ef816d019a019c9888d010126032c204927b1bb5488e6de82d51a652c560c1816d1a5a34ac9118b14a70f05b406a863b04c6358c91182aaa70b09c40d780970d1a1b1406581ed0a7a16bc2dd91cb1c054e0e140931ea6f703ac0bb8097060a0b5409f936726ef49943585371a65a2fc2905c0190196482c32a536b8d1e08949a7c76b0dad4c966c08da72423027c9085319a6323582990c1b326f54c661828db8a5270fd46e04ae98d220ec4392c70b0e49094604d8251046126a694980ca8d331a2406546958422083c104857b0afe26a457486991afa364c1628d150d2a04c40968d9f0a0e359234ad3251a96025467f803f00ce4c646b292091b2e05e407d86950d261ebc3d686730d5a020409f80d9060a33e46c8809b04aa4c8298cc03f00ce037c98c532599fe00fc0338d2f0246343c98cc08125f719cc689c7af0d2a03ea687c0df01b2359498c8cf899ff039c6974699842208242bd857f041e26a457485e70bc618ec9ba91d90d3233fc68785351b0a358c1658d7f1a264c446a4830526ee26e2689d3750c76)))) (q (q (ReplayFast.packedGroup 6 0x63c9bd8dd7079a4e1e27d8ddca6f7030c6a980eb0322063c09380df02da019c9bd9385a3ea04629bdc0d108b213ec6ee845f26f6376292dc0c3059e0ccc16a8d5301d606440c7812701be05b4068806703321aec3ce86750d42496c08c845909f6377422f83cd1bb2375c9bdc36f076d496e31e81910186059c167833305aa354c0c784e3024e037c0338081010e0104102925b244533fe35787af0d720662149c33d022a0b3c19983231b2d045619e812701be030c0b68067022a07a46a5809526ce1a7435187ad0f1619f4338868d19fe032c1498d7d008201fc1078da28527037c0668067052601fc01d803d19f2471c0588d9304a648ea149c0c31a96025419e80df01aa0a4c6c991c7055633e4933c2371a1f00f40524cff81aa18c42f385e30bb64b6c96c8da51b4216ec0c682ef1b2e4e9499683e31b3a322c2b341e9824e037c061816d262633fc6a781e91a924c846a6827123d208246af41e9824e037c061816d01aa019c10081ab23d249ac13c876b1ac21b1c0f44cff82da4c4c67f812701be019c04a93670d3a1a8c3d6878b0ce21a343628d0f19fa499c01e820100fd4c4e09380df040a09ac8f44d0f80ce049c0b693670d461e2c362869d0f5a19c406f80d51a1e4c4c8f4807f04f200140208d8d03d307a49afc53d0b754c4e1008209273936366dc93211b1d343e033812702da4d9c351878b0daa1b14346809501be03540d78271019607b429e82ab0b7608dc1138225270a16bc182818d1bc533fe09380df02da03540338cff012a4d9c34e86a30f5a1e2c338868d0d8a343c10282010412499c9a58d8ca4cf05b406a9325035e09c406581ed24ba14f4190c5bb1b91045619e8191018618f40b3811519fe025431e81910186059c033812702da33fc9b3869d0f5a19c4351878b0d8a343c10082050d421e7435880eb01aa0c840a0813f0962496c9928dc5042e06349be525b81aa09449a58d8b1afe06349bd8d849a1f049c06f816d01aa019c8f4807f04d609c413c800500824c940f482510a7a16ec6dc4cff824e037c061816d01aa33fc8f4826b04e2353c1288d4c99ff030c06a8205040233fa190c12701be05b419085d18f161af40cc43218322049c06f86770642174267fd35f1a9d0c86362863d0322030c0b380cd0c620fc4020800501aa362467f8205064133fe09380df02da035403391e903d209dc13c853d1bb616ec42245d18c7a030c0b380d500ce01fc102820104363624190d34b1b81086e066927a822b030c09380df02da033403386311a96025407593670d461a843c5879d0d1a1ac409f8141022a0fc46ce4115812a05b42f385db096236840c682ef1b2e4cb418d83e30195030e0b680d5019a18c40c4818b0306030c2e881150436343c6cb8da11aca4ef49c98d91263a08d411b803707ea367404c83210686364c9d082510f1633e434180a48643049c9de8d0f032e1efc35e8cff0f1634543419311014a33e210dc0d5019a18c49ba83211a224e3410d4d11812e024c04c88ab99f60ace93e8db084374dd408a85d1030606240b68067043636ac6b380df024e22ac065868b05661e74001925a91574dd413d826d1b7219462e08da6856717440c193751ace049c06f81891b56035434387ad0cfa1adc455833d0686369c15593c5046e029210dc5d1030606240b680670ca2086c15981271ad635b49dc8d1104e600f406586870f5a19f40528241058a358a10dc651022a17440c4816d00ce086c0019313022e09cc933421b8ca20c8408a85d1031205b406a80d1019a019c318821b02a200cc01a80e507ea045c351878b0d1a1c84065827304ea07dc6ed8de30a7a157493b8dd88ca3060c03a80df258603649c38d688437060c03a821b2756062410d93c9030605b403380cb0d0e4f143d686510d6e08f40cc8d68a79309cc1348dbc843706240b6806704364e1c9e280cb04e609d49e3c5c11bc54f1608a85d1030605b403386870d161eb43ce86b70d42045c0738199277333d49888d10a70f04e4057818301be33d493e93b91ae5086e9ba8139015e060c0c4816d00ce18f405180d902d6194411b821b0482032c34387ad0d6e1e8c9c393bf858a0d62328c0d9064204542e8818902da034403380a50d0219fc3ce87af0d421a2408e80cb08b2118413982751bb2378c2ae83ba86434dd408a85d10306062c0c4816d01aa019c6ef8d771b6a037c093809704e60c8406586870d161eb43ce867d0d6e1a844558117067a0d0c00180e71b8a34941559311046e02946834321a6ea062c6da80970ba2060c6bb8127019a18c49e18df519160fd46f68371081e379c7018043078649f468385c126d208f46e241158ba2030c0c1818b031205b406a80d1019a019c31882cf064236846ef8d7726ea037c0938db5012e09cc5c78d8b008206b49df924100fe19c43d6871b0ca24f0c6fa8c8b07ea37b401b835f06e207f400c8de70a7a04541e183aea7870354203840b1bda380c9e0c55d0b754efe190818b059e030c6d08b8f1b16083c70048d98b1637d2190c5d10186060c0c4816d01aa0334033863111b2343c6cb8d65024e4b649de93931b224c7411a8237006e06cc1fa8d7d1b3a026419087af0cfe029467c82511b260d0c136820b23ad0c8634486b901960c840cb539381864ef496c85d10306359409381891b2e) (q (ReplayFast.packedGroup 6 0x4d7c8e886d5157a380a36ac2d50b6a4cd418b818706b61b5255ec09504ee47ac6da8305157947ae0b680d5019a18c411a8231006e08dc1fa91d7081637d28e8c06704ee0b542da80e126be4cd404a80c302da035406691eb24b6191c8e89319272b08dc118535f81aa16ec29e918503d54cd613b80c301aa03349c993350d821eb437286471ac217046a780e1054116d606182091abe0824100820505aa09dc0b680d500ce02549ce8d69272a4e5c0d7830506561c14383879d0f161b0c2da81ed26be35ea9cec201040a0b5413b8187274a360e06a925b060a4c946c18355034228e26c1cda92642360a92dc63124b62e8a005c115273a481c061939d1aa602cc6b6811501aa4f1c9dc92752796372c00593d11bc603542dd86310bc6176c9d78566a7a3030c6a98095266205b406a80670c6209e420892a324464f440f386c70ed61a3c39180cb27a603646ed8d010962094462693d58b1636aa9e8c6310a9a37649d7cc8b1bb612c457252a384f2019c07093908017030c6a98095266205b406a80cd00ce067c1aa922301c209ac9d68de30822475c11b82311b56002c11c8d01254636129d6c26b01aa16ec29e81e7230b4614150539d81aa02cc9e393b924ea045406192b31a8e4e749d693af04d609c46b48d67278b0aa442153af8186351c04a816d01aa03340338d6b069e35a407093c51af616ec29e82a10dd21e7436181e724fe4eba9e2cd6908224b745938d66a4eb02cc06180d524ea4f1c9e28d532566351a9e3c187031a35b29e2d275022a02cc06a93c5041237849598d78a78b0354059927527720cf408a93ad1ada4f2c9e2826b04f24f1c91153c5a66203ac03393d103ce1b1c3b5872327a6376c25893c4a7a703343188c8b07ea37641af8461081a0eca9e8c0d50a7a16ec6f185431bc14f3e0828454a78b02540b693c4a79b1ed43ca85d8a7974cc40b6806727960794363876b0d4a4d9c09585071bb94f2e1358279278e36f29d6c115016603549598333059e47ac1358279275a35a28f5c06701d647ac6b984b1012a05b49d986c70ed64f1635a8140a3d705b406a80cd0c62322c1fa8d71006e118411a811f1ace1a8c13891eb16b54ee66ef92b31aed49d619e81150166030c2f385db062e0b54177927527261b549d293aaa6c3025413b80d5019a019c1828db5046a08c412881a9046e341c0f280d9007a02949b086c6a7570c7c55e53a58412380236ac09505aa09dc0b680d500ce01d40c384fb1a7e4d9c351878b0d8a1b549d98205040235a49cb82ab035e0c1411b8224a73b08246bc53939aba061c6a3527585aa4e9418b80c30bb61794271818f063e13945d0850708f1496e075809502da139c27292d5134201e45cd41158166030c06a80cd0c62179c2ed85e51a963594959818705de365c6d08115044612c46ce8c8b07ea366c23f803708c208d46c883050dd70c8c5d0422386464e9208ac0b31aca061c6d092d901aa4acc6cb85e70bb60bbc0618d4b012a05b406680670c6204546c88235046200dc11b83f51b3a12c40ef82a91b260384136925283bf18c45da832917d504560598d65030e368406a92b31b2e030c6a586310bb61794182811517d612c42728d9d04462fa208ac0d5016635949598d9704e6061c6d092d9033e04546c983551b2904560618d4b012a05b4066806701c2494c11b823d047233e49518d7c8167045405981df0dd6496c167870d1b29496e08a80b303be030c6a5812701be05b403393670d3a47de3d68d998d6e0672375c0b3022a077c09380df032205b406a80670bc6176c6c9927924ea16ec6d1856704224b8c043807f274e0f4401d803f1b32367c68a836f03d3112c1cd41df831a049c06f80c302da0334033863103d247dc92d939d0d761af43ce878b0cb219d435086c30d1a1bac9c9807f040a077c0ee8d4f1b8a025407580cb003210241af9292a727049c06f816d00ce00040018119272608140ef8dc5019610249d0d2c71b814e4e22c80d501a2019c9c993251b8a09c493f84610a7a0eec6df539381be4e4a9cec12701be05b40ce539384d60a829c0c20524f708246e3525b824e037c0b6925aa3ef07a4167818d024e037c0b6870d1ba247dc6c1925ba5c61efa8fbc0c31aa2025409380df02da033403393211b5247dc13880cb081249ec6e741e9818605b498993811a9e35441a781e88f7f019c100804100fd02ce08a8127018602cc92d87bf1aa5496e0b680b324b6045409380df04ee47a410487bf0186357a9bdc2a906b5496e05980c3022a049c6a587bf81d61efa193c305065502ce08a80b3064e365a1d3d2e10dd10c9e1d38cf90186352c08a812701be05b406a80cd032e0a4c35e8327060a1e2c6c886eb046a08c412881b3046e364c6be820b05350e9e0618d4b012a045409380df02da0354066819705261af4182878b1b221a0c9338230852703ac04a8cff027d02ce0c880c3024e037c0b680d501a2019c31e82d51aa64cc404a80eb016605940b3925b032e015c1ad86bb0d7a09443ce878b1b56196433a86a10d1a09c408c80cb08b20a4c0408019074e0d7c1db8dd8852703340208d8504aa02d2059c2d50165045619e8115059e0ccc14982d524b602ce9bd81272726033401d803d016634029c9c0df02da019c9d48080a663035406681a9035e4cc29bdc1910186) (ReplayFast.packedGroup 6 0x19c061800b053e197c9ba93612432491c0b68229272e162c95180cb0d161e7438f8d6fa546033403386310c8e16b46c181871ae6322c1fa8d7106be0dc41d683c31add360e06680670c6237d464583f51bda0d7c1b88d82a54718c48f58411254508a69238cb904524e5e6b3938b830e492e3238db4845305b431883050c8e492c11486d10f5e1a2406591eb2547103c0c39152a51b322c6fa422984520a5456d524b8816032c34487af0d5e1b44912c22b002604fa90cd375248e05b49e38d531bbe496c8c3cd37019603ac34487af0d5e48640b6925b01961a2c3ce871f0c62376c9128c8b059e376423092d49a07162c9a0429f8c760a7c2e24897824e4d9a33ad28d1be2101c6fc429f912e0644061800b26ea491c0b680d500ce16ec2ae829f046e461c1348239047a4e2c33a818d1c02492c6838d0324fa19c46fa87ad2786342634380ca8ceb06441ad829f230e030c33a8211052a357c6f08305135919d614f9187047a08dc00580d50b7615740619375248e05b403386751a0637bc9518d09080e49f46fb4675853e461c11e8269001603542dd819101864dd4923816d00ce19c433a87ad0f3a1a1c37480cb276e4ed42038d01271b49f46ed538b824e04b46968d0d058a34d2681c0cd00ce021c03f83c9007602d46815187801603542dd855d112e4dd403a8db51b6e063410893611b5634c49da83a7230d0a7e31d800b01aa16ec2ae889701864dd4923816d00ce4e34130927d053e36d46db8daf1b620634108840726c2475214fc63b00164dd49c6826124fa03542dd855d112e0644061924702da019c1349397031a4e2c14f83431aae35642039252a72f002c06a85bb0aba030c9ba924702da019c9258ded1bea101c8ea429f84d218ec0059375271a098493e80d50b7615740c880c3248e05b4033863106b64e2c1a1830524a60a7c5f58bf10dd21b9c1f1879d0f5e37dc6f586750da208441e48225000a020a9c6c00b03224dd4061814706b64d849c58343155608446af93891b6d4e2e00580d50b7615740338de11bb208441e48d37053a049c37680870ed619e29c4c343060a2cfa44bc00b01aa0334318938d0c76171427181910186225c0c75361a79209b46d553358196475434387ad0dca4ed46d582391b09225e0c884e30016492c06a85bb0aba030c9ba924702da019c44b91d9067a4cd41349390a66b002c8ec833d26ea05b403a8d31024e4b8c8c348978016138c0c8924b26ea0d7419982cf112e09a46d448978186002c9ba924702da019c06586870d161eb43ce86710e3e1a8444b812726ce3542951d3751b6e09a406586870f5a1b949da82a11bc20cf48ec8dd2a497002c0618075249649545c782df031d4a069238d4d035e1b52936c63108121034936527581c217046b4525b8c6210242068ddb241b322c6ec51d1a3a209e413d8d96a3a3369413b8de2a2a748346fa4d83a2a6379a687c23705392af62588dc08d0b191c6d545af8b161a12059c58b1839002e059800b018605b406a80cd00ce34a46978d41012a16d49c485af1a6208d40d98d2d04022af46a282791a1e1b5407080d9271634ca687c5431a852af600580c31a5202cc6a080cd01aa16bc69882351a5e06cc6968201271216d404a816d00ce16ec29e8cc10daa09ac55e46d5a3be079a2d7c00b016635049c48d2f0b6a030c694809502da035403382710daa35142dd853d0b5e079c363876b0d1e032c660c0e1157b170469946d5801634bc13880b31a824e240618d29012a05b406a8067043634f4258858b0c8e34dc9598d2b01be032c34487af0d5e1cbc342c3eb002a0502059c00b1a5e02cc2d7c2091a8502ce0058d2f031a34dc0c38d2b0bce176c17780b3265a088c2da80c31a52025413b80df02da019c2d786c70ed61a3c06583e3258e34f22d7c277022b0c8c0f240b3801634bc2da80c31a5202540c68d3704ee061c69580df0bce176c177816d01aa019c31880b303ce14f42d785bb1a6635142a68d3b191634f420580cb0d0e1a243d687af0cfa1b4408a8d31060a162c11545af8b6a030c69480951a56037c69b816d00ce0a441ad933b275a35142d792a28b6b035406681a9035e08d469840b380ce002c0c68d37018634a469781871a56037c05982770d821eb437285b50542488a2dac00b030e34ac06f80c31a520254697818d1a6e09dc0b680670d8e1dac34780cb0d861e743698685022a34c40d78305045616c46604115818634a404a81871a56037c06a80cd0462094411b8d0f19e102ce04a827702da0354066863125021b1c36086c30ed61eb43ce868f0dca1c14065832b060a34c411a8231006e08dc1fa829b1a7a34cc2058cc0801705b406a80670bce176c059811524ea002c18b827705aa0bbc2da9335157a360c06c91d1030e1b549d98cf50d8609443ce8d670e0a0c9a8e8c2d5062e030c0c791d101d60b5413b80d5019a019c92d830526be07ac0f2853d035216ec11a939aa6bf05b4363876b0d4a047c27281a303bd360e16a85b5266a03ac04a8277062e030c0b6806726be063c8e88d8303560794363876b0d1e1a9406584eb023d4d7e0b682d504ee16d48f48075030e13ec69f51eb8c62102c20793a2a3a30c5c061818f1ba237141aa936117312af6059811524ea002c16a85e70bb60c5c17785b5266a09dc033829101c2))) (q (ReplayFast.packedGroup 6 0x86c061800b26ea491c0b680d500ce18c406586890f5e1abc368937319164f04149921f027e004c075822b2492351290fd14505261a1c3d686b7031a05b4182921f1ad90a4e345879d0d421a1c3d686b7031a002c9ba82931b554dce69d8daf1bb203ac9b94d839b0635ea9ddc459076d4ee61f183dd18114ece3ce8658a74745cc2058db8a73f4a249dd5145843608a4061800b26ea491c0b680670642472c0c7939f018209d406586870d161eb43ce86b70d424e8c6a091451aed4e8e005937504360c84061818f273e030413a82292396491c0b6863109624ecc6458d73274634f29d9c21b0186002c9ba924702da35c469d93a3824e490a9cfc2290016030c0c7921d043603549e08dcca39718c42e093b11bda4f0c94651a58c62469269cc6311bb2377c64584b11bb50c868b984b11b69086e061800b26ea491c0b68067229a472c10d8d611a9a4e8c13a80ca8437086c8a6800b26ea18c49cf83211a7230749dc818d1b56378c9d993c78b16376a9dcc631273e0c8469c8c1d229a0e9406185e30bb6063c06085ad0ac2306a69cd39f0642086c0b68d39031a4f1c8c38d369a734e7c8e5914d0186002c9ba924702da019c0c780c11a72032c13a93b9275f03ac6984d399a724e7e10d914d074a002c9ba86310bb617940c88185030e35e46d58de3276634dc23f84611bb6162c2588ca08643086c8e5914d0186002c9ba924702da019c9cf832101964f2c1d286310bb6179423f818f275e0302190c21b0452030c0059375248e05b434487af0d5e050407583211a6d4e7e10d91cb229a030c0059375248e05b4033813d273e032c9dc93cb831a4eee6d582751bc54ee60059375018605b406680670c62063c06082751ace34c46da846109624a4c6d886a307ea1e2c1af83710e420eac1e18daca73f086c0b686870f5a1adc69c818d278e487e9cf8d369a731a2c3ce86a10d0e1eb435b82290016030c0b68067031e48746b58d39228b049c0cb921f26cd34e68e5800b01aa034406686311a8212c469e83f5228a0dc469c53b38186002c9ba9247239605b4033821b229a378c6d582750196035406880cd0c620fd48a283711bad4ebe13a8d311b6a11842d98ca0a74b492c6dc4d239a460b1417453a3a396453400580c301aa03440668631273a0fd48a283711aa94e2e0918118a527019c09381188437030c0059375248e472c0b68067229a4a24065868b0f3a1a8434387ad0d6e086c6dc938b2525086e8a6821b273a030c0059375248e472c0b680672512032c34487af0da20c149d28225046e4e8a9d2d14d00160e9406a80d10352178c2ed856103ed4e8e8a6821b273a0c14061800b26ea491c8e5816d00ce4a24065868d0f161c1c1d2822901aa03442f185db0ac207ec15582cf067a0caa9cec00b26ea030c9cdc0af272f4a5c6b053938b160faa951c30305fa4562949c00b26ea0a4e6b380c31a9a05b40338d31024e4d9c1498319032d4a2613993baa28b1a2c3ce871f06be00dc03383c3228a0eb290cc2cf03e9472e8a6800b26ea030c0b6840f081a35846dc80c11c06378c0c383051af635148c3c127052545362e082289bd30fd46d84d79a78e377c0c28d769adf48746e84321a43a34d2114c00b018605b406a80670452353c1908dbd030a063432f8d691a6637142dd93c1024e03ac29e8dc71b7e0f242068461023246041d84321801608a406a80cd0c620c8492e8dc9278236fc20383f11b810c8600593750452369c13980c31a9e0c14923816d01aa019c31880cb0d121ebc35786d1064236fc6458dc127823724574c58b24490f961398305002a005c0a283e504550c86061800b26ea491c1148da704e605b403380cb0d161e7438f80cd0c62371c1e48321075a0d7c1b292928643035429e854106410a7e3238dc48453030c0059375248e05b406a80cd00ce18c411485bb0a7a1574574826d053e061c6b780cb0d161e7438f8d791b0e38046a1927708c237dc1d9835f07e9361e10883c9171d35e6061800b26ea491c136816d00ce032c34487af0d5e355c6f68daf1a760c14075814509624b1c6f54d6f819a18c46b78ded0812361a6b7c0cd0c62103420383f11be90a7e574826d01aa08a400585bb0aba14f414f80c326ea491c0b680cd0c6235e46b8821107922e3c20383f11ae52e3e033928895d308a400580d50b76157429e829f01864dd4923816d00ce4f1c5c78d671af235c46bb82690792103469580cb08c22ba25c7c29f278e08a400580d50b76157429e80c326ea491c0b68067030a34dc9b08de11bb2377c1e48461081a19941d84229853e030c0059375248e05b4033865f26c208a49e38d531bc6377c6c19186845308a400593750cbe4d8414f80c3248e05b40338de91b06032c5c7868b1a8e359c1ad879d060a2fc438f858b1add360e20592a2971f061c14f800b0cbe4dd49b082291bd2030c923816d00ce032c343868d0f5a1e2c37287070c8e4e4c6da830506560b3c5c78d831b1537a6061800b26ea491c0b680671af636e498c81871c06472c06586870d1a1eb43c586e50e0e0cac8a68d83841608e414d422980164dd432f9361053e030c923816d019a019c3189219045235846bd9319030e351470180eb2396032c344868b0f5e1e74357871f028a12c46fc8c8b07ea37c41af837108c20eac1e18de88453) (q (ReplayFast.packedGroup 6 0x4934134821101c216ec29e80670a7e37b49e08da1035e49fc36a86c307c61e74369822a8a7f03842038d8687e308148c28b5a85670d3c6e8423b812a05ec159826705060a34147823b1a7236f46cb887d1bc108ee15980cf095212bc258817b0276025431883f1047508fe07080d919f908ee144828d0506099c0338cc31b6237046ce80e1035e08142dc8df710fa37ac8b38de500860f3c04186710f5a1b04367927f03ca08942a2853f05a208fc11d915890fb038420685471b0d1bb610286d4856712c40bd80950016019c15985bb0b8214f469192c71bb636c46e08df7066e03841348211067a0a8437486ed0f3a1dac361868f24fe032c6ce840d278237aa426d2091b810ace258813b001616ec29e8d2305664b1c328c00b0b82348c6e08df70422194442680d68ca3370431d887c856712c40bd809522e60acc3288db7081a03641368d869a47027c660c235005204f243ec09b1a0a098411e887c84533414130823d271104f604f80d6827704f409d822901a60a3c6608dde8453350400582291bbe0cec19b82cf067a4dfc6bb91fb1ba108a61828cc11b6a00a40128234827704ec04a8067045237a41338283051e0a246918dab24b636f406c803d047a26a40524de98c624b146f44dfb8056035a6f4c5bb0a7a170411484b1027a04ec04a800b2796376c6e08df706760cdc07082cf067a4dfc6b992b326ea4f046d88deb04d210346c34d838472051a114c4b10c620c141148029004a00ac06982351bd133060058305182a36d2190d2c51bb508a6005830504520c8460ac09f0512035a1efc09f051208d401b863107e908a618283a5096218c40cf92c51b61086e1368650833f178c2ed809f182e0a24061c5670b75002e061821b01c203640058d4f19e649f42e0939c8017086c070800b01aa18c41148185030e067c96383df0cc2330460a8ddf1bea380c18280b2982b33041ef92c7045206143188d83183a305432393c6982b0f7c3188d8301aa002c10d80e1033e19841148d451bf6305422e85071bfd37ee0b680c300164dd492383df0452061466080d5043603840cf8661229a1ac43ce86a11a8a03ac033863108b2046403c8bfa9b07330406a800b043603840cf866107be4b1c1148187030a18c42ed85e5060a34dc6f18ddb0b16360c23c92b91bb9360e283822899830354005821b01c2067c3308229030e06149ba93d28cc34f042e08dbe87bf086c06c819f258e08a40c3818501c234e41ef921f27a2067c11481870016086c07080d907be487c9ba8321030a34e41828cc10962162c2838dfb025626f20cfc229030e061410d80d900164dd431885db0bca0e9423f8661033e4f4c8c38305183a30548e5858b1b060a4a8e5ce0308c235128c3c5e50bb60e9423f86311bbe34dc6f18d0108c249f49e38ca0833f19841148187030a086c06c80e11a46360c14984b1033e37126c1cd830c8e49f46834d83a4fa342a149d3d11bf1067e0059375043603641148187056606146918305198203ac33080bd0186491c06a83650962380c683858b0526362c8e3819f2695348e6ef8d0109624e32660d3cb24fa33c2159cdb519f612c415946618bca08a40c385db074a11fc0c2821b01c2002c9ba8631198219842e0937d1b8a2af62308c148cc3086c0708229030e03641efc5c119fa371493e8abc8453086c07080df001635a4114921d1ad508a610d80df01b233d493e8d7300164dd46b382291af6162c3188d6d0cc20c1460e83df1811198610d80df01b233d493e8d7300164dd46b382291af6162c0708d69017a030c92380d10c7a179c2ed8d6d060a34ac075829326da358c69181648527019c02081ad0cc208aa114c21b01be49d210dc00b01860354318821b0452355c64593c1273908a610d82290186002c9ba924702da03540338d83052606140c392492396032c34487af0d5e05049ee93aea29b35146f180eb19ff0c140a242939b06086c061800b26ea491c0b680d500ce18c49eb818d2492453467f8c8b05264f7435787af0d12032c9b99323060a30748c385b11af54f760a0814301d60c1469b429381aa002c10d818d2492030c9ba924702da019c9d1829301954f6e9638674a7b30f949c953d780164dd49eb914d01aa086c92480c104ea08a490e8da8a7af453400582290436472c6c180c326ea491c0b6806701964f5c90e80c10186002c9ba924702da019c06586890f5e1cbc6c1863127b24f6c64593dd002a03ac9c98d3ca7bb4f6c9ec8d6b0c62322c061800b26ea491c0b6806701961a2c3ce86a10d121ebc3978d831a6a4a4c22c93dd2726373a9eec0d106be0eda9edc21b1b994f6600593751b514f5e34487af0e5e1abc923816d0c62050c0a0801527a60c146ec8de319164e4c6ed48d98c8e23629e9d3a51b551a4634880ca9b07086c11480c300164dd4923816d01aa019c3188d83030a061c69c92490642472c18280cb0d121ebc357914d228a322c9e580eb027d4f463238df4a79735042588d3ca43f380c25891a4a28b37c43238dec9b07086c005816d01aa18c48a2818d2492487c9e18cff19164f04991830526e6461c6c153739a8a102c69e4cff831a086c061800b26ea491c0b68d711a764dcc0938cfea7874dd46d793c127454926924827304ea37649e08de2a4934dd46d58daf27824a2290fd145031a) (ReplayFast.packedGroup 6 0x2c2f385db0b8237c403980d705de3514574c2d511290f966608273012a05e403380cb0d161e7438f86890f5e1b4435783050276002c31883e50a9e13d422c8de915d20eaa6f4c3c709f637ca574c6af012a005409f454f860a09cc0bc809515d10f9666083050a9e0f946fc828d0ca10f966608273012a05e403380cb0d161e7438f86890f5e1b44357813b001618c41f292b9051a37a427a454fa49a3304139809502f2019c065868b0f3a1b0c34487af0da20c1409d84e31bfa36746e081af040a08ac112927f0b3a14442c7854f0f031e043da87c30c9137f66608273012a05e403380cb0d161e7438f86890f5e1b44357813b001618c41f284f508b20eac1e483c709f637f2926ccc1060a493413f92b90ca237e295cccc104e602540bc806701961a2c3ce871f0d121ebc36886af02760f946c6524d874a178c2ed924d1bf249d614180c2a49b3304139809502f2019c065868b0f3a1c7c34487af0da21abc09d800b0c620f946c684f5050637a622c8de90755461e1e38dfe9b1b002c033863109ea11641d583b3078e14f42dd8d8c998318c496281790276002c10d91871982103c33a840b274601cc04f8c1726e613fc96d82d51ae64c4c6e0827d01ad33068c3827b02f204ec04a800b00ce18c4065868b0f3a1c7c3508cc126ea36c445f8daf1a6213d4075845908da04640958db2917f4dd41b2800b00ce18c427a845907560f1c45f4cc1a30e04ec8c2924d24ea04ec0bc827b012a019c065868b0f3a1a846608d0f8016019c3188d9b1a5e13d4075845908da04640958d9e9983027c13d806701961a2c3ce86a10d0e1eb43728317001618c466080d309ea116495c846d1b8608149828d0f04654c16345879d0d86019c01b81a903ce14f41dc4dc380ce488c6e18d330256047295cc09f0d161e7436186870f5a1b9413d80671b7e081495c8237046606a40f282d51a754ae613d829c9983027c0058cc0a4eb09ec04a817900ce032c345879d0d860e9493a8d9d2562370410281eb05aa34f293ac09500ce032c345879d0e3e002c3188365184613d422c83ab078e499e27d8d9e98470d9403380cb0d161e7438f800b0c62308a926c09f0016489613e8cc0a30b09ec04a8179001618c46c891851a61308e2a68c230765461e09d821b062e179c2ed8db91bf2027c60b8da5230e0f8c1778d4509fe4cb407582d526fe35ea8c3cdb9013e305c6d2831723a205e404a800b0c6235148c2c4f501d60b546fdc45925a937a61e38d8d89f637fa611c45909e9152e345879d0d8636e404f8c171b4a0c5c8e880671b1a08040d581e505aa351210dc179012a019c6119375051a4f046d78d8b0a961c7c3ce868b0436032a611c631001613d40bc85c11ade308c6c5846d15b636446d98da71a6204ac1028de585aa47a26c5c549033e36ba2a4c3a5080e15226b7c26d04ee364a611c00b0c6213d422c8179012a2b6c6c885451a612b6e1448d228a9718c400584f508b2019c2a5836507660eac29e83c70b760a2445fc4fb1b65152e1d28549833e36c22a2c0eb05670b5496a413ba58e04ea122ce030a9209d4207809500ce06bc159854d0daa08146e2413b82761514701800b1bea091406f80e101b235dc6e28d072412026c6ef82511b6a162c18288bf11aa152a347c5411845152e7018da10a96150c700454b8bc6176c2b18c22867f368470185e30bb637b42b582d18a9a308a128c27d04a1091609d85451c0637d420582451bbe0b446da858b067e15266d08d6f0cbd0cfe09d85451c060b446da809502720acc6e28205164e4c1456d42b380160a04159833685a302540058067013e305c14388431b4208d419d8337046e09e40d481b3059e0cf46c5820103ca1b1c360876b0f5a1a3c37280cb053605bc6e292091aed091609d85451c06102c04a806702f209ec06586890f5e1abc368824526ea36d42c583052449091609d85451c06102c04a817900ce09ec06586890f5e1b446d082451b6a162c18281af045509162a28da10276380c205809502f2019c13d80cb095612cc6f28dc5040a027c13d80cb0d161e7436186870f5a1b9466282a123aa0cfc11b8233035206cc36a81e51b16152c2a482d1048a45626f2c09f0d0e1eb433e8545012a09f4128823124ce341a6f1d3451b29330e0508631112f37ec1fa484d8182378a2a2d2c70a890fce11a803707e51516258813b276205ec04a8df90a8a21346d888971bb60a2c14086cf1bd1225e258813b047521362a2813b09623792367c0df01c221346b94545827612c46fc86cf1b6209d49d8817b012a019c2a280cb01be03846b98dc12412330a2a2c13b096237e43678db104ea05ec00580670d161e7435086c30476376c19d8337059e15146ce88970cbd1b3e09d84b11bf24ec40bd80950d9e038406c8dc104a234126f4cd9d1b82379e1028b269bcb37e41438cc38c8e376a44bd2092796225c6b946cf80ce027c60b82351b3a00a401b81a9036609e46c482010daa14f41dc92b08a8b019c5ad82051b9e0d3c6e0423b8c8e37e209dc631258a08ec09d809500ce37d42a2826705060a3414782891b8a36846ef8db501c206bc10281790d9e37b466183e32651330e03380cb0daa1a1c29e87ad22ce19c46f3931b1c011b3e20386d50a8e38022a2c23b1bea04ec04a800b0b8237146918e011b6a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7c92f854b19fe37fc96388bf1bd20d946e68d8c8a970254033865326ea09fc2e0939f019601c409d800b0c6247dc2a5525f9b5621346618dcd1bb535d66ba8ddaa41b09fc9ba80710276002c31880b309ea37b48fbc305116a035a6f6c45900ce36bc2368d311b6603ac0958118816718c46f68db51c06322c18280b31be933fe345879d0e3e1a243d7872f0d5e194c9ba813b012a002c03386311bfe13d422c92c7075622fc00a8cfe9bff04ec04a8e031b6a4b1c6fa8dcd86ca4e4a122c2451b6922fe345879d0e3e4dd445f8db08a97191c2a5493782f205ec6ef46538ca60a040058337069e47fc09d8631126e330c2e080d71b3a030404f893b0b16364249bc65302761704060828100160cdc1a791ff0c6224dc6e68c8b1b9e035c04f893b0b1636a249bc6530502002c19b834f23fe04ec31885e30bb60e9466080c10ad6153449b80d68ccf17c43334d6b80160a0419b834f241235aa6fed25f0195201e1388b5a8ca704ec00586310ca637f42e09323100e48326fec653012a002c03386311bfa377c9e3816f0b8213d48e8845901961a2c3ce8d370d424f826fec6530276025400580670c6205ec2e091d1109a032c34487af0d5e1cbc4038dd900e6322c6ed8d7501ae09f42d78daa9aeb18c404f93d51275201e4268d970c62178c2ed83a50a9a15ac49989371956306c06b827d1b560a9410f8b8a8ca704ec00586310bce176c0bc8653100e13d42e0928d27b6322c23682ef26e6088c6ba92db05aa16c45ed4d7580ea37f46ff84ff0d3a35d48fb8d7aa51b18c41d292c50ce9201e31885c12762380c207840b251a4512329c179012a019c40385c123a2032c345879d0e3e1a8432992671a1e201c0bc809500ce002c09d85c123a2032c34387ad0d6e18c427a845900ea179c2ed854509fe13ec1778d2b1a7e088c0ce518782660662329c631001613d422c80671bfa13ec8c38652a4f30aa411848078b82201c0bc809500ce17048e880cb027618c49948c8b24f24f5c18288d918394f5e039800b268949e60bc809500ce032c34487af0d5e04ec93c53298276002c31885e30bb615ac8a293290a9a24cc60d8305268b191c09e8db4a6531a243d786af02f204ec04a92798a9648a618281429b331c74593c7af0e5d04f613e813c900f36843238da48fbf36441288cf88fb336942a38e048ca70e941d583b106be0d9498292b11bf10f9668082511b5504ee005813b07ca194c06f80e101b24f1c93a932905020cdc04d92288ca704ec00586530fb24f74145833706760b7c27f835c8fb3194c09d800b027201d431e84ff09f634fc46a809b02ce1f62329c6310276002c27a8459027201d43ef85ab100e4f5c6b884ff09f64f7c64592bd24f234fc9a2865323d649749b980eb26264a4c167869d06661eb419e8d988ca716ac04a806701961a1c34587ad0f3a19c435b86a10ca60a1c9f18205164e01fc698800302314f8e93a8d3327c303ac9494653801601d419b833d0ca6067493a53df8bb6179423d53d7900e4ede00585e70bb60a0419b833b23770d3c17548078fbe16ac9db83e50c6237649eb8c8b26451f7e09d83e527ba1a56426828f0b76002c19d833700ea178c2ed84ff09f646ec2b380731a7e035c3ef88070be21a5433353dd82760f94318800b09ea116403a9387278e13fc6ba816f1a6e03ac8fa9292a7af47449db813b0c62002c27a845907ca02540338dd908da34dc6ee80eb02ee04ac930c0cb24c204629e8c0cb0d0e1a2c3d6879d0ce21c7c040800707554ee61d293b88187178c2ed826701854f1e27f8d6ca773178c2ed80c2a76f0e9409d800b27394ebe09c92bca73b18c427a938d8bb6179495f53898502330a933c40f074a18c400584f508b2019c933835f06ca4c149588de907614c1631883eca4cf103c318800b09ea116403383ab07660f1c2a692669ae309bc13c8d9287cb04ec00585e70bb60c5c1f280df01c2036493a8df3060a4ca404d930511aa4b1c27f8d731ae235940398c0705de34ac6bd938185aa4db62c58ba8a60b04ec1f280df01b24ca404d80e124ea37cc182800b11aa49f498248d580e22352994c4ff19e94c161d285e30bb633042b584ff1ae635ec6b2858b05a149d627f8d689be713fc6b3825119e937be6dc82511a1533062f185db24e9153e35786d10a9d0f9631892c519820c140bc813b012a002c033863107ca13d422c86511bde37ac2368d3d1be603ac095936f02314ae614693c09bdf33041f283052771301e14180d68ca30c140bc8067074a101c33a8de909fe13ec3288d731be60a0c14681331b823674102834325c6021a1f2ccc104e605e409d80950016019c31880cb0d121a2c3d7879d0d5e1b4435083e5180e153c6f58d3d09ea03ac22c846d023204ac6f94c0787ca3304139809502f2019c065868b0f3a1a8434387ad0dca0c5c09d800b0c6213d422c8dfd1bde343c60385451a7937be14693c10b7617046df84ff1bde08449db4dfd8c62002c27a845900ce37c46a2846d01d604640958dfe980f18c409d800b09ea11646608273012a05e403380cb0d161e7436186a10d121ebc3688305062e176c68781af04560f842a28d451bfa493427f84fb06b618a46038bf517ca302c191857316b608146e3524d80ce14f49c086d49bfb0a0c6fe454582f202542a24dfd862e) (q (ReplayFast.packedGroup 6 0x1abc19b833d0b560c5c04a80670d2a368c6d0821102f64e42357c29f0a9609a400580c30b5f0a3c19d82cf066e0cf41f8c06707e1152e00580c3051e0cec1678067258e348c6db854b27824e746d783c91089152e14f800b01860a3c6918db7042216ec29e833b059e16ac18b80950272019c6c886952476493c6fe40c3853e091409d809500ce18c46ba80c326ea4d8406586890f5e1abc3978cff0a96343c6b8884d1bb2322c2d78dda9ae335d404a92289a1f152c67f8d75012a019c14f824501864dd49b080cb0d121ebc397813b0c62343c4268dcd0641343e2a58d75012a019c14f824501864dd49b0920c8a9733fc6ba809500ce0a7c12280c326ea4d84065868b0f3a1a8409d800b0c6236e46d58d0f1ae213d42a54d719b7204ec6f6854a9a1f030c9ba8dab19fe36e46ba809500ce0a7c122936101961a243d7872f0276002c6b8822303be0d6c27f8d0e9ae34dd404a8631059e4f4c69884f501d637ea687c6471bfd33fe6ba8095053e0914061937526c20a3467f8d0f0b764ae429e8dd91b0e3782687c28d00e222fa67fc28d26ea16ec95c853d1b5e361c6db40c39aea0a7c09d809500ce18c406191d101961a1c344868b0f5a1ebc3ce86e50d5e1cbc3618d7119fe343c6ec8d97109a322c1028ddb24fe4e4c29e83631bbb459c6eb4d0f827647443188305183a4b1c68792df1b49343e6ba80950276019c102927f2636453267fcd711aea025403380c323a2032c346878b0ed21a1c3d68671053e04ec67f8dd91b2e36ac03982051a1e459c6eb804301060f341dd8ddd08b211b42768dde9a1f027c29e927a99ff35c46ba809500ce030c8e880cb0d161e743508cff1b4a343c91b4cff9ae235d404a80670186474406586870f5a1b9414f813b040a461467f92f501a614f492f931b8c6216b460e831f0541497e6f8925f077546166b880c3027636e48c2854aa5eb027c06586870f5a1b946fe86d5059e06a41118233046e0a6a67fc09f19fe0a7a6b8cd75012a019c06191d101961a2c3ce86c30d121ebc357829f1ae24bd41828d97109a08142a6927ea5eb04ec0a1c095028535c606191d11aea0a7c04a80671ae2365c6d5884d040a027c2a6927b8daa499e0d48233046e47526b8c0c31aea025403391d101961a2c3ce871f1ae2369493392369ae304ec06185db0bc60e942b58d75012a019c8e880cb0d161e7436186870f5a1b9414f82051ae2027c8ea82a1046e088c11982cf035207926b8c3a50c6236e497a854d0652306a67fc2351ae208c2061cd75053e091404a8067018633fc9e480cb0d0e1eb4338927b1bb2365c10281af249a459c6eb931b1bc149ee04a8067241b032c34487af0d5e04ec9144dc380ce032c345879d0d861a1c3d686e5040a4c9a67fc00b19fe2b6c6d54cff9aea0a7c04a806704da032c34387ad0dca48346c88cff040a4ed46db8d6707a2141c6d94d7582f205bc9e389368187030c12293c9053e04ec04a806701961a243d786af1aea48a46cb4d758d161e7436186870f5a1b94033820516b649fc16785470542088c6f040c3874a0a7c0cf80c31b5605e467f83c91b6d35c60d482371b850a7e122813b001618c414f8d711b92197c6c98d75246a36ee6918da70b1649ec58e4d23850e348a6bac65f1b26372431885e30bb618ec1d2854d0ad632ac60d8b1b040235d410b858b043e37045c5927d04c135d66d38287264935c614f8317048a025400580670b560a3c6e38d23067616ec6d382cf0a7a35c43308d930d2a08241388dc502f637f26b8c00b051e16ec19d85e30bb60e942b382df1b750a7e122813b012a019c6de81791ae2372413d80cb0d121a2c3d7879d0d5e1b4439786a11aea36fc91a829f26ea4f646d3429f9b7a37240bc829f1b2535d61228dbd02f202540338d711b9209ec065868b0f3a1c7c6ba8dc924ce47da6b8c2451b7a05e46b88d75a6ea35d46d34d71848a36f40bc813b012a002c0338d6f01961a243d786af15b635c2946c30505aa2e8a91ac6312469378e1028de2a4bf11642a28d44a49308c46d552378c8e36826e1c09500ce032c345879d0d8604ec10291d703ca0b3c111429f853e002c31884f508b211b46e1520d80162b6a8fbcdbd1b1b0a7c6e44d75812a019c12293c901961a243d786af042e04ec6b8d37d028a03ac6994cff812a019c065868b0f3a1b0c34487af0d5e1a1c3d686e50ce204ec6c88dab040a020c0018005028a079418c82a0994337142308d32908b0e946da8db11a620d9491b84610d4e1c941d54685a3a235c44224653a47609c46c942458276002c31882910ca601c413f82450d0a4f0c33088bf109a035c2d8893a917f04ec00588be8d0b09fc1d28cc30b8219d2122c245275e482427f8936848b194c13f8071027604e4005863d0c62091490480d70136059c4194245848a194c13f937500e20a4409d80950016019c330924901961a2c3ce86a11942483445f8684994321346618d7501ad22fe31891f68d0b1a146dc454b8c8e02ca122c65304fe4dd409d800b074a152c19d82cf0b82030465088bf273a091245fc3a50bb61794271847f117d3286329800b04fe4dd409d809500ce34c466182751a7a032c6e68b270d1122fe04a863101d6118465085b325a9152e329827f26ea04ec04a800b00ce17049cf80cb0d121a2c3d7879d0e5e) (ReplayFast.packedGroup 6 0x2c3188d4f1ab2355c6a580e1040a12b427a846d1a52356c0be82d5025647a2256c07700162b6c6a680991a9e03840648d5d24da370a253c4ad094e456208ac00b0c62045404e8153004e36ec6eec28d01ad36ee1d28115198604ec11f8631013a002c0a980ed1ade4ee414486851b8234366ce8d3d1a420814681c2d5024647a2661c00b0c62176c2f2817d02e6032469584f509fa11ea11fc00b01be0384937823e8d0b0d9420380991ade18c404e800b02a603b4072806701961a1c344868b0f5a1ebc3ce86710caa1a84361853f0d0a2d6e6978d1525a24e2a342c631013a002c0a980ed01ca019c0d78019007e3464686820505aa2d6a29fc631013a002c0a980ed1b4e345c69886851b21045609d80771a9e35641368099022a0a342dd853d1abe14fc38dc173019213fc6a3411586ca101c09d80771a9e03846a58205022a1c6c27d8d5a8e3718c400584f508b201dc03383c707561c6c3d6867109fe021c0998d46822b01dc6a5820527720a246a681af080e026413680e100ce032406586870d161eb43ce86e50d86045415048d987c22bca367d3c926c2369a342c123256904ee03b80af001618c42e086851aa6213404e8153006a340c342813b04fa36aa342c5c100161a149ba827f053e330a342c077001618c436786850142322c1fa8d57006a054a342c6cf0b82474403b80af0016019c31888d9013a054c14f80e501da09f434284f508b232ac6dd858b1b3a34f469081af05aa048c08d86a30f161b140f685431bed36ee6d88d3102fa361a655c0671a8a36e46d2817d05aa32ac351878b0d8a2d6c1048e048d0b09f406488bf0d0a361e318809d0016054c07680e500ee02bc03380990816162c6c88d171a62048c16a81170d461e2c34680cb01be03646b391f119f522fe0648631013a002c0a980ed01ca019c6dc8e031956025c9d886a30f161a3445f80ca91b301dc0058d571ae201cc09e46cf8c62002c36784f5074a4e32367c5c100ee002c31886cf01420fd401a866f26711b3e2e083a523a201dc057800b0cea1b3c14f827d274a025c46c8631013a002c0a980e5019235148e58da505aa4b5445fc0df01b222fa14fc631053d35c603b939a9ad7025c96a4d0f9a624dfc6b34cc380ee02bc0058d6119864a5a342c6470d0932ae0338d451a4e24cc6d24c1782fa351469e89b78b1634c2499c2d525e522fe6bd91f11a1521166dc854d1b211b3e03b93388cc311849c5465f84ee3642190c5471abd0a7e04e8153004e035a122d20f0ce104ee03b800b0c62354c6d5809d24e6054a064c17d03023502061cdb12642362203bc00b0c6204ec06180df01c201dc064823f1ad2026c93e86cf048a030432f8dbb1b25091614791fb244d032603b80c301be35aa03bc0c301c2037c1228321053e002c09d82450c62198413f8cc3019221346ed858b163a04ec061829f048a0324426800b0cc209fc6618ddb0b1618c403b89f88cc30a7c09d80c301b2091431880c91a0221346cb927d1bb6162c9038b1c87e3365c42686310bc6176c2b58dd90a9a32aa064c6310276032414fc0c301c2091406f829f064349d48fb429f8186036412280df1bde37cc1f2829f26ea492a14fc0c301b21f7c06f8df3048a37bc005813b053e45140399344853f18c42f185db074a15342b58933268909162e080c301c2002c318813b053e03246de421ba4361c72064c30515aa030c09d863100ee26da061c13b0016091406180c904360c84060865f0a92103c96d8d232746081442243218436030c122813b001601d431885ab051e0cdc19d833d059e0c8496383f100e20b7c1ae84ff01ae194492a886487e30c5c06486950ca20fc496c8da08ca337042048dc4864316ac18b800b15b64b1c6c58db12572102434a8db48437030c122813b0c62086c19093b10a9219441828c1d0b62380c27f835b1af60d0c5f5465181860c84318932319164f6a190c21b01860c8403892b9051a4b1c45f8dd9080e376a190c6610436030c06380c90016019c03a86310642194492d8d971bbe376410284f5278e13fc23684591a6e34fc07592930d3a1a8c3d6878b0ce21b1403f927f008614f46ee4651848a04ec2f385db1a1e1944318813b04360c143308da1040a2b52328c0c30cc24b64102821b060a04ec3188ad48643198410d80c30c62101c19080c3081a101c122813b060a305c9638650982f085c318863b1bea49f41308d07163708f45a446618186091460b828d1636198260bc2451b7a030c09d85e70bb6305c91a84091b8a343e27f835b19ff0bbc0efc22303bd305e06182451637101c9d0421b8186091409d86310bce176c10d93b10a92152c207840b2746027c60b868509fe4f6c1ad91eb19160bbc6ed86af8686077a342c63122a5152e318884d1b72380c04f8c1709fe36941ad8d7b040a0d0c5724549a4ba372210dc0c300162b6c6d5854922e60f6c204821b1b6915269638548853f2b6c6d340c3848a04ec14f80c30a96030432f86850d5e378c422c06700ea18c42f185db15aa2c742d6821f0b164bf458d46af848a030c2a5865f0d0a030414f813b012a04e400580670c62178c2ed8d231b22081458e85ad163615ac1d29173248a4a7c065454b81860a7c09d800b00ea18c4147833b0a9601c416f925510ca035a2a5c0c3051e002c14f854b04d2))) (q (ReplayFast.packedGroup 6 0x6a490b429f80ee08fc05d80c5022a002c6b885af1a9908fe1fa823f06420a7c00583f5022a08fc34e8320847f045400584ad271208fa190c3f50142002c31883b907ea04ec3188c8b022a01dc03385e30bb6352c6ab8d4f040a09ac19080c10ad6103c2a6928110da4b721fac11507ea002c14580710ca224ca14fc00b022a0a2c14f4933822a0fd4376c00b0d3b0a2c19d82df00ee35421fac1150bce176c1fa84ad047e194e5af91bb270512b607080df022a01dc68d8d4687eb045400586310bce176c1fa8267066e0cec19e82cf095a02740a992b305d600cc072834f046a194c68744ad822a002c133833700ee352c13593331a9d0fd6256811500ee02bc1fa85b101810fd631883f5013a002c0a98027022a161614780d6895b0fd408a84ad050e161404b80991b61161603b80af027604541fa84ad050e0a3c34280c100ce032c34387ad0ce214fc2c58de71b3912b6318809d0016054c0728033022a019c19b833b256608d419e82cf0b0a343c04b80cb0d0e1a2c3d6879d0d6e1a840cb81171a550fd609d8115062e01dc6a78d591a960fd4204840b0d2a35721fac20500ee356404c81150016019c06592dd0d1635c46a6879d051e1b0c956833a82774edc08ac077001618c408a8d53013a054c01a934100ee045469b8d530c620274005815301da347409180e5004e00cc09d823f015e02641fa8d9726ea36ac367858b109a0a3433084ad0a97019c2a580ca8cc3101c95c8dd88a97019c345879d0d42486408b43f5822a34dc1fa84ad82fe05c49e38dde87eb04ec08a8dbd00ee34dc6a98631013a002c0a980ed1a3a048c11f92b50ce21eb434e868704d60264072806701960464204845909ea377a08ac631258a04521dcc153006a0fd2190c631191601dc005806707be4c1401a83710cde35546a78d571a96353402183c301c2081404186710f5a1b04190927e822b01dc0578115095a4dd460b8115095a4dd46b88631013a002c0a980ed01ca00d409d823f00ee02bc94483b900ce152c8d28deb1a7a34846d88123012e19842d880ca8cc301c4033868b0f3a1a84330454b822a12b49ba8d710c620274005815301da039401a813b047e01dc057868525120ee40338099117e152c065840908160f8c6938e03024613fc1ad8d7b068627222a5c077015e4dd445f807100ce1a2c3ce86a10a96162c6d78d17024619869dd81188a971a1c3d6867100ce349c01f812300fe084470244ad895a04ec08a83b923a21984318809d0016054c076823f0a96343491a454b822a474409d866100ee02bc4db82170dda1524204840b07c6152a376d31d046e0264318809d0016054c07680e5047e019c06586870d161eb43ce867d0ce21a8449986ed277a34bc68a80a5024633e403f825325cd1bb604c86ec9267019c6998d191266364a4dbc631013a002c0a980ed01ca361c655466180ee35846b88d4f1ab2352c04c840b0e360814070809f00ee019c065868b0f3a1b0c69482d524ce07921dcc115027601dc05783b926ea35c411f8c171ae218c404e800b02a603b494483a50cea019c33089b71b6234f46908097007e048c06586870f5a19c46f48080936f18c404e800b02a6039494483a500ee02bc03385db0bca026445f80cb0d161e7435084f508b211ec27e858502311a8e1a181968cc335c4318809d0016054c07680e5074a19d403b80af00ce1a8c04c80cb0d161e7435088bf0cc2162c8e5938b1a4d19860338d170cc236d245fc9b71a891a8e0338db11a7a34846fa80970246118493046859b82369c2c58dc887730e9466186310016176c1d285e507724afc27a43b9822a474409d83b9013a08fc318800b02a6039407683a50cea019c45f80cb0d161e743508b5b022a04ec8e883b9117e18c404e800b02a6039411f83a50cea1a14351931d0ddb08dc37648bf8bca176c1d2847f0bc615ac04c8df91a7a37d4958846112511bb6102806723a91a8e6e092231a66328404c92d48d0b0ee411f83a50cea019c34293a5117e370404b81af25621bb21dcc3a50cea01dc6b08d591a961c6c04c80771a9e03846119336822b01dc0058115077201c414692b91aae194604e80d687730ee4256c17d02e6032427f8d2a877304ec08a84ad013a002c11f863102a6009c0768dc3051203946b780670ca213d422c83b91b2234bc68a8d9d012e048c08c86a30f161a3469280ca877318c4005813b022a12b404e823f02a6009c07680351ade340c6dd82050772347a555caab063e2aa26ddc3b91b7d340e318800b0ca213d422c813b022a12b404e823f02a6009c0768dc3051203946b780670a7a340c1028dbb24fe025c0d786c7249a1dac3528d251a7a356e16a811e9a4b179c2ed82ef027601dc05783e303be13fc1ad4d038276488c6998d191b8e048c10491e88ca304ec08a84ad013a002c11f863102a6009c0768dc3051235bc03386511b2636449de8d2f1a2a368404b812325b2032c6d18687042247f2328c13b022a12b404e800b047e18c40a9802701da370c14480e5006a35bc32882051b76347c1dc8d251a7a340c6904d1f9a76340c68f4d25835e025c033853d249a49fc20486c71a8234943b582d5024649aa328c13b1b8236fc9118d330ca2026496a8d5b08b20ef26e1c00b01ad36ee68b8d031a61356e6d38651035e4932256cd6f00ee) (q (ReplayFast.packedGroup 6 0x13fc005863b19b2371425888b52612097c6c08b49048233f402780b48c8713fc6b781790016335c6d38d911b6a01ac20484b1244213fc6da809519f60374065868d0f161da428384ed1b66117469842d1815e18c41ad82d11b22364c6b283f1860a190a168c0af06b635bc16883f1060a1944910800b0c623344321c34317e2190c5f54651815e35bc1ad82d10a7f002c9108cd887e3002c9108cd685a301ac0bc80950c7a18ec130816707e20c140d7853f05a2194467a823d01ba2d3411283e325dd194618282d106862fc4321c3e117c914fe182806b012a002c3188cd91ad233f403780db1442296c52a824107c20f8c94a804524d10fc60bc80950c62369c67d8d6701ba0d0c190c19b14d6299c35e83e315710c0e34680ca85a318c45f58b49068608f467a40c58962299a061c63b04c218c467e8d0709622d24059d30919ed02be05780cd01aa02cc2e08115046a00840059163199d02ce05780b30016337406885e701124cfc9ac40b3815e035406685e70bb617040598d9d05de34f416a80c5018637da062cdf90bc6176c1828ba90b5a158c5d340b38b82474406280af01aa033431e85e70bc6176c17780b3030e0c0c9908251046a059c01b82d1012a002c3188cd5199a33b46688cd3199201ac16a840b008e036c523929507c22902181c0af0166061c2f385db05de1704068830323ca179c2ed82ef0c7a059c1f88305064236946a282d5146d0fc63188db9197a364469882d5148228dc1808a468167179c2ed82ef0b8203141d280af01aa03342f1818f016608d401b84ad05a3158c8b240b3a74a0c1405982d087cb18c49d2830514aa487c190c58b14b50b463188ba91746162c90f40c39b62030c1188203055208fe9d58abe827718c45d48ba307c22e72062c095015e05b49418cc10cea47440628ddb1b2e21346ec933106ca153469b80eb0276162c6d583e52642361402380190caa1ebc344871d019649dc06d8d788277176c6cb8cc1109a37642a6800b19ba178c2b5863d07e212c46ef8aa1030e4cfc0b240c58bb602bc66085e30ad6035406685e70a7e02bc66091d10bb6178c2b58675250602540b680d5019a18f42f382ef018a061c32182d1042e4c841288231046a059c11b81a902760c846cd8d2f1aca1f7c6be836501d6011c06d8019047e0292190c2d51a7634ac6968cf10a9a036c6a182030da904ee522813b259a2912168c5db0bc615ac19082d11b3636446d183050b161a3a321c5db0bc615ac31e8da51a8a37c416a8e050a8e2e9c98c825102ce2912062c0af1982035406880cd018a12b49e985af818208d229fcd9d1bf24ac41778d3d05aa2e9c182831f1b6249e45dc42d185aa0b441828d3086430c8419fc30526d90c0e0058cd7060a0cfa17ec30305fa190c8ac44ad801633b4253c64719cd02be05783f5813e489211fd3b30d0103060108088815326a405440af815e35d438d8d52815f491c005863b0b820454060823f00e602bc66e8ddb109a162c0468053009e4a3c1318d851a02090451943f3801633741d280730c6234e4046928f153102be2f385db05de02bc318830507e6367469e8df900d606bc07582d51752191c2d68df503da13d436384590ed61a9408f43f3860a179c2ed82ef015e18c41f983f5183a22fc2c582d51b490fd6182833f07e618c41fa84f508b211b42538da51a5e367c2c5854f00d203ac99687af1b2a2fc434f8355023204a46b244a7860a01cc03582d51a8a22fc9b98d350a9e4cb43d78bf10d120d540658d2b01b602340278cf081670fd405981df0c8e0d546ea43f589624f2c16a8da087e70c14318889317462ea425888bf0b1603ac70184f508b24dbc08f423f818217042ed800b0bc615ac1f98cdd1bb6365c6ec884d00de15342c5823e87e7176c2e085e30ad6030408a85e705de0c141f98d9d1a7a37e495882d5174d0fce06085c1022a0c142f385db05de0cfc047c06f011d0ee651b832314950b4616a8d3b1a8a22fc168433f80163354666938119d903062e08115015e002c3188cd71b5636c46c88d311b7201bc205924b09ea11642a284ff0182359a190cdb9197a18c42f185db1b5e15ac4228ba717b22f7c180c30305fa12cc25586430b1216048ac42fb8c8a0bec18084a6853f179c2ed82ef001618c466a8ccd19ba4c1c946423fa5222a8209dcd9b0a82368a062c305018a162c323833e818b176c2f1856b1be2380c25880c4822b4e5c65c40c58c620c1432387d91835030606d92a0815f02bc13982711b2d02be32f8daa80ef12c46e8400b822a01dc005828b06760b7c99781150dda01de0058631053e02841dc829f0142045403b8631015e353414383f2815f04ec03b8d4f1a960814318829f19160f6c08a80af0bc6176c06280c10ad64aac56c8ab724fa4852062c23f0176031408a800b0b5d0a7e08a800b0c620a7c04e8153006649c414f800b0276045403b80af0642030434283f523e248540a384ad0b1608f468244ad8c620274005815301ca0454972813b047e02ec68b853f1a6200fc09192fa87eb08fc03b80af25fe162c9804321822a002c18b85ab051e0cdc19d92b3067a0b3c34a8631013a002c0a980e5047e0c849bf817f1aed0c8669581751a810a7e09d823f0176031408a80770016019c6a58d4f040a0a7c04f8843050e08d411b83370676) (ReplayFast.packedGroup 6 0x2c66e93750d9e0a3495c86611bb201b41b280cb0d161e7438f85bb0a7a37841d683c11112375a061c0c106b6022c9ba800b018a338c6b980c30451031604580c106b60314064819b060a04ec9314223836207620cdc35b26ea01c46d38db91ace0d0c8f28cbd0c7a18c40b382248193022c060835b018a05e49ba86cf248e01c495c80c9060a022409dc631251e295452d83e1149d03266d38d671b1636bc6db80e300da032c34387ad0dca4ed410691cf1afd03169ba800b0c62335c66c83f119a1030604580710016178c2ed827f018a170406480c119b903262e080c5011609fc038800b0bc6176c0648ce30183066c06040c9811603142e080c904fe01c40cd827f0275066e046801d0046035c27983b6827701c42f185db018103269ba939f04fe01c400585e30c7633b466b840b0b160c142a787af0f12032467085b719d614f40fb91670362337c2998cd30a46307a064c40b001616dc2a08cea818b022c9ba924700e2002c3188937018a33746ed8dab1ada377c20484b10b8221349cf858b12720fcc6ec8dcd0e5e1ebc34480cb01b6479468040c5818a37d42e0823a818b022c2e084ad04fe4dd4038863d0bc6176c061816707ca0e94060c561018207da061c07123c902be8f282628117030c27f808b1ab202640578d531a9635bc0628d4f0016333c31d9309044635246a6825f03fe08e455540c59aa603246a7806b1aba49b40058ccf00de0cf49848d4903fe0b448f28cf28187022c6ac80af1aa635bc6a7835b1a8e354c6a58cb90bce176c06183e305de1aba061c09901c605cc03580cb0d0e1eb437293b5040e357a045c0af0116376c0618191278e365c6ef84b11b7a002c66e93091b0a07fc1118dbd1b0a18c431d8dab04be08e455940c3811602bc6ed92bb1b7a35b40718d9704d601ac0058cdd018603149848d85035604ec06680d50b7614f40f386c10f5a1b9414e82370472492209dc0e302de18c427a938708b234dc0758129270903160058cdd00de07fc04680531b09030e6b6816f0016337403780951bbe1024061809f051216ba061c00b19ba36f4071806b04d601bc6f08207239e4cd2059c31f0275022e06284ff01160a4c061808b0016066c059864719ce088e037809f2612088c044419b8bce176c70184b119fd030e04580af1ade05e404a800b067a030c6718d9d1b8237d4037930900d64ec46c481ff05a21d02061c0af011602cc0cd829f013e18ec06180d304a64c2413280c104650b4612180dd23ad094e00584a68337066c19e8d6f02f202540058ced1c0601bc98493b104a6479468542539b1e037412183008337027c0058cd92612066c111c021009e4c2c119419b8016458c66c40b381160a7c05780b3018b022c0578d6f02f202542f385db06b6066c06680d5018a36746e08df91ae601ac1a180e305de34f499d82d517320c142d88db1272a494a062c19b01aa0334057835b0116179c2ed80c509c60bbc11182310186094c17e8d65197635a46bd8d2b1ac60b540ff93ab05a10bf611b85e70bb60bbc0ef8d6f02f2025417e834301c64cec1f183211a5e01a4929432180d6494a180cda51b1e01ac0ff91d685fb179c2ed82ef03be12cc6c98cbf1b92488c1688341265a456c18f8b9c85a3077c25584b305fa4cea111c5e70bb60bbc1ad8d6f04460b446b28d671af634ac16a833e85a3077c25584b302f202541a180e326760f8c45f806901961a343c5870705a2162c2c48581197a364416a85451732180c95142d182f236946dc82d5064d088e342937d26e10316057808b018a36320cdc0af06b6022c6b78179012a002c1118ce31b3a37046fc8d7300d60d0c07182d10146066c35e878b0d1a1f7406542d19b8235cc07180950c7a059c53585b12591088e057835b0116088c06282d10602002c9108cd085fb16242c082fd17310c066b78179012a0d0c07183011b4a4b6c0cd86bd0f161a3406580691a5d0c06071834302f20254035830108164b22180c06b01c60d0c0bc863109ea11640cd86bb0f3a1a846a280eb1ab50b466b7863d0c62059c27a845905a235946bd91eb19ea03742a28d2a85a305e404a834301c6206c3188320818b02bc04580c5053f488425640c586b618f40b380c51af6191c6bb40c58c620d0c0628647198a08965338a4b060229aa062c631018a380a111cd6f1b2635a42a48dc90c8e371429f863119fa036c27a84590a8a34ca061c09f0c76484c118408b853e02bc112809f051208d40d9808b035200846b785e70bb616ec177853d0186458c0c3800b19aa4c1c67392ed199a01ac11181e701d60b549af429f95b60892045c0af044a027c1448235036606a4014802115b6030c045800b19aa334496192ed00d60d0c9d640c380520084005808b19b102ce05980c30ca102ce31d82610bce176c177800b0c62335c6d38d911b6a34c425882d501662cda112c0af1ade05e404a800b053e338c6ce8db100d606bc18282d1244236c46e086310c760984682823d01ba2d2411286d10f5e1a2406584e725950b460058ce306b635cc114804f0016458c67142299b62370431d8228853f02bc16884ff0c861944061922109fe0a7a061c305015e35bc0bc80950c6218ec130865f018608f406e8b4910f62d3425883e31b42032c0d7936a8cbf002c318930716363322328c3050c62)))) (q (q (ReplayFast.packedGroup 6 0x1ee431c45d98f6e18e22dac79b0bb116be3cc85d88b1b1e4c2ec44d58eca135200cc65d0031162632c80188b0f195400c422581be019c1124581860a05e4139832a8a9f019c0b780e1025a081401f82248a9301ac403454581d601a45a541df82de077a29fc07126b9132e996933a899313848d944c7813e4652262c09f231102d604d80b483eb01c40fa43ef81420fba0fec07103f907e603881f883ef01c40fb41fb80e207ea11ac09f046908be04f822e8463027c118422d813e08b2119c09f046512ce31884c6895b18c426444ab8c62132a253c631098902c604d80b0816f026c05b414d813a05320a5c09d0295054604e8150877701cc1dd404787b6011a1fec09f24590fee00592d687e7183431443f186ee45da1f2c00b19d90ef60058ce6876f002c672436d8016338a1b5c00b19c10d060058cde867f002c66c43278016335a190c00b19a90c060058cd285fb002c66842fb80163332168c00b19950a7e0058cc88527002c66742538016337211dc00b19d508a60058cb4844b4b8c03f41df812a03a409f41978f221b820a9c05723b9045607092b48197183c31440c982f201ac16a9366818b139427392d4816701cc1de40af830e13d2046c6450c4502263b5870880ef0c7c5d440478076179c2ed86530076011c19993c5008e01dc01d870d011a04ea03bc089197200ec14080470e1a482431e863102ce2a6401d833b031a01da044c03b008e1c3409d8089011b013c8d1808c811300ec023870d1aa2011c31e803b2412059c044870d066618c46d482a914aa087c516408980760a0419d818d0e1a01da023c0890076011c8ff85e724660b22045c70b0e6d022609d8047859e00ec904828101320d3c19b92bd019a03440c6808b008e00ec140834f066e034404491e500760a041a780b305550226167808900760a041a78337031a48240058cd5260e02bc0058631163a4d2c669820319d502be31e863102ce2a62044c08b00760a041a78337031a03440669209257a02640578047a6420944421922d046e0084044800b199e33449838cd3199203ac02380db014a050433e80c18f5a1ab2057c03b05020d3c19b80af055603448f280b38c764c2413140af80160892045c03b05020d3c19b818d01520a4404c83170c6234bc6948cb70b6a35049e58409055608dc0458d31271e09c46268227183a0c4436986d7060e0d143ce876b0e1e1b0c39a87b503da0fac3ca860106d60db42ec408b80760a041a78337031a34a49e58cb724120a4418b863d0c6209440b38cf114ce2954541831107fa0fec8af403b8192373c01d80c91b9500ee01d80c9015e060c09c85e70bb60ba437c808b26ea18c404e8153004e00cc0fa828d0189022e01d81390bce176c06482e90df2022c1ab80c1016502be01d80c9015e04ea064c08b0076027400586310192060c0a98027003e02246718cdd0132060c902815523e2002c66c8ccd25e23324665826d00d205f40228115014a19fc3d786890196102427f8ce6822b002c11b823d263a335a064c03b0016032401d800b03be022c08a93750d9e0d6c01d80af0132002c66c92c3199a3344034817d068608a466580e70242065c0c58ce708122c520cbc00b199a01a404c8631032e1aec35e879d0f161a8434681190196116420484f519cd08a60058cd719b232d4318863b262203b466482610cde08f499e8b5903162cfc2c3858d05f6339a08ac03b0016032401d800b022a077e0578ce2822b00ec2f385db05de022c1ad80af03be04e437c83e3013235bc054800b19aa33649618ccd19a20b540be834301962afc34592ed0f3a1a8498180c381ce048408b408b811601c401d809d0c62030c0c1815300661b2c9ae40c3811600ec08a800b01863372112ccd70b82162c67641158116045401d80c38186498a0cdc03507410456045827f00e200ec00585c119da129c04e818b01ad022e318803b013a022c0c18153003e009c2f385db05de002c08a808919b90456318809d0306054c00f8027240a055409c86f90bce045416440b38166077a060c0c11a6904ee0058cda822b0d5404481df001633546718ccd05aa02ca045c03b0116002c064c0af19b903166d4858b1ba9030e028809d0c7a18c49ab408b8076179c2ed82ef011502ce1f080b281830b546ca40b381662eba045c08b015f01bc04e863d0c6202248f2801f00a24d52054c06900d634ba045c1390df202740058ce30b8233b42c58cd704fa08d4019866f0316129a01dc08b26ea02bc6ac81152572355c03684070182353c6a9800b199e4dd46a68273248e01c498480891a9200ec0278055047233cc6aa8d2901ba0fe40be80a8818302bc04593750b820452057c0c3011603040578dbd001633749ba8dab1bb601c431d93090112361412f804f251e015411c8d01018a375a057c00b19ba4dd4038863b015d030e061808b00e2179c984808900a20b2a061c0c3060a030404580c900164ae467086310bb6179427f8ccd260e339c23f8abc8187022c9ba80c300e2002c66b8db11b4e18ec984808904be013c947805519f633dc6d680c587f2289a061c0c101164dd4038863b0b820324057c0c3015e09fc03885e70bb60aac9318355018903260058ced09fe094a062c02105d24d72061c071239d03060459375248e03040618ddb257636f46b680e302de) (q (ReplayFast.packedGroup 6 0x306c5ad89350c6233ac3204cf18bd614e2676c6a10ca133ae47c8467123e026467380930b2e243c1c384030e721a1c5d44ce789a6243a60dc467123e334c67389350c621d7c3478c1a99cf1d6c4a88ce707060e2c4a188a18b4a2282673c4cf082e1d743a28437100312444004cd389be20da450c5330bba18a2233c4dd129624d4228841308363324494875d0c0613943708cd308ce177c3ad89510c5a1d6c4a8880102260bcc4504cd3891620024a5c4d9083a11423adc75b0f42334a3adc75b128647844a5886d8b3221b2671c7430ee214942e984369993025404c8413083a106c49a89290973139425c475b8eb6243a65fc5a50c812fc620e8454861b0c7c186475b99a61e842d286fb0eb618dc66488368eb7334c3d0875b17e21b4465f809901263364201838319c61902672c1d50595338e04a80990bca18c422a893516b6247a670c3131175337e2d5864899bb185c23f4cdb8c2e0ba2229c41b08a533662cd894a99a717e447c8cd32341335e311868f0b2533562f485350a6601841b9839a99a732fc240848f0912247c49484dd19a3106c2284ccd8d0e1b6a65fccbf106e18dc66687a10df6332666488ba999b32ec660891f0926200265fc837199a24d407c8105123e20042498cbe999b02640498ccd19961e1e2d28ba912861e1c487869d08060e3441b8ccf820a247a666c5971997135c31886409993025404b930f061a228418b831f11a60bc4662c1a506b1330e28a85329983041441b4cbf812a02645ad84170eba32f63a28438997717e48d04cb9850e0cda65bc5170a2a00e265ac41d094d32ae15280d696b7133c5ad4ca1a6b60d1a611c1a101ad307608282ca983719045d4c5971751305e2cb864097e3025404c84cd09ae137449a8b5b123d2f96266864097bf06cc117486d8132025c5ce424b849607244364bd9a6861e0a5d7d34323412ea604c80970b4a250c4a58b9d8a1e164a5adc417096d2d66143931e8e4701ac39192850c9e4a2c00781e69697026420586ca963b0dbc8bb4b1b80b6477258acb1b02ee2c5258dcb1b1f3a05fc7fe4b1b82fa05e40c08f9e962b05ec0bc8fda95b30d941e48abd875a09140414ab9830e035a55bc04500d2036c05280c3245e19f2555c26d06860caa522c04301c208441e78082948309b41a1923d01120caa4dbc4df02d526a612280809273013c8ee49378846135c27784a6926703b40c18155029522fe0ec82b70591224e0a5920301ea129a3a9c239035a1d4a43ec51d0bdd21ee04d816890eb1384320484586f60de42f7481ba3b6079a064c2d5019247b40f24807860a25ea3efc73b0735057e0af864084b3096405a46578cae08aa3eec2b5058d1f66140834f05551f068d483448f7b015c05a47bb869e0cc23dcc0d5034d1ede05285d10d051ed62e186408f6709d494547b18b8645c23d7c2ab0f5b169c131465b8502196a12ac25501691e960c685848f3b042407782c68f370d841d547998b6e1a14364479780c20e6a3cac199014e4abc35c47938e760e7a112c03d04491e4626986388f1f09ac2a185b68d2f1a5c3404747a5c21a5c932874701011e3600f91628f171c3c1a24789857e17ba12dc25b0c8105860b091dc8f0b00dc1ce477f823248bc349477d88c2047a3bac43501f91dce16792d48edb061419b4307860e45623b5c4590a7a02ca3b4c4df0ecb002c32047618d8618e23abc185034d1d5614783368ea709a492b82268e9f45ec294474d86de0e723a3c0fd090604623a0c6390d860d1a39fcd130d3d1cee1ba83730bdd1cde03f91e70a891cd692882a08e5f049c2a2415b80ae056c8ee42ed80b202d2172c2e50bc20bb22a5c0710a9503160c080c48e5b05ec92146d580d61b52395c06b1bf91ca606d92948e3f09ac43e471b82ee21d2331c06d0cc51c660b8924088ef11dc23c408d8be2023238bc09726a11c5604c8dcc8e27102493b470b81264da2061c17101851c2603980d68e0f05c4989470380164c1a379d29719711bb6005916c8107019c041407f80ce01fa042c067010902060338080810f019c04345298be614a209fc095027d079603581e4815b024c0564227812e089a0a0c0950281051604a8144875f01b41d743ad80da0eb2052c09301490fa604c83e8875701b41d543b380da0eca1d8c06d076107b603581ec83cf01ac0f341eb80d607aa08fc069023d04660348118823701a408d411d80d2047208bc069022d0f9e04c83e6814f024c05340ab812602aa21ec5f5087910ee2fa843a887317d421c422b812e08aa1f5c09907d518862f886208c4b17c431244378bea10da295c5f30a5514962f985248a4f17cc29346e38f4a1e5a370c7a50e991b763d286f28daf1e943b946458f6a1912368c7b50e751b3e3da86dc8b131e742c446cd8f3a1d4a34bc79d0d2d1b2e3d68d088d8f1eb439646c38e2a1c4a360c7150e051afe38a86e28d7b1c5436646ab8e2a1aaa357c76d0ec11ab63b6874e8d431db43a3469d8eda1cfa34ac76d0e551a3e3c887848d1b1e443be468b8f221ca2344c7910ee916363e0858c8d0f1f043bf46858e161e3a33fc70b0ead19d638587188cc31dac3c6465f8f161da232ec78b0ea919663c586bc89ab1ebc26a45878f5e161a32ac7af0e2d194e3d786be8c731ef431c46518f7618e2322c7b30c71190e3d886388c47) (ReplayFast.packedGroup 6 0x3d1e30882f31b9d3cb60ff82011d6538167da8e7d024e4022701cfbf024e404a6ffc0731bfb106c23d4df99d7e04a471f4df39be237cc713806f1beb048471f4df39be201bc7314df19be2049c0968f669be33dcc0918fa49bdf07b48f6811e9bdb0c8c8d88deb868a37a636187ca9bcf07fc75a4de39cbe081c73046f58412084480646ad8d5a1bd26efc4db0c81376e7c28e2504123dea6ebc7ff0fd60ea43fb4dd5840a08048244dd18b52075467882c69b9f01c415a82ea9b9b144c2b34dc9a2c600840fa4aab82e62aaa6e2c26b0da9198e33181e69b870d841df83aa9b8340641029014898313043344cfba39207d209fc305047a370409f8003002633ea6e0c6b50d664d3c3418717000a02926dfc4b1028933ee1348cfa9b7b05dc075811e9b770dfc2f74db98986322a6a4c27103d91e660be811e852f02642c581af052e1e640f34297852e1b6611386d90d0a16da14bc2971a9216da6dac6230d1e163a3afc68f0ebd36ce03881f7005e035a6d8c7a10ee214926d7c41b1b5b185c2f74da58b3e36926d5c41f073936a61c58da78a1e14926d2c3890af214926d1c18519e51e063c0858e9b4318fc3dec1670f7a05926cfc5130a6533ae29a853300c233aa6cec61708e9366e15c81010595066e00f819a849b168418a81c9052a09326cbc05b0161364e7449083078642122a9c5ad0aa520ee83690870b16423a40dc1e1211920666ba8810902b206c0414811903220546ae88111052357406780cd013e20ec10f833b065242ca6c8c6d70df9363e29a85eb058d36360e4852a9b17028404e84db095908960b782249b1318343154d87819e361601781f49b0317b416448159aba205269bc49f1a6d35fe06780cd067535f62da8d7b8d4210da488c5a3122135e63228d778f421892414c8291aed22362cd888c9aef35d46ae88109a9f026c04f85a91a9d35d604d809f0552354a414c8291033357440c4d7381360274270810502d135c626e849b19a13526330923c90530bdc6b28d5d1052205441d8d49055e13342f88d269a773d5c1209058975f2ebc2ec4835848208e47a3482d9e5a08f4825482985ee35946ae8d6f0c8220b4067802f03ea205441d82af1016165c189821f10520c5c18486fd0dae169441a857b039220ce28785269053028404f8d63105120b617b8d651aba35bc32085970626028404e8833095a35542718815105a20a42698d3a9adf033c06680a1067600ea6b6c5d9268632ea488c59d122135a620b84389aab028404e84d91aa9359e305919e9acb35744204d63843e0f846b190b89abb137c6ae4d639f8a0b548394d5d813602740d281669ab70f842c94d55883a12aa6a9c5a704c11bfe34786fe9aa3188c344852495b3101c56c4d4f83aa098a6a4c3291029351e952864a9a4f0c4c6934d458bd60b2a6a0c5ff1a81350e8cd87c49a830b6c8d08d3d8cda1eaa69dc329254d34e618885ff055e0c648d54d378c1e18b265eccbd0bb134d667684369a670f3c107852315e934c69d38d2fa3ce045a696cd2b036214fc30a827f05560d4c15a82e89a5709fc6904d2980b602d257ecb0b15fa0e245774d278b3a087c32192cf061106fe0df81c10bdd349604b8269247934860d881f687d7101c1b283b31b320faa68fc3550555347620583650a9a0eca68dc0eb1991346604c84090d95345e13b818125153456095811c9a2718043254d0f830a035a686c27d045d342e8aa86209a130c541a34d0789be126c20d91ac8a53143c2944d0580c21e4a486cd0311be0e2c4864d03871a0e1c4794d018cfe0be24d4c9a9075533fe786812b1de919fe307849f0c51126624c867f0cf533f6039847c99f708f40529363056133e62ae81fc99ef05dc075813e99eb0a041554775809a1dd2679c09f050e035a673d1691e15338614581f499a70f3421a8cd30101336607380eb1ded334e91580fc999f169c05a4cc980d24982660c06100712ea60d682410561254628c89438c2a17ba49ac40f0a820eb2494c189050e0cc248fc49b0735243e19491412292193247cc2810675234e32d835c91771434293488b89ba190241bc4dd089d2006308862a8fa717e433547c9884612ca3c3c0ed0295092e12588368e730aa41ae424b8e72092a3adc5db0c811ce63ad89510e7224d43c388d3012a02640d2849f094224a448f860309ca2d6c35787c90c9a0bdc18b83588f0f1d6c4a880950132127c2508929123e180c2728b5b0d5e1f24326831f11751ce63c384db0c621ce448784d3199d1e1e3e9875b12a21e1c673891e8fa7136c31886410b2e169c2d28ba91116250c3478ce10be6188a3c3c4a112950c36188830c8e73026404986410b2e1e1a233c37722f1092e3ad89510fa6024466984671116092c18a883711a6069417b850906ba196c1ac446799a61ce41d1c5a70c81092e47c8cd30746119c07c8cc11286092c400891e8497113c664875f032e092a400c5a10be6339c1c58ced100210f2660c75b12a218a466985db197d1ce63ad873912a11cf6676843c84971684049809704950e8e2338cc107451ce62ed86288747243c233805f070623e404c8093123e0e6c26983710746336420143a3812a026439e87390e8a1d648c78b5b125224dc49a43998732008c1d14ceb86e20e6a60dc6290bba14d2233c8f908ce247c66980950132))) (q (ReplayFast.packedGroup 6 0x1fdc2708cd088c701bc0398e4501ce1c9c72b81770efe118a393c0d1004e19a2373c48100e6252c48b84ef08f9118e02280fc87ab00ac00d84dd0735023603780731c8a07a407c86e71cd204843b284fb1dc2118c037807309f63b84240808d100a12843f9807300de00ac00d87ef07360e1c768408d80e601bc77180710ff615cc1c187ff07aa1594393868b0b56451c3d3808d0c951d9603780731c8a3b7c22e848909063b8440287f309ee18a42ef84508d2f011406d86968dcf01bc0398e4509fe141c770845d1dbd07a63b28f8d0dce01cc03781e905a6141c73442d380de0b4c2838e6685a701bc28383c11cd907a63b28f8d00e601bc0f4894f1d7907a674687650dce07a4039806f0a020b4c771806f00e60dac0ba864101a601cc03780650052170c2d385bd1ffa3ac41178ee51dba09ac75184110a860a5a169c6e71f1a1d9428081e91d1a01cc038892510be126c1698fdd0a8e118449385bd0ac90b4e37387650a0207a4484905f02ea01bc7268e1d01b60b4a42fcf8d0eca01bc42f8e29078238c242fce8d0eca3e3437381e909c601bc162892b0a8e0f047218e7908c2080c42f84a31f2214dc4a0807300e2184c2b3485f893e217a495cf8d0eca01bc76c86e70a0224942d28904924b07a4320890989c60344039806f0056009c2f285db0c620bec982866f08fe1184381892485a7024c3738f8d0eca07a42308909081a3a34240806f00ca33a4718823b2336190484b849b12560b4c2de8ef2a12f01bc76c84e309463e44162853712092426037849f09423b6448b838712113f760378e4307823932746c7651f1a01cc038806f1d1e3a341e08e968ecb01cc03891731fba0f3c85186e7212e14043b2519f85aa1c1a8cdc0270036112426f8108a12f3f741e791730dce01cc7f485072066049c03987db040a170c86d4fdd80e63e348b986e700e2425c7ee85072052049c8cd82090fb51fee2b985790ffe1fec6cfc5a51b3d466e7c6917300e644528c2c1271fc545ce1e483c303d210340058f8d0dce01c40328fe3213605fc23085070a0240bc09387cd230a1ed486b4f8d8dce07a4015801b1f1a0e6c225917307923db4230891f0a0e1fdc0938f78a2e701bc015801b0736112c70f8e3108c2247c250892b0afe217a875c1ab03c9428610f913c9f2301cc2f485dd08fd3e36373850100e601bc1b590a09c5738ac75e83cd21d538ae1e383bf1d751b9e373802b004e006c26f84dd073638ac0848f909c57009c00d810900e601bc8b98e2b079a3e328b9c3c7077e38a27c8c07300de38b47c883c31f1d1f4626e81088dcf45cc8cd83c9078e3fac0f486e722e6002c8cd83c307920f1c8cf84e319fa446c86e90150fa245c40939034a33f01c48534fe59fca0f447f450d9a1b20f4486d519ba2e6002c0398641202a0d9a3e8c40d00ca05fc23087d1230b0384102826b0d963324338800300fd45ce0f4807300de45cc76f8e4908c201c474986e71d66138c67e8eed040e217a8b9c06f22e640548c283c5047619028c2c07300de0dac320517380e601bc8a99113878a0f2c7684f9381a600ac98291fb007538be97c833e8dcf3e4c3da436786ce444c1e8911486cf0f341b342d787860f241e3911a83d30b5c0f486e722e60f0c1e391851c5e13dc88c51858dce45cc0f49184a32b06bc36a5185878e0f241e1800b0c82405488d517383d21b9c8b9800b00e613dc8c2912b079e4284889518984e24a628c2c6e707a20f340f4917309ee002c03990a1222945ce039912907a244b28b6d1c51149428680a86409c5f00ac00d844d07351b9e0f48e2f1fc201cc03790a10dce0f141e591651da11b9e850916d22a5194e32986e6a2db3f848b2d01522dd456e12191d4a2a701cc03790f39dc60efc76c50a19fc213dc03780731dbe1904776901507823b5282fc01b074602d2816d2c103cd3f9e0ff8dc49fc3034403985e50bb618c423d84f49f3301bc7c9833e9c5f01bc0398ee11dd60f1477841e985ae01cc037802b003638bc27d8ee11de20f040f48ed69b07360c1934f9380e201bc01593051237011c1b64905921a24141c4891a9ad3133c6b44e2f9c5e0f0c1e7807309f644b2717c2d709f600ac00d8e2f03d2141c8164e2f9c5e01cc03880df1f3243cc8508fe702e20b147c9905e9f330f247cc844b223d3e6688f8f958056006c1cd4f93a7521efa717c02b003607a427d85071fc2049c816494f9d820f0475d43699daa0f047764367879e44aa16bc2d700de01cc7158f931f2a0f4427d8f9085af0b5c1e483c71f2e13ec7cc42d780de38bc03782d7078a38c216bc06f09f638b2169c54d04f24a2c94283b3002a0da41b392d505ae0b4c30f858d0f3d25064a0894ea29b143c2cc8526a28b144c29a49418ae615e44a050b38bd2177423d4de79bce3a5a394c0950e5137fe13b8de48ad3184c6ff45658ad217742b25059a0b20f441e390f4a03b3f3c093901ca0b343c41e490fca09341241e783c321e9412687583c921dd3dd60398fa902463dd280cc5f90c914056015801b0b4a0e726cccd9907cd404e18f91c2a01313849e74ffd80560fba7edc36507cd346e0bb8d1a9f8b13643204697814e1a5c07e4abd802e001455e4f9f8b4a14ca6c6c5a11b1937ce0378df29f3b0e2c75d42f58c220bd43154f738b5219027abc415086d) (q (ReplayFast.packedGroup 6 0x149a6dac50f0b3236d2590c57f0ae62c8286cc60309ca4aa284fc319202123fe03288fe9193019446450978646404247ec06511f93f760c4833699af04e40b3434d869a46825cec5991739172e30283230c95164e3508776896f335c2e485cb0b261d7c25b4cd78c86335c3ac8fdca0bf0dfc1b88532838307040d985349ffb3ff43e244758bd2177423a50598a264122676cced087541263068560a063109c2f7502789ca439a1a4c7610691407e8e291a08b2b14442d68594a02f0c7c6105011994245027fed34311493f9e0c180d69fcb19143d088a49f53271c1d489cc9f3317e48ab4ee18f42187a6ebc065103d372603288e49b8317cc6df48039006192a6dfc5990a1e335a487c66f0c8104fe136813e906b181448747b781b61eda03dc56d00f51e5606d87948deb1bd46e0482d906a20b240dc5751035345e0358d169b53037c8c340c984ee03226b0c5991bad245e04d89168eff01ac3bf436784fe372216bc2d706cd35660bd8dbe9aaf16646d44d4d8502343a25cc41909711c5e13987168e2b101c38a471380da1c4a385c03d0e15352e0dd8ee086d3062c1b44765808a1d92294c5990a5133e61468cf892130c8c8d843df812a18c404c8d591916355c04b8d4d26ea352c1ef8d610bc6176c7d447738c62054401a920307da062401d466f8052034c11a802701a219bc923806f05f60a4c075807306d600ac31883ed06da101c7cc8071064209ac48483bd09ea11640bb803b25664b0c3b9833a8983062c260488d8b4622320b0c05702c13f8e96283ef083a0dc422a4fe18a9a198a7eec5d3096d3ea62a6856b04953e562368b1c9f2706c40fa4f91883a20da7c6c6cf04913dd62b881c90b4222ea794c27f03f526a69e88001002226a2770c2dd03f13b760d881f89da317ac2b34ebd824e37fa746c5ed05d534061a88d00957b0d542324663957a198a6a4c1af1a9138a6528831114c529961888a649b63133c6d84dd7871a14a26d8c4d3150533a64b48965091e25d266fc4dd08a1253e4b484cf09a627924a0c6170c2a02ca495c6150a261582493ce6d1c3a393455b8e30923f0e341c58aec898303d4260491780de161242fd1ed023920165138a2f071a28a23ffc4d7083a12ca3fdc18b0f0d1fde2f7873b0fe7146c01c44c78372131a3f7c5a7055511960d382d3855607a626f83a283c709fc0fb408d8b3e149203dc5fb0a1a36c43104065811a01940f1807b078e0f247f5407b80de0bec72483bf00f6390a0f1c065011a078c1e183c90a0201bc17d8641202a3f8a0f1c06f00ca0bec04687e5202a3f7208ac2b50595019608a850703d20b4c091808d07920f0c032811509f640bc06f81e285a707a4046811500ca119409082d288cb019408a808d00de1194402849f0fee13ec2308ed707823bc2232c065022a120404681e901f201cc038861b0ff61fbc3fb8dd70946118423284dd08aa187c2ef85e90f3e15ac8a38cde8fdf045424080650ff618943d3868b03d203e46b887f307b20e1c3f740c3899e105c21b4065822a019406190151f2a111c320806f1f260bf2061c1e902420454240808d03d203e403980710056006c1cd891f0942030c6eb880508c211942b285ab0f9b19248a491a08f2b01143ca46e783563f9a1ead1c10c490da6261814c83c705c407391f50e4e447a08ac115011a0f241e183c7223602340f481150246078c1b4800b22c90da604683c9078e44d20f1c4e308c21b9a08ac1e9022a0234092845f00e61fdc23e8fe100f60f148a9411580de02341b483d5202a01bc1db864080cb07a40378065022a078c09181251d7d078e08a808d00de38fc1e38fd0822b01940f480f90a0e37ca061cd710fed0196046806f018601944a740c380de04ec03dd01507aa1902032c06500f61f6a032c0732092019404683c903d201cc038802b00364164846811521a2247c2e085651bad0196039904920b2141c338922f0ce607a401f808d078e03e403880650f9a1ffc8108fd12112249c061817101ce43e4203836503c6161a3ffd01500de04ec3f2c5010c811c9e0bf846388c204620f1c1e30d950236231808d00e61c9c3ff90d90ffe1f9423181e9011a217c09180e101f201cc0388065124e24ac1e890a3224a09ac08a867109fe245c896492b82460384039807100ca427c891826b022a19c427f89172251249e015801b124b45a44a5839a922f05fc68c485f80e63f923ffc50708c51f96231808d00e6141c1b3472780e601bc1b587b088c702340f4807308c6407c3ff90170fca40cc039806f06d60f4439390308fcb01cc07c8f75007e3ca406c885f0d02029411b80731f5201c480880d305560bc41a787e505aa409a42fc0731e520364038901101f23dd401f92e100fe082481947ff83d20234231807301f201c480882051eea1f6a3ebc42d01f9118e04681e908c604b4039806f06d61f5c26f905e8e4f140482f4463811a07a409680f9136e1f5a046c07300de0dac0f48e4501ce02342318edf0e4e39a409081710232499435d850110be036c3ff485f80de01cc7228171024206623ffd05f1c311dfe04b81af0b0d1d9606d80a68e4f01bc03984630a0e3b7a231c06f00e600ac00d8463085a10d41cd8ed08dcf33f43fb446380de01cc722812501f21b9c2318e190036477403780731c8a049424080f90fe6) (ReplayFast.packedGroup 6 0x191c8315323867e00ec98fcd830601447606782aaa2334464323911c846309f41184dad884636b298dcc992451053e320814f02cd4c6610f8308a62f0b14716531381aa0aaa988c0610a654c2e2d285349eef4b242d284df034a3dda972c843028e08f41934f778c82178c7bb92e50a7106ce0d98232a5cb059c0b592e5277d3e3e0c486689eef19bc0b3816b013a4bfc07692e500be00ec7b5c371007138b67c78f771c5a049c7b54fff81ce04627d5c2a904c93e3e7358e49025a3eaa735c121024639aa2a7d02b21323b5486a8f8f0a9e3ffa983c6f70b894c0e154825f06b64c0614382349b07210c6c142278b16089a97fc037006647cc97ed30500754bee978924da5ba4932916c31524594b262d292c92542179c92380b4895f1bec9e684af06154bd614581f69af317c46bc52f386220c7c1a352f1856a36b2977c313261d4bb62f892990b3a3f92964d2c90b4a075429d4edf87823b7a973c42701ed05260a484b29bab01946ea8854a5bf457495d92dea5c7185489b85eea54b16940ea9144977b4a945de52df81fe0b22756c31f17352b3e1b792ba847f2b3c11f4dd59d5a39d46ea9038a5bb185c81852c9a59234a296dc5350bd6145428b82cb25b303fc01c52bb856e0ae401c513785764b62756d2bb1d5944d689b910d0c8e44d296cc2bd00714b260ea92c8959f0c8c1948acea5af019442a52d1851a07da8a5c5f922954b36863910d060a400a14bc279052d4b2e612831f18a51f362fc87cca593016c04d85a525920e54950866f020a4af25decbf306522ef2964c05b0b4a4b1e1cd85150a694af66cd82cb056e00e295dc20b03fe3a2295cc3190622404295ac1050599434676090d1040a4232958c617084e0af42f752ad859a0b2c15a82f88dd70c7c3754eada0f2375475649a980da26a2078c05f01e20e6a955cbe706522ec2952c323063e2eaa078c2b50e7503be07780f10bdd406680c907904123ab28c8c2af03c24642951c4f308fd406610382111d113ff67fe9018a543137c32049c7a5464a842488483138d4a8e6208c2b0916271294bd297090a4a5c24989c6a54327042438c2c93ef17e468544338bf217cc68584331fc91b864fb86e10922121c63a529fa53e123c2498992a53f2d9424a8996a5334a64247849313bd4a66635849513dd27ae247849513d5325e64b848f090a31ca64bcc6b0912325a94bcc2b0912310294ac38b24b53266309856293ef32644f8848b18d91b864f0848313ed182e305841907c2134427291970dc212d26d2c50f1b494a4e032887e93f727ec26889e88b1f143c2c75291820a34228cbc4e5232d4a360898fd09213138c48452818c2a158a8cbc419232d49fe1c692808b2703e493f40c38b26030a7accf5920b5340626f849f1a6e3404284528985f20b1a941cde90c954a061c58c629b1b0e242be8d8ca4ff028c0b5527ba3320d723acc4d10eb149e630985ef0fe714643f95213a42600e293bc5ff239d49d6030839d24e700dc0ec51cf8a1e16648e7501f8bf2407a8c3d1870a4d45562cc9154a39f15ec8e75271851615928b9c6cf0e1d35861c691731ac149be2d08599172d20ce0e488330c491dde2f98776a2ab187c419d1551065498e3b887431066498c21c4d0985f20b223b0c3150ec234222c9c5930a51499e1799266a4db0c0c32f84ec912f028444b52698afa01f434a8d8ca4cf0414164526381f24d1a930c6111709497e0918fc8a4bb143c2c8525ba2f6369a92bcc4b062a2e226ddcdbb07d91d7e3af858ea34b10ec2c98da68eef46942ec46958eee1a541ec4c918e760e725b9cb731921495642280b2a4a70e3406185930a5535ee1c68d7aa49f0a3467d514ba2964682926c42522b946ce8d98638a49710942f75249866a1c72923c10303ae0b2a922c60118e1490e0d88566a31f0e1c8c752418a2614da91dc5a5228948de2d2853aa46b0e1c8e85233804200dc1cd49438a26250a916c295068948ae03287eaa45345dc2b24baf8be22eba43dc09d10f5221e2ff85fd176503f607e888703311d66321875922a1489e1b883eea44b48942cd859d16ed48965cb85a3192937ae6f5864a8ebb45dc2b346e18dc21d72911c5ab0b89487e14a8212a43316e42b2921784fe1712909c6150a3617ba906c57915bd481e8aa861ea40b136420e844f129647fe1b891fd80be0e726b6c5f11ad947ee2be8a1ca3ef184c2f751f581c61b9a8dad1b5068d47c626c841d23d7018402e8454a3d30c8c8af51e3852a457a64dcc9b09a232228d5c5ad2356478c68951e599ba128a685c5991a16369a8edc5a10c8935ee6bd8da69aaf0e2c6ab8d7b9af61dda84bc315212d1b5e36b8710a3af01841cf51d1882e34d2671c38d19c5473e0e4915699db167c1c68ceca39711847875173a2e61dda201c4d3062a100a8e2c4d30c45470628685fb262d46ee30a82eaa3671b0c9b24d9d8846367269ac5f51a6936fe2fa848f0af235e234ec0590161100e1c6859b0bea19442ec8dbf0d3a1b5c20182411ac136ee1be8dbaa35b188c34791aa96e716645b951ab8a2216b42c751a58dae3582648cc910b42167c5ba4c919722168c6484b738b3a166c5b951a38522097a8cdc59b0b32324a8c3d1550c4945ce350843ca2cb338c6bb451d86fe14728a9c6130ac144a61bb83eea247180c95450f9a2f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3aa4182871301423b9c1b28407006200741d683c11b0e3b5a10dc60d0a7a0284018801d013e027420684610436396475283050e3a0ecc1b08ed31b0f464c1cf471d813a028472c87138e3a486c67b421b8a7a026c04e87130e3a486c10d8d871c160c140758d5884371c4c390917f08c2027c04e8e5101d636f4194821a9b0f14f43899285081a05f40368091013a09cc722928b01ba394c6c385c10ac93b2e29e80a1013a3b1c72a93fd1c82391476553fd8c1a3b9627d86289c8b05dc07584b10e261c7490d814095d318345c2486f929221e42be89028437027c04e8e511c763aa4389821b1ab121a67088e7104863a6a42bc85710d2027472b809f1d46231c43788fb860a3b1244fc0cf019a0b7c19d486f819e03346b2833690d3183431582f31052033c01781f51d1e027472b809f1d4603341988e451d8a0c14574485790de3b9443485710ade215a434c8fb019e00bc43481f71d1e0784179889e9dcb25242b88878928b355449f48fb8c56033c01786110b7607f477285431d1d21be43789450afa23ea9fdc5e1058d481e9038da6a5070c7c94192f2a7f30e346d353f781ce05fc08c53f591aa158a9f9c0e702354fc69078750848b09149c753ef834a14223b2d2af0ec94fb6338807ea7d705f47ff525b8b32496a9f4c32917f132862ff8ca0a7cf16e42e253e58c2a0bba9f1d3a51e52171282fd05f07dd4f868468fd305aa43a29efc0ed06d14f7618c831122bd4f6e02f92aca7b30a2c66381f503760b1a9ebc1c922994f5623683f0897f0a2c67d437d86fa12fc1f64df5862637d23c2c0210f094eee01b81f4a71314fc9a482b7058d4d662d48534a0ff4d6401c4d3d865217fc2ba90411a7a2292820c1e12711379e8208de71d01410682082050402413a820d041041641fa329c0670ca53a5e31d825f2645194e034806d1c890a6e10681ff1d2d072e0708269035a010411c820b0536194c0e543a7a776082c1d34fc58c623f1207ec0e702e203f29e9c04f01694f4697e837100754f2e6b884dd09364f2602f844ea78f0ca41578308a1c7138422a4befa1c6151c84041eb84ee07aa5dccbef06522ee27f0c40f1fc146de22f936aa24f0a2411a50a5a27a0c648db408d87120232234c5d708d14276893909d0a824292893c5470a86449a6c2cd8501ad4f161028f38a7870b141ae53bb80824eea7e4c211010d37e66fc8133024e3f427dacfb50266049c7e44fb5a78638f271bce3702663ed29e1c1291d6538de73e81291c6d4da61029368a78300f405253bf81d604629dec0eb02810e9e1d3829aa777082c03f53b9a40a12aa9a3c03d01013d9600f93b886170abc1854e259eca4d1c71253b9806a0e729dbc26905414ed62d48532a76706e414281f4a763088c9d7c2b505e2017416453ad8e460eb4008c011002e1b529d5c10b0ecd4ea62d3825ea74b0a340fd434b8d860d2a9d1c519076a159a9d0c105237d19262fd85ad0c910dfe2f484ab06fe0fba6efc6311bbd4e7e2f685e108f11d9e276814124361d9a933c2b524cd1f1e34687c6a73b0bc48df539b85e21f729cbc0611e9d3d5e2428f5719754e562a6854321e9350e3028d4323614e4e658859f192902ae203806d013205dc34c92af01554e468e481f89093027c04d825d10914d0601f80e901be05049a080809b8710346e1538f880e0d941d54da982ea36a2669c03f19a51df60bf877c9ecb04b40938f649f6b049c7da538d85de4e2e18b901ea7130abc16c517ba2f602329c3c123024239b29c2c0710bd617741755383855a16329c0c07100de38e47e08fa1041e04b47d782c51ec54dfe157831905b14df62d382a90b894dce2f7844105953d5e3d087431ead373e30a8dcea6e30bc417241bf837e08d29b7c55d25a14dae090936a8b1f16642c7525d8b3249726d3c5991b4d245e0c689168f93135c3e441cf8b52073a9b6cc8b00751d1e0928746a4b301a492c4a4182e62902396c0950e594dae0b88ffea6d31b1433b807f000a079a68dc0951a35476e2f991da85470a8c06b536789a217628c6c05f231a04229b1c5fd091a187a8c7c4d3231d4d8602f839a8a5707142954ca1994218827c3cf871d7e048c7e8535f80b6017c0b1535d813a02842554edf85ae3b5476f8eeca6b344dc96e535785c217ba9aac5df0bc203da9a8c515072a14ca485c4cf09a6242a09fc0dd027d4b1e963853aa3a3133c8e8534b986616b461a5347825a048471e5345a41200ea9a0d21b0ce54cf62ad85eea67706944db52c9863e2682833c18d066d3dde30a856683834b247bb81d50381418e82b906320cd4ce665c81850312059a99bc3ed0075073e28b81cf0a694cd69ba8563266716e411a5331830619a20e0c5a504c60704152524b8c2e492a996d0651dda080485342a584c609941528234a5bf075c96f504582d6059c07f9044a5cb0ad44a84df5843e091a3e4c4ef0f9137c66f88e631bea389a7bbc5a51eee4b249508631258a4cb401d8cf526120a7a1ebc07d07ad0a7e19f92e5053d4cbe962803aa65b169495085e30a694ca611c8344a2330e5420f8454a15f168c2ce8c08a063184c8185045813a00e27b5d11922093cf641690a91e7a090c8214f4f81423daa797cf2f215e3d3c120904c9e5f3cbc11c82431e853cbe797823d20894c9e191831f16594c9618f830aa0c7) (q (ReplayFast.packedGroup 6 0x8147c047599ea22adc7e54749956e3f0217ac2f5040e388a18dcde70eb20c6c3a48de70eb20c6c73947698ed22a342488a728ed3122c2438a708ebf0c8c75647599bce083410782031d0d1d261038e6e8e670c4452646ab8c064912350c59f16c5199618a8a248ca327046f689a484930c7c5d341978b361d6209bc41b23ed00960cb82488017002c00e8137013600bc012803109be41122e7d141233a44f2005c80b001615fc41145218b4a222a25ac8b511620f84461415d8136027c3d64137819e0334018815d034e04dc2d2833725fa4a8209bc15d001604dc468857b10a504de25a80cd02ba069c26f887b020a03e400587330af6217425a815d019a069c26f887b01f2041433283110e26064400585f1026e1fe43f8841719d904de2f88493026e10e421e85cf0a422eba09bc7490d421aac32881370b2e1da2399c7fd12621f4c48e46658cca002a1a4c31106911c4e485891909a2241a332c8b30fce1f4c45a415d90324e6c0178d75003a076440c939d02ba35d4050809b003a458c2d2864100760d4c14f415d805a00740ae87d0896b0334050802d003a02746aa84b5034e042426b84ab0bda4e7441482c8896b13fc6c5444389b618c41d1433187c2166c3af84b485eb08241088f7a82870bcc6b780cf0fde1902005c00b0062050c33f917682870bd44488d6511ba0c5448a814312b2166c463821f066224fc1f088c711ba033c06680a1013e0cdc18f90b88663028404e8d5509ae1f242568923125e138c2fa831f2245050e26984d102850bd62d3891505ea256400583a50062007404e917710f2240c8b187c90afa24fc4a483e11b3e0fec445839a863b17cc6da42f5801600c48bc40918bc217ac2b0408ba036049c7e6400b8116002c930809105ea0c74405884b10a6033c066809b013e110c1628331109e0c643d788b91091110e26f887a81230244389889f1dc90246050809d0122135c256409185ea009406680cf1b0a082422183390142027c04e80911fde41cc83784b1116a233418c889c81230bd401280cd019e36141048443013a0ce458a80670142026c04887331fee3fd478e8f9b1fe610241e480d908c209cc332938e8e670bd406780cd067208240128d8501421ccc849909109620f244774443819e033419c809f013a41d484a87331ff10c7601280cd019e361417a80a1013a3624315860f113e13d42dd831d0412422c7de90871fe2421484785411c890c7606684f5019e0ce4429884b109e21944308319204d0bd617a881886370824108820f206d002e6b2800a85a7087c463400b91ba210443c8959011608441048067019e028404d8091013e00bc21d88c700160aac448821f20d642b48558f3b215207dc1e4840706ca036418e831b0a7a4a1a005c00b019e0b4c055443b819e033419b40ab8136027c6a9408b819e027c017808b015610ec0fb926112b2254c4638d4f1122087c2dd84428dbf22d410f893a8887110c2a1854120e1110e861854720ed10ee04580ab10d20a4496980cf013e16946cf923b0706071445482ab05ea0bc415a89591122231c164859d043e37d407c83270dbe19044a18745099a110c209843b124521a69698d4f013e49844ac8879118e224410f8e9b052a23741788e9c815702ac43488a99a9e022a434c0cf10320aaa055cd7f01551f5675885471d0d088643482211c1a08e47094221847a090473940ab8116028404d8091013e027445692d3117a1f54454895911ba231c47d83191caa3a7c70a8ec71d5e3904110821f01ba101c0bb80eb01560c0c1f086b3028122f604580cf117a16ec2d285c4917b033c2d288bc91f7027c04e8ea311f6395a45ec5130c1a159c7c991449173026c04f8f3c915b026c04f88110b520982453c5e11da1228e77d85231e0d227e050809d0bbe215e26b84aa81174b4c0454143928a248a045c1430116215c9308952912b3a2c1018e7690af050c04588570a8e22542b8926110f1225606780cd005e252445c82f5066e234418f81f71d15050e045814310ad21be06785ba8e670c1445683231129050e067802f03fa033419d8143114e2534461854706523a2a0a1c0cf005e07f404f85bb02861ccc437854711460ca445e486f9d0a162c74c47339d3e162c7674143819e00bc0fe80a11d8e391c748909d05aa228a045c0cf019a050c04586150675022e44f87330116050c42b80cf019a21bc2f4847f06762e14050893f12b224bc2308ee707c22452437c56710de050a44fc1430142027426b84ab0bbe17a42b3886f913e18ac437408b8a7a215c050809b006200740458e091c8e1ccc2528d551b0e0e7c7214d8786ca101c1e083f91b320eb2399c0cd09ea1c4c3098ae909f61cca574c41b093611ea399c9231292215c018801d074224541c68903078a3b52045c09f011638ea38ec031003a0e72045c8571c96022c13a82691c9e170471e421b88960e7a045c0a11c8e0d9404e8e33081a12c404d8e090a7a0244045821b07cd022e0bd840d00da1cc404592850d220ecc06d845b1c6a141c724421b8142391c04d8e090062007438e414390ae028404d8031003a027c04e886f1d964ff458a821b1c66382471d8e4b1c8e12c4206836502860f9c38ec3f9073a390a0a1c4b1060a1ccc35981428e27033433f84f4843718345748ecb0a7a027c04e821b1cb6) (ReplayFast.packedGroup 6 0x14e04283cf07923c1c8b38f088083060c77a85451ded000604781bb00a63c4c77a811d02da381c1be804101be0004786822d1a2a45fc33b808707a23c42029cef5023a03540dc81f500a64dbc1678f09011e381c0938ef91e06060c0c381851dee33647878f05049e1df20dcc02122c606e47038ef5024e000438c8f0c837306c40dc8eff023a3be40c181851dee3c1418285c11dfe3bec780825d04722aa2127c69f0d4e4a74392824f035206c40dc8efb1dfe1c5c11b82391a3e3c02127c1f726de14f47848f11081a0f241a140419df2061478281871e1e047402080531519010677c81851e0a060c77b811d0372201c77f40019c0e047406f812700023c4c02981b11df6010403f8671245e09b40b681891216336408c40019c0e049c06f816d085206ec12780010006010492c8efb04de09d416ecf0126423bfa127c127023a06ec06f816d049e01fc0068d2e849f0df4033811d02da037c0dd8737247e3bdc13d81891e0908b67038f0d19fe1174787872f1e21047677a80d5045a0b3c0478e07023a0df4093807d1e263be42ad8183030e06c46908cd91e1e4dbc29e8f090efa118420686a70e4a0ec2116c0d503ea00840d891630ab6381a08ecf111c0e05b406a8cef0e5e083c1088f0f1df63c0c7808f9305be0b7416782e31dea3c141168ef90306347c77b8cd9049e151477f869f060a486c6ac81451e1612946dd405381aa07dc788936f1e1207d4167853d02da014c70383c90e5e3c3c2068ef508c20d0c8c0811c8e5f06340c38ef5045a3be2029cf1122c6222402992411146261a38cce0702da06c477d80410ab61c6478281850312063477c8ef519b23c3c06f845d00fe479c08c47199c0e06c42ad81b91dfe1c6477c8183100e3bda38cc3171e2208b477a455b9df6083c788437d92620df2239c4dd08a910a6207841108163c2478793d51e150df677c81851e0a061c458434388c20ec20ddc2cf01aa06ec0fa426d9e2208b670380df1e0a05b406a80d1019a33bc2398f13045a09b41078efb1e0606c47c98d2b13520b8c16e82cf0a7a155c78485ef07921c64787818b1dee33643978d310d4e45fc78387250cee24640408429000e0eb42038ce684db08b42398f131c0e037c782816d01aa019c677826d059e4d2477d8041274a07d49d9807f0a7a156c2ae8eff25c24724784892315b21034785837d1e1d09b62398f131c0e037c0b6826d1df6010439b807f1dee19c40c5922f1e1e1fe422c84611e1215741dd426d88e63c4c70380df1e0a26a478483c90e32021c7878671031648bc3978ef6845b381c06f8f0502da0354780826d0686084411682cf0e6a49aa116ce071e0a0d0c13680df1f263bec1d38237047208b477f44739c0e037c78284731dee062c45849a981aa1574690471981be05b41e48461081a26a413d826d1e26152e2e08f0088e72e940b68e07012a11cc7848541081e0f245c7854b041e06c477d4473832204e40c78095174a381c6778b85006e06c42398efb0166083c2af87192392102c1be8f0a970b03ac5d280d51c0e152c2058f0b170a0ddc0b680d501a2002c7038cef1f260b3c6988f0700c2459c7a791370ab24b748bb454b81d602540b680d50a952e9606a80d11c0e02f413a827b04de3bfc7828f010372368c0c48ef91dea3bdc0939321170b3bec020820f0e6e1e3e16781f48d0b019c13c85430daa1b2c00293ec8b0b01cc00580d719e6099c14582811dfe3bf478081af0b0a079c36486850f1e162c58ad1291e152ade8b18e06921700bc0148ab70aba242a55bc459006e00bc01480b31217242c7844a8d8c8e3c4a4b8c3cf129b45e41b78f068b0b002c2a185851e2506761428eff012e09fc780828d1e2601a413386cb0d6e191c78784ff09f63be47868343025206724a4c17d00d20b544a4928b25aa4b0400981ec929300340078dee928b099c13f82811dfa3c140d782d5128707b48f68dbc927f3c4c207841108163c247878f0b09de322a14bc40b052d24ee1348239053924c60938ef4924f13ec7864923812e09cc945491d908a45da48cc73b198124562a38f10837706c40dd82ca92171e948e54907851216ea36cc2750db123ee04b919491df24a477b48d1840e3c42466c7a51187002c78848bd84d601ac36a91d5035206bc11b84c51dfd2056000800f102922e60398f11001616e455c48b59dea33fc6f248b3a6123bea458c6471e1d22b62a68361081e0eca454cdbd26ee33da44fc2c7237e227602e810890f70844105906490d3405c628486598860c7c606486190c22edc1948bec90c30c8c18f8ba484932ee4191824888df11bc23585ee90bb4c9c5978329167d11ce23884732391214e8108e6302563e92427c12b026204cc7b0484b82a2063a411c823048208e478d48239e2a08f47d9480b8c2e11e20a4c4db02911ff680e8eba8ff3049c08e47f1a68a11923f7c361126917460bb85d08fcf00541d547d58faa414c84682011d811f563ea8209040639d23ead039041e3a223e8c7d10faa384c1038e0e8fab08241088f328fa33d449e28e1c8f5f406486844bb831612ec9014759a592268a3a4c2f50dea1ebc4938749040a1d623a4c7491e711ebe3d7820904223eec55b8f328f5f1ebc1038e39156e383a3d7ce250faa25c237ac6f51bc639b23d6c08f06350bd66ed82f51c62))) (q (ReplayFast.packedGroup 6 0x3c2477a82270a9a25241f58f050b160a1c77f40f382da02247878ef501ca02ec1168f0106560a0c13e811f1e263bfc34f8b2701e505b60448f0f001e3c2477a845f124d05160f5827f1e0208b477a828b1e0a05f40ce40f3802e3bdc0078f09094a130c38a8f0a8113022477e80f3051607aa079c0891dfa03cc1168f0104fe07aa079cf05001e3c240728ef501e61df493280891dfa05fc2308069044e4b544918eff050a0512079c0891dfa08ac780822d059e3bd40bf8033033a07d2044c0891e02003c78480f31e2615340f5800f1e123bd4072827d05023bfc78282d503ca1df20a2c033012e08d477f40f3811203cc7804089803e022455b40118a9a23440084089845a3bd40bf800f1e1211841138205122a004639180110765005e04480171e2603ce013802d018b000460340899e0207ac11680171e26031477e813926aa3bd40bb800f1e12089c0728001051e0a247828eff05aa0c1404480f3028a10342528f0f09ea109c95f4017818a3bf477a8177012a003c78482270a9a103c0f5816d1e0208b41d880171c0e0b542ab8f0482db07ac0078f09018a3bf42a68ef504fa0a0477f8f05035e251416a816d08be06ae4938f0e802f003c784840f1dea05dc113809500d21a44392923d0c9e031477e854d01ca496439581ed002e06ac1d68efb00fa4c2470340c5806603140f3822d03c63c020f3c0c503ce00cc0fe8285051609fc77f8f051e02160407941fd818a093a0f3c00f1e12009c0168001081e377478940f3801e3c2477a809502ee039411392d508be3c342308f0f00d20c1452084fd1df103160078139018a0a340f540c5a6aa02442b085e901ed003e3c68e07056214f407982cf1dea089c01a8027005a031477e82d51e0a3c0c00780bb02fe05c40bb810f1e1e3be477b83511252353477f8f01035e08140f3899b0ce2021c8bb846d06fa3c42007cef501e6031477e8f0305aa3c143c68e0703fa0ac429e82cf044e00042ab800f0f763c02007c227045a07f4158853d0f1a381c10288fb1dfe3bd407982d51e0a0b3c45e800f012a0cf4477400f845a22f4150800f205a1ba22abc281050e3c0477f822d040a23ea062c78d1c0e07f407982cf1dea01a4019853f276607d47888f011dfe0a2c11682111e0a05f40628d25063249449db41fd83fa155c78241fd856203cc77a803505aa3bf42ae81fc8aaf00d4013802d0002035c14781fc8a8b11648bb432b9dea009c01680010cb63c1446a82d51df9046e0938ef881e7007c55b832b1e0200d48bb842708b245e477a80e5023611b4787817f023e45fc079812709d7141c77c40f3845a14f477a822719de4da477e82dd0aba03cc7898ef70822346a08dc32b1e0208b401a9177084e460c786847919fe046c8bf86771e220f447e4411b9dea039422c846d19fe046a1f1c209102a1caa195cef501ca00d40f5827f050209f477e8f051dfe45dc8bc84590a7a1e640f2d1ed1a9103160168001018a3c040f2829791aa3bf2115c27f00661e3a0f2cef505aa06bc0628f0102fa025c034822701ca00d4013802d00020794369928b045616c46038f12818b3bd40be809700d2089c0728035052e3c2c0628efd05aa0794382928b1556102407acef909fe3c3a062ccef018a3bdc07980f505ba0ac601a9178852f031477b80f501e600d467782971dfa0b748bc4297818a3bdc77a817d012e01a411380e5006a06bc16a81e50da61c1494582b106560a546dc85491e1e1b14275917f0f31079693292c1023e1dac6a440c59dea05f40728545028a12942ab80e51dea05f42a28145044e025c25281e51dfa0b540628f0f035e01a401a82970166116496a8dbd07c6195a14bc53d052e352478986c511724e645558ef883cb025c1138ef502fa01a409c855b060645fc6928661006a00cc0f28f130d0a14f46458f0b0b1616da342cef502fa089c0728035006602cc22c92d50b030b3c0fc41e5851a15740f2455b806a00cc2ad8cf90aba0af497380b28ab73c4c205855799163c2a2a2cef502fa025c03482270d660c0c0448efd03d60a3401a81fd927e45da0f2c1fd01660b3c22c8dbc81131ad4044934f0d624b040d782d50e2e079414a8580876308b42a686e711650df61e88f0c868700042c28f1085bb15642af85ee849f00cc0fb422784ce07ae013802d0377000406b41b98aae4cf20b6c27908c215344a140c980021eea03fc0df02660202003c6c913361c9433883ad000e0212035c275044d014e16a885f03d501063278d48800306ec78880011dfa082403580df1df2060c0c28ef51dee3c1416a807f00820324352917f000a193c33b80530a7a07aa03fc06b01c23c041be85c11e2501ae1a180011dfa08240b6806b1e12151c1e493ad04ee3c1403f81b923ce021a035c0011dfa08241278f0f068605b48948f0b013201ac03f8f051a2e4b0477a827705aa1cac0f2853d002637ec1dd407f830a24c477c406ba2523c2c04c80011dfa08241278f0f068605b43428f1300d64e9c3df807f1e0e3bec00291670a7a1b546e2827105b901ae0008efd00d605b433883b11a31118e18890a4876309ac2a5434380023bf410480bf049e3c3c136c40d08122c54784424f80023bf40b6818d030e3bd47828ebd1df108b607081bb811e381a0dcc16d0312063477a8cd908c63c3a08ec26f0541) (q (ReplayFast.packedGroup 6 0xeb61d683b316050fae05188231f62090c7e143e3804200cc08443b395fa0eb41c38af481ff040c07f87f28763017c3c943ad923e2bf205fc4970ea21b3490786bb0756031c05f819886fb103422d83ab27e2125a1a1c0e919a50cae0b3805702c90c9602e805902d10ace1c691a48563164437f830885430ad49729212853b169c7e24297996e4ed2144c1d52579047e31f811f19e20b2a142c7890c5509f695d92fd0bdd09e63758bb2829313c40a4426d84da09e47308201201909e610581ff1cbd09b68038e5d040a4012127c5a71b4108e6019801f03b108b681f82091cfd08ae95d82ca844f351429b4215a75e4e6a0fec103059507b62bd81c90b420a5429391870ef21b0c35e9365026608520f5c519076a15820f3d0e9216a0c147fd41e5856a4e6c178835706b234b417341e386222952003c0071ea23cc411c8f4483773e1c0dd8f67026238fa0ddc12b024a389a0d5c2a906ad06767758eef0c8e3b22001c071000505b613888fa827b37e4429411f872a0e5c22692bc823b16a429c411b86520abc089848d1a81045e10f82af06520c4c18440f5864648b2020c485008103261c1852a818b0c5c8a54087843e431a029c0b502c5010620a838d09a610da00bc1d3020e0b2a008c28f1a1d003e3ac8323065226b2003c007216209048274007848608f4823400584fe4d249ce82aa800706c448c4001801e001478480730006001c77e826b011e381c102822d00ce00040088f110016035c1448eff012e005c94588fb25c214f4522894c802f00440028f0900e60004788800b01ae0a3c00b40119e22004478580991e260014784800f0006001c77e826b011e381c102822d00ce00042a185851e0a005c5a5872b06461b9408e40179e0a06040b980f48023001478484670a7a001c0028f0900063c4c0088f05001e3bf4135822d07e211644a48ef480230014784800f011e381c00180071dfa08141a1400f800a3c240078f1308163c2c49f83f0801f09b47878003000e3bf4135822d011e381c102800f00a63c140028f0900e62332007c0051e1201cc00084291e26003c78784091e1648c42dc8466801f10a47898ef5000a3c24047846d002e22e41dd4005801e031c002400f811e381c001822d000e3bf41358205122a047c78840058006001c77e826b011e381c102822d1dea001429e80111e263c4408f840d001d00460478e070006001c77e8ef504d608141168fe1081e00441e384610355001677a8003000e3bf4135808f1c0e0814116806700823c4c2a6840f0022092c36a872b0d96001408993ec80833bd400180071dfa023c7038f110a8e092c38f800f9e1e13fc00b4007800e0a1477f828d1e26000c116808f1c0e3c44108800f1df61d4c49d858b0dd23c2c9709227148a3c1a007c003000e3c440478e0704220a1477f826700e208b400781b100824e5c78383cf148a19e40439251053a087c5684087811e381c10892271e0e0f3c57c40418362000c0478e070422001c1428eff051a3c4c13380cf00e2003c785858b00822914783806100720dbc78483c915f1020e15f8918800f01c478880010016035a001cf011e22002c0b68003001600042a185471e263c2414187088007023c703800300e23bf4104886b011e381c001807300e23bf410488a7000e18541758ef501a6023c703800119de046c3ed40079e06000c00380d30191001e0478e0700e23bf410480071dea3c1413b805302fa37fc49884ea8007002c0478e070002000c104829680070314789800b011e381c0008083022e3bf42b28279027a035c77f80030502025c8c48f052582266c338819d010e3bd467f817d05aa10a41f1419d811e381c1e783d11e0e3c347ca84291a2e3c3a08bc00b022d020e005808302db045c77e4145a39207da041c0c51e26002c0478e07000209e409e80d71dfe000c8c4899b0ce2020c784840f023d020e0478e0712e2023c70380830086253208fc3c90cc5031600580c482372af408d411780022352029cef502fa22d2003c0071dea002c000807500061c2478483c901be3be427f85071e1e11f423089d6800f037c0298ef88007381c06f8ef9045a3c0405f828304fe09f47898efd1dfe150c104918900063c241e48053000d000e70380df1df23bd400180538a0e33fa001c22d1e0209fc77e82811e0a0b5410482831e26150c13e8eff2312266c33886c522fe02ec029811708b2000c04283cf163a3c1a079c3c91269010600080710cf2494433880670016035c46a828d05163c047898f05045a08445a583250239005e77c8e070082005c2a540419186000460380f2802f005c000807100823bf2079cef91c0e3c0400b81ba80831c1c8cf82cf06763c1200bc28d051e3bf48cf8f04801f00d40078f09002e3bdc020840d080e3c3c785808989860fb2020c1eb02da051477e800f1e123bd411380f300820674789854d12923c1414082871e023bfc46891890d921c9468e88ad1e1645a4783404182da051477e80891e1e003c7848ef501ca02ec1168f0106560a0c13e811f1e263bfc352854d008106760b681451dfa3bd411380e5051e0a247828eff02fa0b546b540f382da051477e80891e1e005c77b8ef5044e03942618f0b013203cc0ce8f13051e3c140be82b2833b03cc00b8ef701123c3c2618f0b094a05b40a28efd001e) (ReplayFast.packedGroup 6 0xce40dd813d245506ee48688ff00ca226c46480d100de064491581a70376041491585ff00e23724249885523423f4484487ab05aa0d2a42ac29100ca2154482829503aa21fa19cc3390322243447f8065113617fc464848123421eac36192f3115d0ce6032889b1192034c068806f24560ce4191808a8ad301bc632421b80ca226c48688ff119201bc015851f18be15a4240821b17de0644632cdf124552fbe03292b9115d15a6032851f18ca37242b488e911362fbc089922a97df243447f8fd1091a48aa2b4c0651136243447f88c901a60344039807106720c8c24d856919fa23dc2718bef22d9317e032889b01a603440388c5e98cb019444d80d301a201c4015801b085a0e7c62fd0831f9e0b5419c90e0921b3d1c62f490580e201bc6ea48e5921a24144724c5f81a6034419c88c900e601c4032889b0646317c315860d17de23da62fc07127c130562cc9262981b082c7494577981a15dc657857d190515de2bb857118fd303657d8b250ade2ca2048c5eb0bc2179c2f68567249e024245fc061117d30161898a2497db31f46938b6a837f0a1c0df4bb997ea15e46024bb38ae244ea5d3c4e108ad2e9628b81b10a692e3e04e8fe68d7f072435f829a970b024c04c8f2696d32a6c2728a949697185c23d90b30bca17b457e4b218be617d464e4b1589ba115a57ed24b20fd2b6656c90ce872710d40268392917317a445c4ae788ce191256cd0cd08be3f1a23cc4230c1e13bc23c442b888a10aa567c5f126a52af68ba8c98956f11743a84aab98be32241c58c8e951b45048a485ca9497448485f858b222d29160ba817f1f5929062698a7093d7108c23c49a9a2024e54846499b9526134c5454971a26e4d5a260c16302d6136c7c744bb89821fec25d8450929b116c22e8fd6929317842f58562928b49bc5c9859d1961156e2ad83468f830c643e09190927f17cc92d4871863221c249dc31f121524d653c8575141924c618c82af228240446a087ab024205d49b586c324ca0d1435d80e3033124a60c88740924f13cc40549238926125453849158252387a485c34726b6229247dc8fb0af615fc61848fba41a2b9a477d1792165234e46986ba91a30c8c8da43b991a20ee2469d2650ea1234618f83291471233620d8836918706449a648bd86321d0245cc0f70fe522d618c830a9167451c68948b19ef24e1c7d648ad93b616644ef46d38da632ea453c27704e641b2451c31f203d06fe2f085e70bda06fa184c30b06121d448f6918887670ecc2554897897e158a3a9c16f0ea51b9e2cf86e68aa718042a944f182de13c20a1c2f702850a6e2ce8df482f3082c14d413f82f204fa441c4071fb507ae30981ea853f485414f487581b24d1a435c2a92751217e30993a290a7116c6e148238b4e3eaa40ac4d919691b7e20d93ca828f0614318828f112e19bc008800b1bee02746af84ff1c0212c49048dc7013618ec60a8261028e1b7c6db48079bb218c49b647f9856a4932219c59908651fbe2d393028fb717d46be474781ce1d1a3dfc5a705491dde2cf87768f77180c8cb47998b3e494a3c9c1251cd51e3e18893248f1318c46d646e18c2e4a8a331c6630dc11df62bc8b208ed70dbc1bc84548eb301748dc475381b606623a8c177277d1cf611e93c08e6f03748ad4735831233ca397c3c10fdd1cae2ef8e8c8e470a2c0fd471f893a16da38cc5a710e91c5e18c87088c131824820469583ee34ac28b8534811b02341c48694838707c40e1471589ba16da384c2af1acd1c1e2fa8cbc8e0b180c18f930d1bd2193237fc7710a161492374c8d319891b9e2698ce28dcb17c47f2411189be4fba086c111021a482a36ad16b106d1b4e9ad92f28117022c75c45538a22154a366c5f30bea319a11ac51b04691b260ea92ac8cc7198c24489ea8cc7198c246849318c9198e4ea848513ad11de04b92f68437017c10d43eb87d6208c78c437f883a126c277893706e211da159c6b30565051617482eb05160512159c66316ca2ab43428993256e0acc1bf85dd0c1e1834313930b16ce2db45b584870ae24cb21bfc6850cc62cc455692b713260b04314848106fe17a498586cd16dd0dfe3318aad0d0a4adc15986c505820dfc2f785a50a7614549b046c584760c04101832086ff2dac342866316622ab415982c116ca0ec42f7837f16da07842b8909b071a2d8a1bfc88310fe03fc51242b381f2198c34282f716a22d943628627056648ec17b92b70da603e45b28b510d8a189c1598b6f0902264c1608aad1662220c43f86cd0bde0b7467d86c901fe035490c84170f0e18fc1bf8b688da7476442e82528d9303e45b28b6f16d62ab43648b308d9b2dac5b280f908261794364c3b116c61664269838d1ac235ec1078e43022619fc5b342b3955a2db49f185970c7616949c88b6b16c62dbc209857109a60aca362c99316620fcc31481fb0c1e0a2c5b38323090e044c7ec46b5a01e3ef40938e888d670bcc3ee469185ee1a1616386798bc218aa331c1051449198617b82c70bc218b232bc4a10c5d032e24e80ca8b6f106c668844f00be16161ce836f08f5160615a92fa8ab746a416c4557855e4f322a5d19906b514ae0b881988a4f04bc3ba44f1825a4d02275c5992529119e2338a2306222882233c3150626292a21bc073159d10a62fa873c8767052c0a8818b094d)))) (q (q (ReplayFast.packedGroup 6 0x41420e90e3179a0ca4683888918ea1c2408986dd1ed23904388812d25e51ab66018c79020a13845e689e11766114424086ad1a0e31d2356c3290f761ab4384472d81c61cb2668c10509c226942408cd11a2901be636806f23a105b619482af0bf22a348a0909f0f421e7c3d5883502ea1bec37786c308224f1c16c930d01c605b26a9c4d30dc93546633849313b53536538849319d11ba60d28d5d0dd204426a2cbc1092626925f7c48117de45b2347c68f14e134c6302864525521bc43e184e305b2192c0ed85ab157934be075876699fb34bc698849319f934c64e08311135d34be5fb831118551de63bc8a709a5b1d7c5d6875f06522f8a692cbcd175a2e6c5e28bc309ca228a68fc97f02262bc268ec5f31aa1346e06887190e6534662ba8c7a9a2f15ec5064d15979a12345e14d0f883633c2684c4d114dd23a622a85d70842107c0e981cd00711cce39988e917c500ae01581689a0713840828257174e337c67fc0611b5533f66018311186d33e65fe8311186133de902881499e7087c23140d181a22f8c18a8b40976704142f68d08971f0f8c165477994fa121453946bd83923dd414a87790d7a2eca00dc01b171d2d2e00d8b4a9173006c45c4afd80362bf23acc01b0eb125c600d89708e6b006c39a46e980361ba2144c01b051108ae00d822a852f006c14b47f380361fca678c01b24f103fe00d80fe823f006c08f427d803609f2150c01b0541152e00d854a99df006c918491980362462041c01b010533b600d9396980f006c603401180360042673c01b25c532de00d8cb68547006c1514ce380364b6a66cc01b1e9d1fe600d87f89983006c96f45818036160265ec01b257532d600d92bc9957006c89b4c8f803649ea3fbc01b0fed2ae600d8ab89913006c6a64c65803632aa611c01b18451e9600d87a48cb7006c32d4c5f8036466262dc01b22b92fc600d916081af006c06b4039803600e25cec01b227d243e00d914291ff47843bd48d991b22be247ec38d13a519963328a5e91e7133c2698c5a91db0e3453748e98622297a46fc59f0b323182464c4d314dd01062ec86430e8a4b3c4648c29186e010461648c99192087c89e8bcd177e01045e148c998c232140208c72912744a423f44ad912612b244dc57b15a1207e15a891c8fd71b9c770470789261c1a350c5a10d411a3e2678a748b6b17fc56745af86264c62183c57b0ada2bda17fc50f07c216bc2da868f0d5e2e7417f9150832f143c1f08417071a134c1888d3524b6065c6e0861d060d1c1e3738d7681a30c4c1888b5080e302c46cb805708a901be636927f18fd01961c68c2a80574cc40b540298036040c96c402783e24a0200dc01b01a200ac037802705ee3d1c166866109421e7403888f91989009e015806f05ee009c03784a10e0d009e013801b00ca1fac40f8df30212137c014481f8056069440f47078c5e01ba337c4150e0d06ee0ea85a91b1d01be03792d680e7167c9b340718056009c00d929b021101be47f922b00ca01bc44d80711b92124c8a087a10e86372403288df00e623246eb407389a619bc013801b01f2042421e84df197e340a038c66f09ba19041d1806500de226c94980650b4a23cc93b88fc80df48ac039806f00ca23a4246802b00e24dc426e806501a2009c18b901f09c61394476841d0ffe052c4879015279d01ce915806f00e6106c30b847b19ba1204271938b005601c49b8406f805601c46e4806f26e2124c0158317203e138c17881ba80df00ac2518dd7034a00ac03782f102792fbe271811095b310542ab45d78bae0b2a472c105183a17b48714257820a30742f68450805300ac337801b005219041ae825711c9043e08781811a8124368408eb9041243a242ac85505952416084939c91ef042416548e5997e0762464c02b0cde006c99d88b583d202d2457c2f70c5d21562f68cde8ffb13645f843eba4be3e0a136c26d1f6a04cc0948e3703fe38e2069c2211e5e04ac1f5402ba5ae19bc06980d100e201bc00d802910aa0aac18d81d90056069c26f8cbe805701bc06992d710aa0aac038802b06360b1417a922b0dea389409087fd040e4e0243fd1930942177c66f48558b4e019433792a1103d1ff60378121025a39323b0c2ef0bda11ea395c5a10ec1175e2f684548ad3138c3e64465862a0c64994913c887316a4950434b8176020219cc59f0a1a45ea16ac175033106ee03980710e563372015c90d119200ac1c181bb05aa086c6eb42d59b9215a407c88ff00ca01cc037922b027a124c2518cbb0f421bec3a182d51ad218dc47687c909de108c09c88af19ba22d444d42d58df61d0c6b4843911da175c3e481390f1e22ba0ddc02b0706243447f88c901a248ac0d381bb043704146c090e2837706440328dc9092606ec44d821b212e4a4a10dc3831ba223920ddc06500e20b949c28317037618d418a887f1b9e1f740ea88f7038a470447941bb80ca01cc03883470e224d0c7bb91a10bf623da015c2d5121a06ec10d80710e5623fc06880730056006c91581a7274237241cf8493067243b216ac90d0376086c06881a727420b5219cc4fd23c90b5606888c9121a06ec10d938500e21cac032866f01a601cc42a92f111d2128c2328ad8843715a49c280710e5619bc037922b027a086c22592f10945086e03787fc83770194037821b11e6) (q (ReplayFast.packedGroup 6 0x7742e28cfd0746165c94f81ed0c89193636f856c8b6719ac240861d11f6185400585b303e6035c4938149273e1794213811b09be141444f82df1095046e24085f10a120e8c0c881a1253e2dcc332868f0c8a046c387831f26ca2b422d9c481157907b62d9864d15de07b463346ada7921142335c57f0af2123c585464d8b6627b426889e28b67123c479459390ca15e45fb456d873a23322adc4e32719152e3ac8454895f03b40a8443d89ca404a219c4ef1b391096080803888270a5498644058bd2158a200c1f11eed0d1e2128cf085ff3bb4996887b0a7e43720cbcd0914e904464648a4118ad03f6251846f22a501ce09080fc80df010453e806f0082300c63f8111034a137c5e6832913c201cc63681051a0e4cec0b28c75244204e438481130de20bec37d81e925de2dc2039c4df190a143c4f08afb034a0abc2f983290c0a01cc0cb86fd0dba1b8c38490410826105c63a8c8318f224dc27786131125065e642930f278e04e410b821f02ca2dc4162886a80e732142f9831316e207a43188c79082e0bfc631406f808231fc03985f300de120453e8c03186e0c445e683290c0a137c08d8197021631b20cbc4d318c5046e3a088c3255101be020806f14f901ce2cf8c6280df010461b8c0306662f34642806f0e221ab2037cc7f0b320c4415785f3065231b40378c790c6207a45b88c6309a6349a020c041032e01cc53b8a4d0652046c2718d1722d90c3e24d88cc8237259408d8a730617106c24d86d480e701046a6819700e6010465d87a114ee2934194914b0b564df45388c05144a23248ed414989de27aa039c041029228ec3998d2d00e6293452f84dd14ee0abc24085ff061e064428484e322da19346f68d430ada15ec3e187c501c61c6c09486fb0dba06649e382d906161aea187c2af090217fc48588d1250634e42ad856d09c616ac22e81db14f22af45394309883a4ee2039c733149a29dc52f84dd00e505260208149032e1ccc696830914990c2e9609188861312045388a7714be124c2428309032229bc464859f04d10c2615785ff068e242c69c855b0e1e15b42bd86fb061109a62f8864522be4a9c3e1829109c6172c28485ab03bb18fc2e24197808228ea0a4c04114761ccc6968a4d14be10cc538411189be069494d8cc50e7223e40c487bc808301040cb814903ba04442408d0283bb17fc0d2831706524dec1858bfc822332ec3cf86ef0f4217fc26f901f2296138c2088111093609a415782db05b2101446f82af09361b4437d84df034a041499d81651fc6023c68f80a3027234f40ee930f25de0c3c31b86d90b160db4200871916c510164ed811b18dd09a64d78c0117ea2fe43058bfb102a04147f141498082065c5e38bcb0bf209a418b8cd1029109a60d2937b1662473c560414989be2f2c80f914b09c616ac2d681111792126c5e184e5178a18c420e88150f6a05241f88cef24e24caa0cbc0411032065c2ff8269065217fc0d284050902198c08884e309e619342a58c5f0f861e942e286fb26fa093c94f813925dd10162028329055e17fc65d87a10f3e1dc4377839905b2023c21e8aef18d615ec8e7914d095e2d9221ec4df0be210f42bd87eb18c2473c8a68b63095f07fc154833f03d110f6576891f15f2134c1a08d2707462ab2202cc6706520abc2f889db0926452c2d5808f18ba134c5f682a91c5e07a2134c1a517fa09a418b937b06172d0456891cf180109a65fb826911362fba134c1a509be32ec3d086d10e862fd42cf838d09a610142c9843c832f01040d28bc70bf2065c18b937b16622b048e78bca832f17e45e08ac10af62fbc3f58bbe808301040cb8d2d061612bc13489c10236341c616426989c216cc0398481021704145d98cde80e70abc2f89141106a2a3436982691a821e849a184e3021e10440c8811b02161bec284878f0936316403987668b67276c08d8d0718dd12be68d85e7252110ce15785ff228220d454686d31a8209a43d0841102ea048408d810b0df619ac3b3878e8617065c1998d2d008223c4498830a84d30abc8a08835151a1b4c6a087a10f56104437d86c3278e1e3c98682690e590c2e26f82af0bfe10cc4e08c2b186a124c08d8599228220d48a58d41021e2ebc3d084110216133c37d8767061510ce157843311ce238c63589d50b32143c25784810b66350c09488d08b67046c15785ff0be2138c284819118ae4a0c69c88710e821344208871b275512be08d82af0bfe17c48a08835151a1b4c08787a1082216cc0ca84af24d910ce15785f10f92120424992990cc610cc456856d13ba34c426989d28f930abc2ff9141106a1b4c3d084e303221bec284878f0946237c09c87c911e62eba498c4df01a20e8c47ac631265d23c66338cf9186223d44788c7d13b60d9e2ff8493023620d454686d3126205d420885b3032a19ac9364197866634b40208bfd09be17fc6008599032e2d048e78ad0832f30042d386410bb6178c318803b04a60f6c64591ab17fe159c9ba930906ce097a020cbc7173601045d68b9b020a33446838bb321c6228c69284e3244e2052020cbc1175a0c442f88bcb0b32065c31881e916622efc20184d307b624dc02041978b322f042f88bc5032e2efa6acc113055e0ca46ac8d669a2b0ca48a392cf1a2a46c26acc6f11a861bec68ac4e3061604e43ff471193c2) (ReplayFast.packedGroup 6 0x31430d80410cd632ec3d086fb018a186c2f880410afe15e4173877d16462ad44c382af065220d46a092ef2296349c08784a9082234ba3cbc0410afe19ac173877d062205b23bec0c5158215e45644743801602441da8cbc81df03bc084416b80b201740b5471b8a2637341b7875c8dc7106c28992f085030e541404433926e44a421946e186b2196c28446d389261254577455b89a6283a2a5c5150e350a260058c5a8503144c1cb855a818b03142d2800b050213749a8854b0da6073c21282888a97007c1cb854b0ef91b4e06281c1016e0a0436987ff1269152e9a8800b0a6617a42f185dd0a951b4e2d29351001618546cf923b0a26018444487cd01ae15d48bb875d125607c42e08b9d0ab60a7c13e45758836126c4934281850203140ea8281018a1694150c53b0a6a4b1c2f5805f19c90a0606286e30a2a008c2d28ceb03820a8401a886519aa17c414085c50ffe16ec06a89050296119c2ba4281818a1b8c01b85a503820a843e982810dc20b922bac8570da615d453c46e1818a169430d81c10dc20a8437180370fa614546758023258e4c2448d87d909461d0c3d887c285030a04155800b065e317a371c0c503820a84371879690cb04443ffc57f0ae628623ecc61b0ef215fc2b9848916251b8e2d285170fa617742f586e305de1f6498342a1801618546cf923b00c21ffc01a837306de0dc46cb8dcd05424c2401d829f268a487467a8819865e323a3ffc5130f2d1f262b6803a8dc3031437086170b4a33543e484fb19ba45e48b38cc28dc3144c3e685a5001633543cb80d7076a1b823e9c1f725a2485a3e6c6150b7207cc2b147c98b4a3354388847b1f3e0dbc3cb47c5944a168c53747978b4a3e7c3cb85348eab06243aa47c3a62e14d23ded1ef04c11e3e18b834f2446452a369caed15ee2be43698af28efb002c29d8535072e32da3acd309111214ea3a1c7430aea15fc4ee474392fe15cc4c4472d94e215fc508471b8a2e10920d5d37d002206aa371c2eb0dc60ba2388c51511dd1b8e5d292f48da7166c1f091ac8ad303e43e944d9806e008c0ec40c5818a0c1a255c037045d0c1e3be83070efa346457a42e78ad22b42062c615018a1b4c17386d30dc50b9e19782b505e24e6c9d882e6883b107426c83b301da12aa371c00b05e24e6c9d882e5065a035a36ed3b105d51b660058c5f27ce035a369c00b26fa16e406b832f0da51b56005937d0b5616e48a580d7062e1b4e0d1937a8d5b133c2698b008b2718c420e85ee8adb246c14f455b973a339a11ac28704690c2601083088977017c165430983a60b2c0dcc0570f7d046e2d38264818b046c0dc80c509c616ac26e800b0f9a120468184bb06124b143d2803b0b7a45ba0f6c489092a2612062c1b90236031427d856c8373046c06284f7033a186c25184e3011e0edc1d18b7311f617e480f88a30b262ee42698baf062a1b54068411b91f607b408d86ad090232ec3d087710b56452c18f83172686137415a861b00161b4c9f281f111ea13741d181b90842107c20e93310ab60542369c8fb0be21ffc9628bb900760e8c36983151a361b562bf8aa88d5b1374005850919ee16f4008861da58a00ec8b8448d891a12545fc411b818a185408d861d0c624b14047803b05be04ea30ec615018a046c0f881ed09ba0ad430d800b103e15842f48519084a11549568f650005109608384248adb15b435641ed818a186c25180c5033a23ec1cc861d0b561854047914b076e0c7c40f8edf03d9187630a80c5023607cc1cc819d0be2023c65d83b70f42207c2b08edf0bd214642d983ef0c3a133426f87330c89187600583a30a12129c611861c8b6716cc46f8c7c8da72dcc9b38b4915aa2fec6c68c188d5b18542b09177083e0dbc41b456d89ba17a428c86ad073a20da0f6cad10af62ff20cec66b033a15ec637848518cd0676578848515dd046e2b289490ac6178c48e40c5833a16ac062811b0f9a138c24d81ec8ad315e456b419d818a07ac36f849b0ad903f62f484710ac103160ce84fb018a03f430a855d033a11fc2f285bd0fc9031615a80fd023603120cec0fd0b56046c15a8569018a157423e40c58b56185406282ee81fb067427d80fc866f00a40b540fd856a067430a861b0da607cc36a82e9069a03f41648337267e04ea36ac1eb0c2a0b7c1a692fd01f91b4e0ce850103d6046c2b28c992252178c28d893719760e8c5b9861b0016141c2ad861d8c3617c43d093430c3a321c71486d1a6ce2a3a30ecdb115cd156e014816b05da4ab21a6c5e90ab211fa0cec11b0016067427980d70c2a0ad40f9855a833b002c15a83990236023c1db86d101ae249c8ba8abd084e009c57e834d09be077444f82ab05be074c7b5819d1a66418a1a6c00b01ae023c1db839911f614241d18191034206145b9834d0c391b460f98abc8c3b3dac0ce8d6d079e1cca1a6c3990c6e17e47b5819d069a08441d641ed8836202a08dc4810c2a046c32683b515d1046e0f685b90016046c27980d6823712040f6866b253216cc15a85b90b56187447d86150be2002c06b8927029211f42f2855d02360bbc26684df062e1ccc6a345b391be166c62e41ed890207ac32685b309e6002c0f681f301ad07b624081eb0c9a0ad42d984ef09e6138c33588fb0c2a002c64c850b0bc60bbc18b91c30f86035c30d85f10502))) (q (ReplayFast.packedGroup 6 0x1e7c1c181c504364a242f682ad0bc217ac51e84310ffe4b143f580410bfe481c1c1821b22aa07142cc890b113a16d438991a70fa510c68a0879f0dde1e8437d85ff22aa16642fe85b508621c5c85081c915a51fae3f5843113c616d2518c5ff0c360be4020861f147a1e843b8914d038a4ad451881c916aa1fac5a94a3d8082186c2ff85a70c3e1e843b8914d038a4a242f392a0946f222409d4a3195c61fac5704a2b9116179409d92b708a92426484830a91e723cc54e49e386220c545a1489da2821e8437d889d16fa428460743b58c26106c24d83b4826b353c2d485350bd6278a086c10d026927ce59c86e7166527ae7cb8eed025a40d24f1d24719c5268e1888a368ff342bc5a642979b360a5c08e85eb002d1cf62f287f88aef144c388434d8bba0d3207ec61301f90c1e183857688f3127c23c442b81b21cf20b6cd7302d9009e28d802684af138412b437386e610aa4cbc0951709263e2f88b2080a30144947471f8c760a92028c01f0ee618f4318804f00a200aa086c0690219183e307871e913f0ad444f476782f61d9a3fcc5e90ff11d1e01f87468d2b09fc34a434382620d0a198c4d106610e9e07083a6930b04c4669477789a61dda14bcd4f052d24d666087d29263017c3ce492b94ca294a48fc3150622263a487c90f0926123c4e0490f938a1254615490b92162d541898be692170c541888b448ef3258c18889608bfb17f430f879f0dde1e843bc84670c6e17c490391550a1e0e0c0e288e5121e247c1898be712162fa248fc5f10e2e2d5c56c8b3e921f119c2fe9207070645540e288e50a1e187c3cf86ef0f421de431b85f1062a0c4438b8b47121710549c18c14910f29ac18a8a328bfb17f42ff888706222e8247bc8f714c12416535831114b523ee24a848913e923de1888a4e91e7010454487eb152123c62d3888a91df448489783c31de5238e88f912d07863bc246fd10b1d9a0f0c88347ff926e44a43ff441d87de1072389c4cd26ba1c4a468c38b0712278a466c495091227cc68589f49193005c64847378bde1cec22293608dbf106c6b886df020233c22c6c0930e6d0326064821a886317c42878d0b08621632461c1231fd51c5e5aa8b4516f21c5c4cb4469822611a46b347099532134454444a989520c64515870912b9043e0878a08915b069426f933b01da059a451ca57062229a244ec5ad15191ffe27787fe913700dc1bc890e9127283c2688a1490e32a442698a8890cb3f340958eb88f7b07a417c8dca8bf7169c3de886a83770be40dd457f8bf615fa42bca310626296241aca0f0b36286a403c037006a008c0ec88f68847108c253912908f91cb639689a28fff108c23f47d986b2063423f47d3858e0b340818cbc8f2f00a416547798ef20c541888b2c8ef32e641898b2e8e87298c2698a608e5b273c4c8811713591b4e16386d305911b662dc85648dab331c9a483568da708e444e466b856e2e3a325d243121d15ce51f84d31479156e2ad8a10808301043258573008224d22b9c0410c9615ca2bfc5fd0bfe2f4a2b9c5730afe010450c464d89de0c2a325c1c1060d12163de825e88530e1c214416d89c2041488c825708a2108462d4041808212140b64579883a252a1e2c3c516c6166c5b743c58b3a168c630416d82da1f4a173c6a116d6167463e419d872a0adc212416d833a4a94020819d0a7a192c2bc80c510c20ccc2d3857f0f2e0b9c47d831102da0f14403888a8c97010426e85a700160a749be8641258a1b6401d81a30f4a142424086d48b9f43c41e48ebe833b01040ce8485818a13742d293512476367c00581d10c8219ac21285db1ae21c6a23dc29f06b50ed632683b508f509a654b84d115090676020819d0afe15e46838b11091215e42bf8797228246742e7419d8af215fc50b404180824a94020819d03821cb20cec19d008203143a1864b192e4a5c247848504d1192e0628041033a1d0c91d8d9f0b4a1b4c2d5864b0afe34b48a5464b8bf246843cf91470c951d0e91d81d11b3e018400585130c261d0c19993d10bde109c48c464b847e192a134cb670b3a09a2369c5c526921e3a0cec0412476367c2d280c50be21b4c3bc819d178222245b28c6b17ee06cc1578329043e349c1938be48ef34a94020419d8da6010430d81c10fb206743bc47d9818a01042d2923b03a219ac3698d9f070607040ce871b0bb61904266878f0b5628ec7ab93e922951e3e58e85648da7010495286d30afe010491d8d9f018a06cc2f88889158a2c345578ad30652087c15783271a4e133465f43b389ae0eca369c48f033a010491d8d9f00c2169406281d10cd61c6c2ed839b06de159432085c10a0a0d6c3c7835c8cd74d249f381f4833b0104309923b1b3e018406287430fbe0e6c9e88cc710bd043e1898a048083043c0ce804084d312042f8848517862d9c1348c588083010436a853d0da50106062861b008215fc3ec879716160b9c1578b23156a17c41948d2709a62c0a2e7cab51646045c17344a9843e173a087c10f095219ac6a844a98af215ec254410f818a186c02087d90f2e15fc087853d0ffe1b4e36988fa8fff4df42d5914b06522b5a3ecc0c50c3615e402047d3818a1f0e30d80408f2f0314564857f178d09a6191831509a624a4134477d8fe6158a369c0c50c361e5a087c459021d12a6369897e821f) (q (ReplayFast.packedGroup 6 0x24c61f8891a921740e479a824120d924264fa84e513f123ee4f789fd13f21e644f348f3a4e60e7a45fc3bb1dbd153e01a802302110e1e2a7896512d20e1c4b3489d900a292c1e186e69133141c1ae48879cf63a0c2c58e7090673a841208e7890533a8476d858b1da5203602f8061059920167748eab0b163bca3ffc2d721e51fae4cf848b170d1f4e4c6848b162d1f0e3d6872306b51dae17888288c9717a42ef864a8eb3263458b8acd0eb2044c7f44759962e0ea4594472d962e2b343058b1e8e2f0b143b591768e2744e4864858b22651b9e89791250b16430236ed2b7261222242eb46d1960e27a45bb807d0441188e65184e5195117fe1788829196917f695b93090599174e9cd85b5856a1b72196c2f727360ad4308832d1a420baa2b9c4250591149629290ec89d717cc27545578ab20baa292cebf078643c2254cdd103aa24c416644938bea188c344838b0a4a174c69a42978c6e0a5c53f4489944e13445164431949e134452a422b84562982217c9510fe6339a211c09f0136098a1bfd2211d110c662ce8d7885b7135c2778422852f166c368406587120192115c4d114cd06e62cd8b42821744642eb8397196903d60e6822a81930e0c472407780ee032407a89ab092a2f2a07ac0c900ee4a6408585ff0192010407a89cf0c421e7c8a389088217032407a807711f6277a07ac0f500ee12540648a7a81eb01dc2498495019210bc63540c980ee032407a810b134e123c4d2410b819203d403b810b12bd03d607a8077092a032451d40f580ee1254064842f1a89032606481b901ea17fc03b8041052e18843d087ab0df61b0c94f90a1001e48b44bd4297819203d402088a50f421bec39640c9837201dc020849509260a5c0648bf6837303d42ff8077090201042f881b906321224265862126860b6c20d848d0b6a1334218837f089d12362ce859b1329122618c81b912c50c6618c8077090205b218cc1b901ea01dc2408319091a12a426585ff00822dcc24444cb862a2572254c481235d12360dc8077085e0b6a244c621268617c44b78d0b07063e44218c96d26ce259a217c0770217120430d810a863306e407a8991139649dc4be41b981ea17fc03b84810082186c24a81b9061e0f14085866506fe065c56741b980ee0a5c02081b8852f01dc24a80f50bfe01045a886210f421bec08b8be28373032424640f58c3617f407a82f9037103d614b80f50bfa01dc02085ff0c421e842f8896f12d2143c685842f0aae258214bc0770902186c14b80f50bfa17fc02086210f421dc418c830f0706369c4b7431981ea17f416d807681eb010403b8319019203d424985fd14a10c6607a890f00ed03d603b84810c3603d414bc1d51a9e215414b819d25110b6e4b5848912c903d603b84950f8503262ff86210f3e1bbc18882af06320b6c0948ca080ef010407a80c915962eec31287ab0d8610c459d8077245910c607a80c90952291a1a2c63109ae0e8a064c0410bfe187c3d586c301ea0324265888708620d1418c8a5a868b0d1450d82951465132e06485ff01ea186c17c81b90e2623ca218c0c901ea29aa064c61b05f2032402084308193010430d82f901ea17fc30f87a10f561b0c06484a9037615cc2658b23172248b418c8c1e8997132c3738b7518120c649164573961a2dfc9168319182112a607a861b05f212a2265cb0d0dce2c12254c1e909960ccc6e540c98bfe03d430d82f9019206ec62380410862010430f87a10ae6313a0ddc2ad0951032607a861b019206ec62740c981ea186c17c87170b4e03d42ff861b05f203242cf8c3c8193010430f87a10ee2032462386e5099e377c6264717808217fc30f87a10ee218d40648c470ae71b9c61e40c981924ad207ac0410eb218943d586c301ea1c5c5038573077248b22b9c0f50ae61c5c50f475981ea28e438bc57301ea186c17c80410eb21f4c38b859d0b362cca38bc0410e2e10c62d284308e2f010425487eb062a1c5c6bc8bd109a62f3a3f5c0410c4a1e844f98b348fa7070431287a109522b2456286e715851d662b980f50c360be455f8b2f1132010438b8bb7126a00dc1198b99043e42d238bc59d106515ce30d82f90bfa06e402080f50bfa1c5c4d187130ae635e42cc8a428e27169c30d82f90e251c5e07a8a390bfb010430d82f90bf91b260898ab086cf4c2495b92ac855b086c6b98395126903d630d82f9055a1c5c364861b037201042ff861f0f561b0c3d086fb0fa61d6402085ff0c3e1e8437d861b03721f4c3d586c301ea186c0dc85a5101e2034389846714520d9c51047d3940a4284504475981ea2572364c61b05f20ab438b80410b4a297c505896300fa1d622a9c1e10aa506e66a781d50d923744163819d03711e761ca8cbc8eb31d647604717855a169430d82f9008210c20dcd2ad0cd606e43ce471389ba222c51b8a2a8bfb374c0f444a9a56a041445f821a8863374c95042ad855a186c17c80410666218487442ad8bfe01042cc82ad0862481c8aa84670b6a12a42ad81c9100912a61568431008217fc2fe91410f3e1bbc3d0920707060c3c25487710f86369452745fd88620ab402085ff0c3e1e843b8914d1446072450544318b4e0ab42ff861b05f2010430f87a10ee245340e292ad058e179c15b87bf00ae222c3ce42ad8b3217fc30d82f9008228c48a0920722aa) (ReplayFast.packedGroup 6 0x10430c8f2f157506761d68f6a821f137c043c087021e137436e410f833a021c1c0810f058a0afc0f68447087e067c39c8cbf0ee603da0cfc087070207b4223810f16362c7493a937d0552169c1d1819f04c107b61c0810f00c2067416280870cc211442f2841f197e0e72087c381033a1dac17b82f1010e13740f6844b0596042c15b895f0466365c03784dd16e6179c58e850709f6489c3da8091102a0c1c3e18007021e1d6424486e483db113c043838110aa11140ce82c1020e13746cd876b05ee0bc458d9227104618b42dc8cbf0f6a01bc41181ed06364ecc0fc85ff00820f4411087ea889f06740438855020e137417883810ed60bdc1db85b911160e8c058842506de0edc65f87b5089e090c9d980411e5e2dc455d857d1725113e1db85bd0f6a15941838242870306743b582f705e2021c1c081c5058a1ff426e871708aa115c474864b0bca107c2408edd197e19041f681b300de0c1c2de850709f61ed444e88e31212113c17a807d08d34e1c726444f8eb215fc2e94381833a1dac17b82f1010e11a41c0848109ba20dc2ef85e50bd2107c320806f090216f48bb8561060e1ffa1c0c087033a1dac23482f705e201bc04386610bae113c1c081531045113e04386610bae113c22086310a0e13ec3da835b096606243c34381810e067417b844f0ed611a433085d7020e02c417892c50c5a19041c085bd22ee141c3da835b097e210c18385f6897f15949d985f700821b4425f857d196227fc5ee8ca30c1632a22fbc007113a28ca1e9c10f0dc90e060ce8661010e0bdc22792c50bae041c058876b08d20bc401b823307020c1c0fc850709f624d41dd87c3000e4ba447143819b36175c316810708820b04178876b08d20bdc3f99373070217dc1d282dd0a0e24d41ad831b062e12fc02083d30c3d113e0ce80870cc20bc43b5846905ee113c20f878e8cc3137404345d396e6043c3728a1b22aa09a225fc5d3160d11a625f84688c5b4c8c1a7803a8bff0e0c3fb85f7119a25d42458a948ba726343968b2a8b73008401b87850bfe113465f44bf8b4a145c29c44698b4a14e42f5851508d1090e7af90dd20ca3bb47f5824310f616e2234c42505950f4e3d3879f0d161bbc3a583d3097e11a41c4898116021eec57f4469962211a44c344bf95920e24561419d8bfa174c9cd82cd010e06ac40882c70c5a0674225866100de179c08382b70ae60dbc2f085ed097e1f5404881ed060e43f2316c0870ba60b1c2f68837113218b404385d3058e17b449a88368c5b174c16385ed0bce17849cd84bfa71212fc1ab45d38356174c40880870c5a018434892748c5b174c36a808709ba25ac41b85df0bca17a420f862d197e1d7403788bf03da1ed43d7496b8ba61b543e945d3810e13740d5939d0202174c93a8739997e0e54144823a8ba7021c15a84dd0ba632fc6cf85db0e720baa2e9c1ab010e25ac41b85df0ba525ae0d593b10fa724d444c473996f634ac1ab46c9a38e4c52348c1d1072a15ca0f6c1ed0fa515ce65e8572835706ac39c4541a11204ac7de45259c56149229dcfaf1f72090478b44ad895a150c2a390f6895b42142a0908e810f023c29d80870d22128c33183b71036021c348939b00de0e6429d8087273619ac348895f095a128c33183b7134e16f48b845b9954e1b244bb44ad8466198c251853f03f207d491d85b901aa01bc0ee85c509fe165c05b83991e5e3b7c1f884ad09120bfc0878abb155e36fc55a42ff85fe15f40208b9292bf21ac893937c82c3208c0b083a28a7714ec1cc80870d22128c331896b273619ac40c87ef0a7626ac1ad806f1dbe269c4ca82c11c5a257a4d5c0870d224e6c4d5453b810e169429d930b0bd614549b082ca93c740d477681271fd526ae33184a300de17041cc89a79dbe0eec4a4899493474cb42be8041184232c45c989ff043e01f4753496b8cd64e6c40c86910faa04f487e80411319206629f8ce106b5186630c8f2d1cfa08148264619a0fa303481e43879c5a0e1a1f5c05f073d021e98480870c3220644578663076e206c0438619103222bc33183b707d625ac15f89951dbe0bc40374995a2ee0eec6cf880692d70184479881b8b4a45c21f5c0870c3220644578663076e0fac2d285bd0b861b4c1cc83570bda178415a84bf00de252445f43eb810e186440c88af07d5206625182f70c56140c2ed85e1197e1b4a30cc0870b4e06ac17b84a307d7198c1db917085870b0c10283ea85873dfc0918fbe810f0b0c04382f70946198c30c835b247238b440c83b7057e4e744af81dd197e206c1cc899492bf0c5c2d589750082199a40dc641197e16f4403922890330d6c0e681d30b4e4c048ee82608c33021c17b866309460b0c9ce8619004601840eb878f80de45dc76f4619810e0aa4161800505ee128c33183b7057e4e743c783bb0c321f7c76f8e2d12fe27744f089af1a7a26923c7c5c10aca25ac3c791770bba3e7c40341bf92e6257c4b0895d12ce358c4b6408785861ce46f88359059206fc2f0862b0946198c4ba897312c22574020808685870b1402e82c327861ce41ac81090da600b401a8819198e24d4317813d0cc646346cf80b31dbe206a40cc81906b1206e4bf89dd13c2206c4d24225a05e40047ad82251db1265645f806e835735d40d5496b8b8224742b249358b861f9431892c51235))))) (q (q (q (ReplayFast.packedGroup 6 0xd3e04682a9010e20445f883590bc217ac47c87d9049e3e7a153c2a9033a4d24043808d10220d1c1ac86d311f213cc1a7419d810e02341ac82a7058e067c2f685e109e606741a7c7d3273d0d1e24d84dd0dc10bfe26e87b485ef179c16381b3064e08ec0628aa5146a087c52e429f80760db414f9349008d0bc615a86d2815702ac40842db856a155c077428b98b64d4431f911883d70a9c62f917903d5093e406843683d71f6455c847e818718c464585db0bca13ec23f408d818602343b580871a0e18c4962803b069e0cfc1a881c107320d041d681eb0bb6179427d92f90dee08ec23f82070aba0c820f5c63d0a121e9497c40c3818602340e5c4df0f69043e7cb88c31dd9030e04681c1011a030c1cc80870936043a061c2f7011a030c04382db0fca4cac0d2876b05e20cf40f485bd049e210c0c4833b05160bfc0e5830703d64c6c4a480ff05950bfe16282ed2675072e18d83ad03950b6e20d90088187021c04681a509be4cac28484ef254206940f4824f1f1e007c05a88ac811b02341a788f501850b5e1a083c1047509fe67281d50bd64d620fdc44b2319067613f8cfa8187023406185010f69030e0ce80c3011a1dac04387b50c7e0b5c15f81d703a207ec8b384f708f90b5e29a91450e210676043876b0186067415f81d103ae07ec65f8f9f09ee14548bc8474833b14dc920871081870234061819d055249d20cec2f105ee01bc061808d010e0bc49a4876b02b6317c15485c109e6136455e9178818702341a783550ed60bdc178808701860b2c15b8819033a35c41cc419d80de114c62f82a90b8213cc686844f0339030e04680c3073211343da413f83922dc2061c2c1011a0d3c1aa82f705e2021c0a9830f0552170c32085c10cd6201c8b784d710320fb46868b7300de067406183b5027e0f441e588331c2d06764d1819c840338141008e02823f018447940b1916204b40938f6c811b047c16280871ae202341a880b105ae18ec2f18ceb00750b5e058881b0119056e76f82d722261ffa058c08d06a223d404681a322e2165c2828507023e0b140438d71073247bc1a881c505ee0bc41d185bd05b64b1411c814d00de06cc05880c3027e0f2c02083d10afa20a4658413f873204fc4a7838113fe280c4f8927f149504fe03e8491092a201464f40c38ab60bfc02083808163030c05880410afa2a7a058d0dd2006431c886813f1ebd02361ad811f011a075404382bf03ae02c423d876b03a207ec2d29306811b047c1ad808d039a0d1a046c11f058a021c178835b198e071417b84d90d3a462c1c3847b0fca12046b884fb07de16f449b806f074e01040ad8307011a142c64c415b818615f40ad896e874f0e641d388fb0e26292c52283ad05ea1f4437a896f0f2a25a43cc896c874f0e641d383ad05ea056c234438786b6047c11c82f1198e0b140438d7105ee0cf416d839900de3e3c1c3844f99d2125419640c3875a285c5088a1b018628521a3d3010bf50cb62488a9285ff2c3c248898c844b07440fdc51302c1023654f8a7d23f62a7c0468a8a82c340c41a3803882b7056c091812d1f4208147d1415b82b63dc41028f6e82b7389409382051ec5047e08f815b059617ac985415b823e021c0ad849b231a48da0adc08703f6047e08f866b05ee0bc40ad850712be08cc1cc833d10320c6c1d681cb008228720adc11f0cd60bdc178808702b60b2c0b084ff273d0586037833d06b6206418d939f09e60cec143895f016e0cb20adc11f07320bdc178815b06820edc11d83cb00dd056e08f866b05ee0bc419e8161044a0d6c0ad806f04660cb417f83d3876a001c1e88220876b4a7c1da42ff9e5e0bfa196c399075a0cb41e981cb9db2417486b81cb217d0cb676a90d520b6072c85e422582c2047c1cc866b05ee0bc419e835119c20c6c1d6832d089e18fc28481530ff601bc1198224889f0cf408f839905e219ac670835106360eb4196816105ee19042e284d702a60a3c117806f095e089611283d387a201041108aba844b40bc76c813304490ed65c08491133d0e0694f848f092a1b9418989b2865b0e041968057046e02c208fc4dd010e0c3c6b8849b05e2193417b83b50b6e1e1418381f90bb6058418d8d9716e608cc1e9410b823e042a1e9c007157612241e943a7a05e461476c432d9fbe3b5484c90d5065a40aa1c0cfdf1daa426486a902b1eb20cb682d826b024e0e9a121c5a50a7107ee2bb930a833f4e6c19d4087811e021a087c24303f60e62043c087021e067c19682f70702169431585db25410e060878087033e0cb41cc824305ee041495a82c924ea179c1d1432d810e128c08284e1034a05940e08f65065a49d40f491f326f50cb60e081052676016c0d287850fde02d2121c4e1073107b60828398833f043c043819f038207b40fdc10504ae33fc22841ed810e07041cc810e833f043c04384e103820e62087c19f021e021c0f682f71b124a6c66282a7065a07ec49a41ed810e128c6b9810511ca069499d88e902d602d20cfc0870dd2021c08788af03820bc40cf82c5174e198c1db83a309b21e3a0cfc2f1010e043c45781c111ca198c1db864100de3b7c0cf82cb0bda17842f587b5077616f444b932a833f021c45788e50cc6043c0e082f1076e0e8c320806f1dbe040c16081a507761ed405a891d049e4cac121855f16b2) (q (ReplayFast.packedGroup 6 0x1de49b187a10ee2369448241c780f608b40628087038e0c4448285f90832342a121c1530549071e1168617023a071c24d8714838f08b403d86370c6a03140438065121e4594714410d89ca0cc203dc1c7021a08b403d80c5010e1b9445287ab0d861e7c8a385f9085a29844138a89104a293c4b38d0b063e24ec98683830cce064c0ca826f061e16c434c8a81087a13520e3c59900f62a22086c07b045a2a2450785f9239e0ad453f8a27068a0b2c541856912cd01ee1168297010e107415a80c5114a1e843b8807b0e1236940cb407b818a22943d586c30f521aa43d091e10ee2167c121807b078a120420c8383071e0e241c283f714f6297c5398a0d1042259498687fd0b1e45340e3826f0532082c07c85b102190a5e11680870b3e03141eb85f9052d0f5e062841d09a61d0c2ad8a51114a1eac3618413068a0f5a20ec59f018a1b9203dc07b018a27dc0628aa1114a18543d086ff0b2510661c48a4c87b30e2463442db91a20b6a1ebca2909a6289a1e2c49b086503d601080f48387146c0e1413583aa04d20b6c16d1a050e5e00e84ee8663106419843578b4e171214bc5f10c420a5c56742bb83e20bba121c57912963e441b8841c83870aec0e141e58a0e408a0dcc24f1a5a0ea4124411d8372353c115861b04860ad40dc8d4f0bd604740f2808708e9090e0dc82cb039e054c3df422ba61617ac28a85170f2d06e60e081b8842b32dc98541b9a46e08b49cd81b90c36463495641b9a47608b415a81b90596041c080939b0a76090a0dcc22d11124e6c15a861b03721854289847b22d2150c2a641b9845a4e6c2338395008222943d586c306ae085424081b90dca08ac20e894a83730f140dc8495091a273c209899c842b0d5c02088a50f561b0c116939b08ce0e5430d82150dca08ac20e92ac842b0d5c020822d273622241cb8383056a08540dc83d707b2366c65b43d98f1236bc8b4854287af0f1445287ab0d861e9c34583d708260f6403e848d13390d5e02088a50f3e451c116939b08ce0e541ab88350dc90d5e50c8a1b0c9216b468983ef09c620541ab422b84560d5c916848887af10c42d18b5716ba26441eb8b50886330ec61c8c2907ae270a1abc357086114ee15a85dd196e14ec21d82ee8a9b1cdc9564543807633d499143d787520f5a0dcc7f9215e06e2116c08700ed080e116820f04063a52151c295215100ae0158059054513be066809f019e36cc8b184ee836b1cec0da43d5852a0f5229dc1bd196e033c0fb4539813e13be005809b09dd14766bc89730b3a2572277c00706362122265cc9319520f846584247862a091c8b9922c836b06d443e44bf8c8a1bc48c844b3a3364e4a0ffc1ff05b112be54d84d1151512a62f588b8845f08bc5ef866a834b07240d2447b9aaa144c0f2859288eb0be42544339871a0ce2234c017058e07342b94465a56e4cb2093d00b1f6e049c74044518226078429d444f820e343a1c0c38114d910de3f99372880717cc3a742a7854e32c21f5c3a90dcd0e9e1dd815a870f1374283845687030c4452e435d9c4a3dc473081231f450a5e4388db126860a5a1adc39508490d663c4851d126d0d5e18f822a86ab03146bc43539936133c2698c8c86a3167c31c434f8a1a17cc30286450c72351c378870f0d824dfc232854303490d1e9028578867715348fa41cb839628d2197c32f026604a4720432f9cca04ac7d342ff88960b3214fcf8b1d8604b481240b1816211a47184255853e0952178c2f111bd0bde53888ed14ed0bc61788ec30792440a178c3cf07823b1216dc9d511fa276a169cd3b21750b362a783ea833f0b4c166819e85a7440c76183c7220907961cb879c81170794283808a859b0f341df8ec4854f308410f8b92854702d40154241a16e41541208f54853f0c4c18a8bf284f3274418889be84ab2d3c1888b60849f09e419486eb17d10896955831f06462e7a10ac911111a22120f5c2d31121079643290e483970c5453641b1a20a3b241e7910c83570f8420141a58be643e20d1c4cb12c5067e76483c3221106760999022829f002c89a40ef869a0582061cec12046049c7e940ab8bce023698492b70595021e047808d0156021c9cd8215034a137c94d8cc5065e03bc31d8255029d021e055808d010e1ba494d819d0bce0b1c9a480c312350676055808d01df072c94d40ab811a06ac077808d0156021c69b82f681df02340d5808d0156179c16382c90c62176c2f280870d920a7c6458bd506b21f6490040ab811a021c055939b273a08540ce835d01de185c15a81d5033e227c2138bd505b605120cfc8c9061d03be046819d06ae021c0558617056a08549ce939b05d606c40cf92f50a2604dc077419f81564e6c0438617011a16d20cec0870156185c15a939b011a067c1a981a3033a079418781d51191067e055808d010e0d6419782ff033b185c15a8215273a4e6c44f80ef005a0bac695851305460bc2055c08d033a0d7440d81ab011a06741ae80ab06ae068c9ec808709b249d418786d30bda17842f58bd5067645e4147931a815702340ce835706ba068c9ec80ab010e0b34163819f0bda17842f582b9051e2f54127830f0212008c98d9178833b0aa4408819d0346317a0cec2a7033a075c04382a910220d3c112808d0592075c04382a910220d1c0848035231a2fc40f585dd1f3d) (ReplayFast.packedGroup 6 0xfc41d982b70bd64cd411083f1010e0ccc28086410f6a16f40d58241075a0ee414f41ab92ce25b44b7896312d225cc0d5895c848302c41ae807d0afa08344438a9c844f1834113871b246607d41468b1d20b1080e088808d02860e6410142338322140c60b87408407021c69682b90bda02441f883b314be1a3c19986cd0e6616cc494823083730a5412341438596044604382f9011a0b0416281430c1a4adc08881b9254224742de9048837f08341088e76837317a407f80cf19f5044604381b901fe044429c41b98bde226c3ae4143a56e0b14046808705f206e4017801d005a033c08481f507e611240a1853883730b14160808705f2023430680b3037e06e46cd8107086d06e610181b8844b40a41e48e668407153c33582ff09024adc04387e50b4e45dc2de856519c20bc40078861044a21741c59269047d06fe16281fb248106e617f866b256e021c1998d2d0a021f943da81530b4e0acc1198007105a13520cfc3f305f102ce04382f907e6023604380b30bce0234199803b07b6094c0dc83fa82bb0e5c088c15d223902ce0df80b3058a04440cf871909c249d411c87fd0055067e0598111058a067c098c1e90261067e05981bf07324c241d3811101660b140df839926123b7404392a103d2034410184870b860492088c0b3058a0afc0df808705f2067c313811103db0184648411189424954984808703da0442101c20312fd08c611889648223021c283833302221ccc696930904420b9c176823185ee0a7a110c5010745067e05981bf033e0e64100c8f124e9067e05982c5162a02cc9848087037e067c696833304021da44b2420393b627742b8823084030bdc88240b3810e0be410080b303f3128412b40b3811e080404382f9094221540df80b30402021c17c84a10776056c3c28f6509ba0e8c08387b519b207e418d834704660ccc2414201837e023c05983bb0732021c0f6c33305e20924112824f10c20ea41c5856f2229067e1dd819e816707b405982cb010e178417c83a30a0218a2059c1ed03d228340f680870746140469681ed0b4e088433581f902a6098c10b81bf07464adc18d82910a9e02cc166808706661ccc1988201138e2534101423193b627544ee833913a5080e5e1846317f1080610184f90ca20cbc1008ec8844323c40f6c221037e0e6404381ed10fe0be20f6c221037e07b411081bf059a11343c281f9141a222417a4221837e021c1108d2d066608c447282cb1a960d3c4bf8ac115e20eb40898fd48463283404382f9044221fc04782cb0cd6352c05b831b1a1a1142110c08705f20a8c3138481037e03e495b82b30586239408182e7254208845778adf15e22bb418a84d30cdd0886043823127663ca439180b51a5a001c110882d042242a2118c087063609646968333046209041698895041234cc81d42c38566464c05b8a0d07c607e404392b7063634b41998d0d05ee0902151c08705f214ec16188e5037e0a8c243caef12fe2b0457883ad0226121c7ef42a3837e0b0c472808705f20acc081808f0a864ecc79487231a5a0cc405a882d0546271a2a1c2c3069f137c04782f58f6a0c6a161c2c3010e14ec17c42ed9a5a276c4d289dd1382264c1a789ae858728340df82e7010e0be495b82b305da04442a780b30cd607e4366866506360b0c98987b509ae13d467a8d2d0662080c4a6832f13ad0bb631485df106d0b0e0c887b9055618648d989c68263141c17689b6824b0bd427782c3024a04c471e82071c710b0e1618e93040e3aca277c10f024a04c472644d58442090469990428407080c8874331810e0e9c1998d2d221a441482b8d331d9106fe2d292a1010e0be427784d50c4e07ec25081bf03ae0afc3ef41bf84fe16949f188890706021c91985350bd2142c1198b1b244e13ec2838501094e150c0df855b066106fe19983b9037e01f444a80b08a87114450644d5810e0be42d284ef18360b142d28c1b03aa4f8c4448087244e14840d98333199645c426a81be8a770b2c2f0862889df13bc28bc5a50fc914561dc82f089df021c45082f8833f0ccc1dc819e89ab1da47164331942228245098a19140e0abc198448986ba02c417a86f50422081c0908e3888a328ec4b28a7914e6114451244839436282450a8a05141e358c503447ba10a10348454477818a199a0f5d11d013e21e446e88c7112207ac18f82a287d700c4059800b0142027c4ac8953125e0fac48141eb83d625620a2d1bf00ba05142c0447599722804130444f8c2a18aa1ebc611056a0f5c0e887dc887b0ad43088415882a1f72138c1af04e211da0a2c5e90bc6145430b8cab02890e3e30b838e88674c4c27a4431857a4b9a180c8ff0b2109a61348300883b2bac5958b0f160e0c543bb44198202113a20ac2eb16f60ba21fbc22305d50f6618f8ad087af0ba497a82ea878b26041c68982871f0af417543398be6134c19c433189060cc21c2c4150906355a198c4150c0e1f6a152c51f15560e341ec429992fa3dd44e64297813e026c13040d581aa16ea134cd83067d06962d081a4838f22ec459876e80f7047403d8a85038e021c08e807b1145071e08e807b038e010414b8269114a1eac3618345142e28bc2098a56852f08b406286e500f604742cd8a9c838f021c08e8a6900f7021c03d88f700f6021c399807b010e071c495822d018a))) (q (ReplayFast.packedGroup 6 0x14ac1dc86ba80933ef402482ff06c2116422f845d210a422c0578155201e14ac35c92af014e0fe46dc9086815f3fc4075817700920bfc1d580a70cfa1a0c0608659028214ac25280af201d0eae1fc83f1210d0d8602483ab0e421a0c1b080a7210a0fe4894908687570bfc8bf86590ea214ac7f88155201d0d861b083bf00920bfc42983af0756422c29e80c7081e13fc847900f0f6e170483c823d120e41b2042ce8905fe021443a87af0faa471c79a43c9a41e48bc1d5801502310ee697083b3a74e42321d3c49900fd0d7622f8fbc869f4adc7444347878e091219cc3c708be0916122887485ff023c744854105fe0cc6283900e865f170483c42f785ee423a17fc2ff060b023c74442ff832201d435a42f78c8e420217ac88921050b4e1698e8885db0f3c84642d787a24232169d08505870f2484642c182ea0afe27d908a85771b5c7ba42b7a2c604ea154c60d0c26128a152c5e305490a6e01d856d247204ea115c4e1020a23a20c2cc2512a62ca414d81c5154606145ca81c9045632ba14dc1851652021c6298b9508260a5438786cf053632ca152c1d5261506160c28087259506162d381850dee0a9455142a183aa0a82152c1c103d20c1c6f041858b8a0d142d38aa309be09444a98c65031a0612128d32f0c8106164a98c65010e314c612831f0b4e2d7c0c28ccb195a2a8c26f92a102ce2134128927d24421bb437941b9863e06e2146c323158109b63d682c5091107d604b87b280a74d7c02941db8046458c0ed81f5004600d401b83db19b20b5c1fd41f5851a00ea0edc02322c604ec152802322c600dc0fa832105522b440ed826c8553008c8b18037054a07d419086310bc6176c15b870d07fa246c0238253064e322c1fd8d2d060a159c2a382a90df2087c5b642b7854a008c8b186310c7600d401880370b8a0cfc8938207064e2b0457c8af3043e0ca4556825304c23e3c3d2927d0e0507d631d853f26f207d20edc5e30bb6076c103885f0ace24c419f42a58046458c11d428d810e0cca136cb9b15a207845ff424f810e2eb2119c4a102d9071e0ea811c82f305e42d581c719060a9423b41c7810e05e42d58233038e2b7c57d83d908ed08ce0438c3118fe11dc18f8bfc838f05e42d582130c060c1c2868233038e3ff48ab84e50d42166413641c7810e30dc642824f038d08ce0bc80d5038a023c119828d1b6508ce2e0831a82f3084c301823302f20c1c11980870426180c31084771ffa0aec3d3868d054a0adc18f8c3115be30d48e78b5082f30c1c6418c7f190a300c8808afb010e30dc18f83112222071c6f582df011e05e215dc3070466021c10986030c4211dc7fe87a709ca1a3415282b7063e0d1461742b79802084c288855108c23fb2152c08718660c7c5ff42338426180c18382b5046618843d08771056e31ec57b8c81239e45346d38b6d038a169c16592b70476222c15242b78426180c0438307046618843d08771269616b457c8c7d1eea2dbc15b831f18010ade8b684e504db0d1463b4213842631c415b8af1042631c404382bf062e0ccc15d8c6f0ae209b4333843d18e9071e2d68599038d0afe5fc8af1042631c415d8c6f0ae209b40438c2d063e43a215dc1c114e509b610986ab010e30b404682f318ea0314310879f228e31c415d826d1a250aee1098c71056f16b463942b385e60232158c3290c110a1619482b084270adc1098c6f050a16ac63982b918ea17e402082b30cce18840e287a123c2497410b886b04da30b215bcb67042631bc57881c9056e31d415cc60d0547498415142b784260acc6374213856e18540438af1185a4a945b3829524c231d4062811d038a084c0ed871b1b3d0ade9528bc3050a181463985ab16ce2fe408b832910050ace639850f0b320a7e0208f98850b0a14159808700ee31d2142cc73056a18540438c2d15e2498463a8041114a17e43d087ab0ee21b0c15b8c6f239e45345b381c50b4e0b2c14f8284856f18540438c2d15e2144c952811d0ac62d9c0e281db243d0ace30682a3811a18aa14fcbf926ea468c986428591d6158c07f8a7284db0c7c5fc42638bda177c15d4257986e093e18f8c0284931f1437242478b4a417a104c209048e3b8c1038e8e848f084410290a28413436c758820920f50906575831f15b908ce64185ad190908c60368099080e4a2a113c6170ec1089604382f884070c548f14129825204ac73641bf844a0f041e78e688357087c14d8ccd24b9067e322820d0f1504c62fa91c4825f0ccc01d4111a45e483c230840d0fce1c9a059ce2d109e02cc3c9812f1c6902ce42789151c4102461368618811b021c17c808d0c1a02442f1833300760fc48248567051a4eec9824091810e0be40468091022202cc30681310c5102460598087011a04440cf82cb012207a48bb8507004602d44db4143837e3abc107904a8167044404382f9011a050c0d5851310fe02ca0d5c2bf0c1a0a1448e864a8167050c15f808705f202343068d0502860afc04382f9011a183448e808d010e0be430681110166050c15f864b0bde146498480870356080c1a2823907de0eca0d5d309010e06aa101c3330e661b343478d2d14be08cc11841438286021c17c811110fd06ae19985148287023c04382f9011a044411383990222050c059808d010e0be411382030c1a141c15c85ed0122) (q (ReplayFast.packedGroup 6 0x1ac0048089811202969108f3481130fe434b406b809e421c04c82bf2112004c840817304f6005474480431efa488479a80db07f21d9434c401580ce0f3406f91d302a5004e15f90892116013c84380431efa0634691906d0026420c026843506c600547448067079a037c0a9867325c219541c883f91e6a026c3d2908f03ea05c47de401580863df415f90890026420c21a908b009e421c17f8015211e245c3d28f35013a0fe434b80e91fe100560218f7d0026420c026908b031a348c83682bf0322013c8438275002a196c04e809b1fe2058c79a87cf07f21ca200ad06d009e421c2c585ab00863df48449083086a42341e581dd08ae31aa009c155057e422416b80df00863df401f908b031a348c15f908900fe19cc95780131e6a029448580152119004e33983350ce24bac0218f7d007e0634691906d009e421c17f809b1a521e9411b908f00d6004c07d405581b6037c1bf8f34809f022480780552252013a044c50700a901ce39384610d4e1c943cd4055a44e420c0218f7d00aa3fc4074908905fe1dd434980c1258a12940a081771f79015604484bd1b2a015479a8073074602da039c0551e6a01cc845908902ae403c1f780431efa0bfc1af837106ee420c8428435077e116c05f408980e6422c84480431efa0bfc8b48c8b07da420c842835f086a0efc1be40738986062c04480350cd1015684480431efa011406c900f01b6015484581091fe2130c8b49083086a01cc7de410981b2403c0bd908881b30f6c04780d9051101561ed80d90086422417f80db02ea066402a86bb21064a1442991292109036674480d90212421a0b7c43513a9042674492272112010c7be803f05fe420c1e68435010219c433b920f0cba214c0848496802b00540aa40f389ba0e6200ac0431efa011417f88750e1619c4339920f066a05bc83c806100863df417f85c1211e06043a6908501e60d7c00a87d723ad0606847852f244e421c0c0908506de4c6c8b3418186ca03ca0b7c237047a06cc83640bb80863df417f845927ee3ef2057c0431efa039c02282ff0e7e4daa027d0851b2a02bc0b78e8909f6422c05d8f35009e02d40f4893882df02bc84280df02de19c433b920f0cb20bfc0c09083211a1cbc84785c10582061c83c8cef01ca0eaa0c0c2ff06e2022416a908a82df037c0218f7d007e421417f82c3010102be842819100863df417f8ff101d205bc0578e89007e037c0ef86bb0d724b8490d8081028206046c941df832242140578e8901be3fc40b782ff033102be7f8804309f6422c28080af1e6a013c0b291dc830f0bfc141828f20f20394840405586e20154492417b82de010c7be80e91f7a05ec74480df0e8e0d0c358908302820606252916882f7010c7de8f7d01d20bfc44490830eea1a4c91791b70ea20426842845907e1039607186a2817702840218f7d008a039480785070306006c1338109017606048408287191241b483c823d014a4224340928510a6489c8414109a112024c050810901ba41e46038c8905ed042622d840d00da4a2c9369285094a214c8b4908281cb010c7be82ff02ea036c0cc86bb24ca3ef42308ffe815f010c7be80450126103403682ff01d205ec05790890a0e403c06d87530f6e47e435c823704ce486c0a081df094a08641f684ab20d902be0218f7d01d2103417f845b0ece12948b4908310a649243ba404985fe061c7de852b201d010e7de80e5210a02bc841804905fe042401a80ed1fe207ec95b8e8900860214338922f0a8a1d420fdc0af210607ec844824587964232084c0af210607ec8448109079a0d3a084c1091fe209141a7900f015e420c0fd908900920bfc0a986770cb21d4c1b04245848a0a2627f908a848b04247f881fb21120bfc55b917f0cee0d3c02482ff10ea0d82084c933048a422c0fd908908ba02bc841804905fe403c95b8e890086054c1d386770cba125c216810900ba01ea122c0490ff5054e021807e81cb3ef407290870092054c79a80af210607ec84483bf05fe117c122834e81cb01240a98f35074a07ec84482ff1f7a117c072847b09fe403c14493df1fe10a26469875281cb01240fd9089015e420c1df82ff08be1e6c390917f0cbe1d447f880ed06d2422c0bf84ed094a0542057c35d09ae03948428347015d03961ae844d0c7e017c1b780e50742363c144908c868f0d1c1a743ab831242021a3c04906ba2c6c79a81fb21120bfc1a3845b09ee422a1aec1fb2112012417f83ab210a2c6c79a9227210e2224744835d068d0eae02f8d95197e1d32072c04901ca0d860a98f3481cb0dbc7de80ed1fe205dc07281fb21120bfc2a2811922fe19dc95b8e8905ae21d20fdc1fb06c2420c225836f26c10d8695b8e8905da012417f896483f70d84841804903f50d86283900f09f6422c95b8e8901be421417f83c300860446040867102223ef2024c0491e6a015c6ca88b482ab2224744404986c23fc40aa900f256e3a24024908300be137c6ca83ab2112112c1d7ccbf07310eae04e80d905fe0eac84283c710ea19cc33b92af0cb206646d481732116420439a865b20da10ac83c43ab83821d321b0c1550146137c66b41558092420c0aa8ff11f7a0bfc0bb84ff0a0e422c8448ab70d3e486c9de84a5096202be8b490868093012406c834e809301248448fbd256e0bfc7448507201e) (ReplayFast.packedGroup 6 0x190428b8001099a3d7c096929903461234372403d809204742d28085008208ec04381c1038e02b402a806d007a0b1432084cd014a145c233807f13d5029602081a319d2147201ec08700823b0481190ff02ea119c01e8041014a02dc24a807d0ab620d46b640b78082253c67487b7063225ca056c23b0a4101260e0808700aa01b42d280ad09ba142424d804905f20ccc5de8b6921cd02b604382a1015a02be4ba832d14f902b691281cb095e29f454d8a8b246a2a4a053d3110a6902169848889246d015604284f5015a4b140c6803b00da01549bd80a6815b01542d285c5254a035202ac085010e10cc02a85a50b8a1e9427b8250810b169404285e322dd021602a8085038202dc96285a50a6a4c2414d916e810b13cc63281c10b4a13dc04240559a9e4b14056867f010e07042d2911d00aa21bc2e24055813600c400e8d9f00aa21041cd86e300ed02b606684f4814f13dc7b99312814b065c124408584a2348c2424081843e06e203fc4dd099a4bb494f406d8b4a417c2d2917100da051c9a285c480eb177415140738a22166c180855080db1694665861c80d712b44d44069830a2c5c1d48afa80b7059c1958cce80ab367c91d888905350126024939b0d6601546a7804a80ab01240858d9b020e0852027d31307e9012602482f3089e0f5a024c1d5010e012c0e081d50d3a012416281d103ae2e7423981d103ae2e7402482c5072a222466f8447197e0fbc14d40498b4a4c24024404b887607aa024c13b1115010e18f8476807f14442d6859d043e0abc1424015802a00fc779820b20d100fe108820d1d05005686f8eb7041e4142009c28327e900260478e89002a420c1768009201e141c00980152106010c7be82ff2112114c0b740138012403c01f8013051100fe00a9083011e0bb47444013802645dc01180431efa023c744803f0012403c17f8d95009221d479a8ccf02be0212024c213009e421c2048049002a420c1b186710d8e01d2024c01322ee008c00a9083009e421c6ca83f901123cd200ac01306de15140478e890012403c6ca908d1f7a005479a804b07a20122025c0431efa039c0478e890012403c17f88750ce248bc08c817f0511005602d808880274214004900f1f7a015400a801300863df47de80e7009e421c8428365080e01b4004900f0132012c34f8b27255e220c1f484a500d2422c2588ff100d6055c79a8045014e0374056858720f208dc0d4821d1a1a41b2035c009201e060c3c6814c80d3002427f900e8097013c84390851f7a004c1b28407002a010c7be80e700da026417f93f30e4e1d449f582cf21163fc484093092072012c03483e90e6216240d68b5920d901a604e87a5009e2d6441d40159f7a4214027908700863df417f8e89007e01a41698015271d01a67de90850012403c02ac46108be422c27e90888027010c7be8fbd01ce013c8439085080e002480782ff0026420c1fc8f352442364c0398288802b1c84392917f0cf60d2c7ff40139f7a42140098f3502aa013c84382ff002a0ce4844401580120cc2009cfbd009e421c84284070012403c0218f7d05fe365458d81571fe205dc009907911123a2401f80e1002a01262839088802b0f1c22f8081079219c2009cb1b00b609640af40098026420c0048175009e421c0218f7d05fe005403f8f34802b004c00a908500aa48846c94015802a01ac0279087001210240ba80991b2a029405d8fbd22fe01a4024830280ab01ac0218f7d0026420c026800902ea013c84382ff00aa08c49708081060902968bb8023199e1f92044cccf2542477203fc3f90f2901d627283e68093037c1bf4015a112013c84380090026420c04c840902ea01ac00a80491d1101ae182801321060bb4009807500fe01ac22c804321060024044908522ee0eec1bc8473055211cc31584a281130bfc0218f7d009a02f4088406b80d63ef203fce892106010c7be82ff211210d41e68b1513a901ae0218f7d26d601ac74480af014901ae8bf8677017a004c84182ff0765004e00480431efa0bfc7de801326d6499435d806b017a14aa035c0091f7a004c0218f7d01ce013c843840902ea026417f8cc901be0552009c45908c22c748424009809e421c0218f7d057e42240048407210a004c0358e89007e01fc338922f0112420c1b78fbd0a8a4daa044d08b057e013c84380090816423c009908900863df40358e89007e01fc33b86590ce61954063843506c60e441fc83dd1e6a13c404d8ff10316061c06b406b857e2224841804980863df48448435009e421c17f8fbd01ce0222009d08905ae3a2444482452105002615f908900120b5c74482f5057e422412280098012423c009908102e60afc844908b009e421c04c80431efa02fc744803f01be01fc0358677114e19640248ada817f0024847801321020afc844908b009e421c0218f7d0182036405f88a715b64c240c590391fe203a4444908d2106148c1b18527072619d434d40d980d23ef2060c0e3065d02fe004908f002642040b9804f210e026436586b705fe0394197406b80ce02fa004c0431efa01ac79a80db0026420413d8173057e4224027908701320024744806725161d1c7de400980120bd205fd1d300fd01ae00490832116365469485a722dd0026009908104f605cc15f9089009e421c04c80431efa0bfc21a80151d12)))) (q (q (ReplayFast.packedGroup 6 0x255a006c001001a223c04388db012600f44a3824d10ed003600088c51226021c00088db001a4b3c1888025125a04ac49085f509a6190c2cf8152804b000400686fd0e8a0094490918f12010096000800d0e021abc012829d127900960008087012a02645ad8921025612e4496400d810e236c04a80970619000626f800107460f7c97f86311a224c0499740018132024c04b800107be4c744554001810e03e4000849f056619e41644001a542165c0b68025017200049e983f302b602d4011917880034a8407c859702da009401e80b90126025c000808f001a013c0af83f302b6021412583a510b2219c439856f00d902e60ab8398801b02e40068093012e38447a189851e7d03e607c810509be0eba0abc5310cfe0acc34240f9820a03e4950859709be023c0ab8159004a05bc04287b502bd05be01f884710b2216c428831509a61244214408582de021403e87e9052a1f82042c093010a38720b7c0990126025c8948f411c36131c1028f3682bf02640498f491e9a384c1e191291e95009604980971196220405f88e711c20c5414a80250261055e04780950126025c0ab8f1f132e3c8c70584c72252013c78e8f251e420f0c10280be82af040c05a41558ee60f7a0a9c03d128d05360a685db0bbe49840c280c52742222c47884dd24ea01c42cb885721de3d4c37283ff150d053615a8414828300b401a8469047104be95992fc825700f46b8830f23fe005c09788f082533dcc307412389de04ac7b640178246005c0a08129056a185c20d8145036a0c3a0a2c307261208ea091c4dd056a051400b841b010e053422a8419058a355421d8122829b051400b841b028247ac15a89510739051600b930902760b146b84017856a0b2c15a8017028a0c3a0a3c91b067d05160a086170836112c2c24141856a339415a82a51b5e16a40ea84230a9504a624e86170c51042e4f18129021504ce21382bd071e04ec16e41238016028404f809d03ce12d487d41198a1a15c40d24111a7663ca412f410b9c9a04cc7d64051864201448b141098bca4f4441b4107863600fa07dc1d5058d032618888bc808b11647f5809b1ebe027c863809d200643f41678dbd0d3e4a740228f9701920b7c88692cd04e62ea41629064819302748018dbd0d4a193c04f90c7214e15241628464808b0b3c04e90031b7a1a94327869f01d60284898809b1ebe027c86390fd008a22a496682df214e1dfc6a4836506c614f489591672235029606480a5010e26b401f89bd020e46f44d0807301f5041e04389ad020e02943bc891f137a18dc06484a1093e26cc009808f136a0acc1c2813b087226e2083c0130192029401e89b913620e244de893f09a626cc119896081f70fcc4dd40c9819200fc2be8012814b0294064c03d137102964b089bf014a26c44df88a50f421dc42fc89bd229a4fe468581c5019226ca07ac311097d039e15d922c8027004c4ef40a58af600fa009c0e7014a004c2d385ad13ba0fcc07a85e30fc903d605285ab0026169c07385ad13ba4df41f98d890c1a41242b187e501d318c48ec936c802702942d580e70fda03a402185a5002503a60438993007e07244e089af0103167404040138b8a16b404389dd05564c4c3068513002502964b280a5011e021c4e089af063e169c6ef89d903d20f94129828f20ce3f749628702814b021c01f803d014a264c02189c1052a06ac4d740e792ca278402087ed007e22943d081c10ee2010c6d393d70706264c11582da81cb128401f91bd017e05b44498a0708f2284c159848b251900fe01f803d130e26042cf898d0bf2256c4c580410a1e0a7c68581c5070623941e2403f92b6137c072860d0eb6262401f897a81cb0354315403f8b4e25dc4c5853d01c200fc4bc40e185e610f203fc1bf00fd037e0a285130b01037628d8400818300bc07a403f862600fa05fc087141a02fc56880c124ce036c19980d88183021c56f8311007a010c57680c1038a2bbc3bb8af881b7132438c808d0375036631881db266d030601e8a0d017e1acc560808715be010c0608aed0b3e036457c80db1bbe169c55683150c721b048508ad081b700f40218aed0b3e2be405f808715be1acc14688d9235602ec57b40d9941a02fc26981f915dd030650680bf0be617d40218aef01820ab206ac2f30cfe0232063c65701830bcc065808c817f283457c8afb0082021c03b80bf038a02dc3d08771229a070402140bf95f22bec020811d008617e4685838311ca0eb205ec03d008502de06288a480872ff40438af518620c7c05b8c7f00de17e4062862100861eac2d586c3261a48b4148835716d502de05b80bb8cfe0ae205bc08718620c7c05b9261178e169c1888af518f646443e0866d05221f2c9118d12816f021c6188af516d6104c38786fb016e49845e340b7a14231f2057c59b1ab502b67e58eb502463e12053d22d062a3e3438740a593b607244c940859c2e0f0470c407fa06640bc1e18e6c80eb143c201403d8b4a332c01e40738b5a154c3e385ca80db18042d6807280ab02bc4918ce88093021c956403d80aa01b401e804909ba12842844049807a49842d280750092029c1cd81db007a19fc15985170c5d01d601e867f00e9012601e867f0b4a01d4299403d810a01b42d280870382012408e8041038e1a7411d80ad007a3d4c7958e1d058a) (q (ReplayFast.packedGroup 6 0x7c422c82eb05de011c4b88033005e00841b78941056a45e48bb81f11a1e0bac1cf82f3004a1cf408e400d801a00dc01a82b500620de40118377003200ec217837b15fa0eea00cc00d06f60de40118035006200dc15a916300320adc57e842f07750066000837706be00d40188037056a0b8416f884501520d0417d832123e6246c9808293067e0c9c74b80eb035e0b1497c82d10022013417e92c3003204842e8401d807a0c1a006c095056a021c8bb9179011e116402380270036025c006401b856a018c237400d803645dc187809522f2021c0478459008e009c02a808905e6250415a863f003a035c279892727ca05248ba850904c615740778c23045e322c00680c5004a011404885810a6d01161e883cb092220a464f400d810e44d41da800d255a015c1e9400d838a0b14006802509de048c718400d810e12544879299001a00fa00ec30f005e027c00e809b001601141e9803d03b1006e04a917722f2021c0478459008e009c02a808905e6006c06b800b008a07ac2478495061e1fd200dc09522ee45e4043808f08b2011c01382b5019a4f940f8855905ba4ac43c4816108e202741628059003645c40c7401b856a1e2400d89b702a1027615a81fd22e2212a044c2f3056a021c2d3829727ca07c42ac816103a6046c02b92ac80ab021c04a9179011e45dc22c804705e6170c044809d0136028406680cf0016447421187f1002e0b140b187e500aa0112044c087004e45e415a80890556025e0f993e4812306c404b91348113021c013809522f2023c8bb8459008e0ad404492f125621e24238826300724f9446a87b503a607f40a88505031d02268bc82b500c715649f24027810e02548bc808f22ee1164023843b05be009c2e185c10cb632643f29174804f021c21d809522f2023c8bb8459008e0ad401380630112062404880b9016e00cc28d87891f1d02e604385a708e902460448735010e10ec031809522f20bcc0e1803901da4ab2044c095004e021c21d917922ee022404882c50052070c26f9338812310c4260850502d102260318095010e10ec8bc808f22ee116402382b50eae02241628431095200e423780c108ce0442044c063012a009c043843b22f2023c8bb8459008e0ad4044846f095210640994089810e10ec04a80270236119c3ab82df22f2023c8bb8459008e0ad4088841907c602440834063812a009c043843b05be45e4047917708b2011c4a082b50042022405c875701f2018c20c8133020e046c048c4c50122034c502413385be0bcc15a8087090211bc3d682350ab61f9412e859708ce0d5450e40f981f2021c04a82b5004e25048bb917905be022405c8757011e116402382f3038a0b140e981d708ce0444240846b08da11541f784a70fca165c09480c5004a09b454f841d157504a617980b1004a253c6bc4111862e0bcc04384530166015401f802512ba258c06283d481f3021c04a82b5004e25048bb917905be10ec04480b90eae023c22c804701f2035c14781dc81f318fc15a80b900420b7c04782f301f20994262863f04ca01ec3f280250122034c55d40f99b3e133431f808f05e6021c16281d308ce2dcc2ba87e5016601541aa80248173040c0fe83250a0a058a044c01f004210ec0c487551f1e052c26d8405066e13fc283880a804f0ad401381890112007c02c81fd029502268bb808722f2023c22c8047011102de0b0851303b1009e043843b05be45e4047917708b2011c15a80b7004e02e402b802923b902e615a82f3011e021c8bc917708b2011c16f80b7004e10ec218803900b24ab2013c02722f102de043843b22f245dc008855508de022402c805701330c6c059803e808f14f41d282cf07f603a497e804706420cfc17d826b01320a4c4a192f9035206bc999832681331d5497c4097818a21a42be8240812b025c8bc9177011e04ec04a8087087604cc15a81f10ab20b7401c8137229e227a04bd179056a46ea04ac2b519b5024e76e8110810b2a7c08c8a34808300f42594025804a021c4e8804112e9009604389d1007e02944cf84130d8609e44f485a300ee00944f840778bea1e42027c31502310096012897480830cf409a89ff004a27c44f4838d09a6167c2fa803f1406029413c893f0eee0c7c0cf4025838227fc082803f13d2167c0098087071215f495681c5008245f44fd8345004901060438278804b267c501803f0392021c4e8800d81020292000c0410002009419e8077001a025404b802500020cf4027807680830004012833d00ee010404a8097009f02dc3d086fb009d01060008025067a01dc0208783268602da020c001004a0cf403b80850496025404b8041016e024c3d040418002009419e80770a2648ec3e680010082026404b9211048e4312049c6fb061a22da042c099012e1652012c087007a233c000807711ae003605b8bd910d900060438001103a00944078093012e202414a800d10260c8c0428633014d0036930800c810b0004043881d004a203c042882b0bea202414a831523d2167441c4085810e000440e8809004a203c14a800d012e12848de881308c6205a012c025001a0d14000883102aa025404c8b5b097220ac41784dd025100963b186c1004901b62f98350809f0c3446040258002021c04a8097102e0c3440e400d907e0006000800d0db61a1c01e894710da) (ReplayFast.packedGroup 6 0xb9c60e8017000e07248e68126802f2d8c6a98b64802b050c8694011827e003661b8c8516e20204601400b800602fc0438bff1866104c5b64003801a000c00582f3002e006400d8011058a13ec3f285070a02170c00f801d007a16f42d3807f11c600540ba88ef0822008401383ad00460c3c0828ee300f601a2013c00121ae417488a833b2135008e03383ad07861104082807121b641848518f5d04d6163200ac31b002a008616f864705e1007e30a8019002e002c00887e509f60b14179800d010e16f42d380dd0aca158416f8519069a128c082842500f607aa008c01700321f9400680030022002c1798019004613ec2de8026802300f40018029061e002c179801d0032007c00d8481002e0ad404387e50a0e14042cb802d005e00840db80110f1226dc2338128805f007c01684d90032006c001800d00160bcc28380170fca00a4187801d038a120415a85bd07de0d640d980b1113a23ea016c01704420062014c019002e00f4110801900160bcc00e80030946006c1c380b1010e006c001800d00160bcc00c8481003a00a431287ab0d861e843b880a5005a0bc4017831f132100be01f808708260a644e5402d8016029401f80870036000c0068017003e00643f285c305e6128c1c38481003a00a431287ab0d86137422a84210ffa0b3c16f8f8f0412016c7d4869d08261d22014c0030032002c17984a309ba00a4474886f07d500a600582f30006006425187fd030a137422a8421083e007c043802b04aa12bc50e884118b60212011c5df0c2e008a013c5650ac217a41a6802388e6128a00fc00b05e6012200dc00b05e6021c1b3401980160bcc0438367000600340ad401780060034055836b0682005c1df83b6802f18f431885e500160bcc001800d09f60ef400b84a308aa0b14082807b16d1005e2ed85e508fd004612d80b4801700f4001800b001a14948df8011020a005c40084a2802f1f748df805d001604ec0f48617056a0fda008c7dd237e000c006800b0a4a04ec28087e500ba0ad401e85bd07461b4c111806b23760532005d3090fb9000e008800305e6222400682b50032185406e800b04761cec00b82cb1112021c02f839b183a112c212809f0136033488e81a7000e042c3f140178e76021c95291fd2559002e006801901ba004400182f3056a021c0058017254a4ab402f801b059a04042228b1b0e3e10ba00dd2a5056a30741cc40178016006430a801100060bcc444800d056a021c00b8c1d03fa4ab41cd80ff06e21cec7bb803b243a09a200bc00b002e017c00680190022222415a80872476006c1668101088a0aac8ff9323085d006e0f986d88033004415a80190036112c165401b8032004400182f311120ad400e823b05960bcc251861701e10066008800305e6222400682b5010e006421d82e105be006c919801f0cc60edc011811d261614b40129171003a042a011c889076e0c1c996803f0762043a00fc47d1696196c27f805f0131006e00f8dfd0035007e043843b0596017c0808cb706ea47f200dcc1d163622242c991690f9217bc1b982ca80330034008800305e60ad4167801700320bbc11385db0bba006c00088890ca6021c00f866302ba4634014837126160c1c853932d221a44ac7768feb20ca44c413b803f00f205f4875840723bd007e60e844d003e1ed41cb401f91120d6c183807b004a042c3d8831b1439006e01b930b23f9006600b8003056a0b8c00c81f7037a48cc22285930bde45a401d40198006005c171805f056a033c0f793d10e7610943ef4017822a004600182f3058a00442ef85db0c2e00f400b82010945005e66f83988023021c00880170a62075400c86f719ea171200cc0870006004400b801900c20ad49e887de803307442978061056a0e5400c82ef1a42033c5ce827c8033074416282b508760a2c5ce80f70bde07043b94017856a004400182f3028a07b2008c03d001a005c0e680111eca33b200bc06101ba0762008c003007a1c7403082c51112003415a81cd1eca24643f9863d00760a6c16f91f323de15ac008816480070ad404380170c2a46ec174843b058e20040f88615111204ec00682b5000600640cd80df0cc6128c2e790fc80330ad41408140802f0ad400c82e905ca4fec0308017007a088a00cc2b5003218441758b7b0d65006615a82c7056a2dec4448087002e33d43d7803f007a021c183811f01864e843ab4017911204ec07d85a701e61902006c019001a22241b78941056a021c0118017003610ec48c84bb0071006e006836f010e0ad44a08019003e45e400b888900460bbc174801b0ab24dbc16e82f3026e03f401380831a0a053c952804b092a123c3fa402786de021c9ed839a803f0dbc44480231282207a00bcb1d06de222401192b1003e00b415a91790a26066c00b80b71b35008e043813b22f245dc22c8046803300341b780190a3645e200cc889006600bc010836f12820ad4043801900460e7c62d87dd05e6128c3c4846f191603a401d891b067e0a9498f402380660dbc2c9843f0896322c2f782c9018203a401d87c923e6246c19f92f91b2e014c147812e803300bc1b782b5003248cc01191af1639008e04387b922f245dc3b681090dbd006600c802106de250415a813d1a7e02cc2f782c5088a19ac0e0839e803300bc010836f12820ad4043917922ee))) (q (q (ReplayFast.packedGroup 6 0x5464980410996003438792f3032200649108166801b13446588c510622478432285c70b920034057401599622c945c982a7128a0a54916808119e6029c38781c517ba028c37d82b502ce16bc60e81910b9a32742678348802712946588c510622004c0068c930082132c26884b6802718140018bdc801b00342688c92801b004c25282a7042e314418f83110b4e00346518623153e436438281e90522098491082288027466c658400d854e169c665800102563274267898f042e32c4628831f0622000c5ee8333001a0a44130922104a607a454f400d9bd6160c8f44001807a003404380011896008c5da800b1392004c003838b09220e645f583330652441424f80148027008c006801b0026041406d82b30bce0b2200ac001010e2724005800d00360acc57285fd043601f47ce800680270034264801a8003004c01e802300020cf400d8bd7064600540008ca71632008c5eb833d1712495c14a87c118310006010800100462e8a010c00d24c200040108ac7166e07240408bda804300349308020804749840064021863e0cf400a801a80030c8c167833d0036000400ac01503d1004e05d800c800300340008ab3171a004c05d8b8a802715c403940018002004c35e800d0176003400d823306a5004e000800d0d5a03945844001864617cc00080231332080c01f4001801a0c8c30285f30036008418a85a10026009c95491e90bb2351c4318191032a064c271826f0e8a104426f850900022c0400584a1231e2c22010c00d059e2acc33f8021005200ae2be800a8053003406a8fd2804f17cc39540238b3e2792010cb371332044c5c1400d800a003200fc0030119003600180870019006e0028003010e006c006cb1f044a003200ec5f30b3e01b48af8d1d22fa19b42ea81fe803700f454b80c7142a0074005801b003e253c4f684eb13f1007e0638a15003a002c54784911b62006c249859f15050076005803d0afa2a5a00dc1e3010e299a00cc3450b4e4a84962836c80232ef419987bc801b009400580030bfa01f45de83331d71002e00c800d1b1200440058a788033035400640118006021c00880192541004e2f985a10405002e04380130006002c3bd803d008602fc2b8801b0aa628ea00dc01314f5002e0098733007a010c2f9800b0b661912009c003002200346ef801d178a004c27184e504264a84680932e802700446ef801d178a004c2d6803d0086143401086350c02007c3c040138a7a004c05f80110126006c5e54021803a2f2c2d6800b002200f46ef8043178a0c7400fc3e1177d0076008853d0026024c05f801b83c201449504013807a02fc00580430026013c0018b310be60b9c07a8b408027021c01e804316a2002c05f80d10231002e26680130036021c0018b311a5a0ccc1d185e70015006e16784cd0022021c32080199a5a005619980ab04a5004e00980bf007a010c00a80e700061d7a00ac003049d004e05f80bd1eea1af43b786ef0562021c5f14011802218ec31f83a2802302fc0098043010e0344006801516a230a461a8be324c20724008821f175a14a46c893c6802b02fc0098043010e03442cb801916c62dbc5a0831f00362d942698131071a1ddc00a8689041a369a00dc00d24c218ec06d8a24803318ec00680bf052a00646008c6124c20c7c00a8a7b09a6036c6354019817e004c02181c90c76003404380d124c2005c5fa8777149a036c5fb40178392020200ac013008617cc04380d10b2e457c31c8b51186a1afc5f140138c7e18ec65f4011810e30d4287851f0c7e00341c180650c1e128410983f31f224d2c0868c2e801b000c01e806e80170c248b18252800f001c4e2803d1886002c6228ae30ae200342d3867f188203845d893e303c2044c7e0400d807a2d54621800b188a2b8c7ba876f0dde000c5d882b117cd002e05d800798920016001822c800300049364003800649840028a7d0016001c984800d047623c400181d5008600140098a710e0e29ba006c003000a49840628a7c801700f40029261000e0714001804305ce002c001829f0a1e29ea005c087001a02fa002d261000e4c240e28003002602fc15a80870382010c002801503d20b9c93a800b0022005c3d782c50ffa0a7c28587890946049200bc00b000602fc00392610382001400a92a103d213642df83ef126e48a40bc400b800602fc00392610382001400a9309002e4a840f4823905ce137c02181c5010e00648e0801b223a4c4c2df801d114a4d6c005401d8c2a1df433483248037137c3d782c50055006605f808703d2003200bc00724c2070400280c5000602fc00a8043010e07a40084015a612176c2f18631047605141908567040e322c0a34005a4c2001c9848003010e001400a813a800b000c93081c10086001c98481c5002602fc04381e909be08e411182e702d6040c19281a1000a19a4068800d23e2031400b80ad052a30ac3838c28800f001c00c81e90d66000c03d8a7c80330ad416592b70d661f7400180bf010e1b1400ac23b23b2094c0628256800f1acc00180070bba185c30a930b02f1001e0038087000602fc15a82cb256e0c6c67a82ee800f0ad416592b70d661f7400180bf010e0b7c0038c3716e20a5412b80150022010c2d2923b0d29001e04387a30006047402182b505964adc0628013017e021c06884c700f6) (ReplayFast.packedGroup 5 0x4c0004007800600040038017002201c44c78041000a08dc00a8417003601141578605006201948ac850f001900460088000802f01e400040078b4e0132000c001006200f44c7800100de011400c80410c8a1c3c02b8413005d000601e8019000a001c4c780050082005c16780670c0a01b400c80230c8a18e4378870f0d820004916915f00c200e41c6937f040e0072000c063008e045c0004017802e07044c7401780da006401e8005000e008c0104007809200d400b800680470064269803d00c2017401d8005002f005c00040218042000c01b4021808219143878021000600ca010c0410032104c02e802103920e340124021807a001200cc041004600640138029062a01dc360802d009e000c010404fa1420002026c1cf03aa04d4121827e8017126c005402580ea0002005c0cb007a0014005802b235e016a005c0cb00060c3c04382f90015007e00f81ba8017195c01288891d82013487e800b033a43d427f830b163901364448ec103ca195c2258025025a3e22005c3c70015012e03e800a808b016c039863100d623c402b803d000a016431b802f001636343b78d150006006a000c0550002010e043801380060042000c055008a070400280690be6012c00080430026134402f404b808a010c026808700a60c54012864d00963564027404d80a2013403d4051809a011402885f500fe010c009c08700a60c54322870f0826004a03fc05109a6017a026c04d00f30d14000404d809a01e403dc03d00d101e60438053009a011418a8051099e17d4322870f0026104c021404d8086014426785f5009a013e001804e809b08dc0438053009a0104006c2af0c0a0c7c18886450c864aa49ee80c90de24b3c27484e701c60b64138913c800b00140064011800a0042020c00500810096002802480e700142574071800a0e02037c005039501b6002825480d700144cd4069800a2512033c00517790196002883c80c700145f94061800a2dda02fc005192901760028c3e80b7001450e4059800a2a2a02bc005146901560028aa480a7001462a4051800a327a027c00517c101360028954809700146524049800a2e02023c00516c101160028b9680870014613403b800a302a01cc005169d00de0028baa806b00146094033800a2cf2018c00514d900be0028a5c805b001456e4029800a2c1a013c0051575008e0028aea80430014566401b800a292200cc005161d00560028a9280270014595400d80262a7c19e800d1841004e0438c50801b21a46288b25062232c4006800108862e4c4a28c93052a48b40408cf30d8607145ee8077056a307464e400d89be314425280130272)) (q (ReplayFast.packedGroup 2 0x1604380030666000c002800726924c24004890d007d001e00280070013023c0454007807e000486580bb1dba002410390e8800b1a14000c03d000a0004005801f0086001600280870002000c19980d911e10016002808700620c7c017400580ae021c0188069008a00142f9820300b500060438007005e) (ReplayFast.packedGroup 0 0x180d50001000e00280870006023c11f800f009600f4430802b1d81)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43203 : (runProg 6 (evenMask 217) (s43203,get4 s43203 0) p43203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h63 h64 h75 h76 h84 h90 h93 h94 h104 h112 h116 h117 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s43203 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4031 u76 76),(R Z7375 u116 116),(R u1 Z4 1)⟩,⟨Z973,(R (R Z4894 u76 76) u117 117),Z973,Z973⟩,⟨(R Z1948 u40 40),(R (R (R Z5528 u93 93) u100 100) u117 117),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6704 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z163,(R Z4207 u100 100),(R Z7588 u28 28),Z163⟩,⟨(R u71 Z1163 71),(R (R Z5003 u14 14) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2242,(R (R Z5698 u100 100) u117 117),Z2242,Z2242⟩,⟨Z3375,(R Z6804 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u90 Z476 90),(R Z4507 u100 100),(R (R Z7768 u28 28) u116 116),(R u90 Z476 90)⟩,⟨Z1458,(R (R Z5140 u84 84) u102 102),Z1458,Z1458⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6068,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3595,Z6890,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4757 u76 76) u84 84) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1706,Z5275,Z1706,Z1706⟩,⟨Z2722,Z6360,Z2722,Z2722⟩,⟨Z3803,(R Z7105 u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4075 u14 14) u100 100),(R Z7449 u28 28),(R u65 Z22 65)⟩,⟨Z1038,(R (R Z4923 u14 14) u93 93),Z1038,Z1038⟩,⟨(R u121 Z2119 121),(R Z5575 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6733,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4351,Z7615,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1207 u56 56),(R (R Z5047 u14 14) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u112 Z2280 112),(R Z5792 u117 117),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3425,Z6821,Z3425,Z3425⟩⟩,⟨⟨Z547,Z4583,(R Z7817 u116 116),Z547⟩,⟨Z1558,(R Z5178 u84 84),Z1558,Z1558⟩,⟨Z2572,Z6148,Z2572,Z2572⟩,⟨Z3647,Z6921,Z3647,Z3647⟩⟩,⟨⟨(R u112 Z788 112),(R (R Z4799 u76 76) u93 93),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R Z1763 u102 102),(R Z5422 u93 93),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u62 Z2790 62),Z6440,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3859,(R Z7189 u75 75),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4116 u14 14),(R Z7499 u116 116),(R u1 Z38 1)⟩,⟨Z1082,(R Z4958 u14 14),Z1082,Z1082⟩,⟨Z2166,Z5608,Z2166,Z2166⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R Z6755 u75 75),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4407 u93 93) u117 117),(R Z7671 u116 116),(R u7 Z308 7)⟩,⟨(R u90 Z1317 90),(R (R Z5090 u84 84) u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2334,Z5918,Z2334,Z2334⟩,⟨Z3498,(R (R Z6846 u28 28) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R Z621 u14 14),Z4674,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1609,(R (R Z5223 u93 93) u100 100),Z1609,Z1609⟩,⟨Z2619,(R Z6224 u75 75),Z2619,Z2619⟩,⟨Z3707,Z6976,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4826 u76 76) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,(R Z5444 u100 100),Z1821,Z1821⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6512,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3881,(R (R Z7225 u75 75) u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4156 u84 84),(R Z7550 u116 116),(R u65 Z71 65)⟩,⟨(R Z1126 u94 94),(R (R Z4980 u14 14) u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2207,(R (R (R Z5659 u100 100) u102 102) u117 117),Z2207,Z2207⟩,⟨Z3325,Z6782,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4471 u100 100) u102 102),(R Z7733 u28 28),(R u7 Z340 7)⟩,⟨Z1374,(R (R Z5116 u84 84) u102 102),Z1374,Z1374⟩,⟨(R u126 Z2393 126),Z6004,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3531,Z6866,Z3531,Z3531⟩⟩,⟨⟨Z696,(R (R (R Z4737 u14 14) u76 76) u93 93),Z696,Z696⟩,⟨(R u1 Z1663 1),Z5245,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2660 u116 116),Z6292,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3739,(R Z7038 u75 75),Z3739,Z3739⟩⟩,⟨⟨Z926,(R (R Z4847 u76 76) u100 100),Z926,Z926⟩,⟨Z1879,(R Z5504 u117 117),Z1879,Z1879⟩,⟨(R u121 Z2957 121),(R Z6596 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z3983 u76 76),(R Z7269 u75 75),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4051 u14 14) u84 84),Z7407,(R u1 Z9 1)⟩,⟨Z980,(R (R (R Z4907 u14 14) u84 84) u93 93),Z980,Z980⟩,⟨(R u7 Z1992 7),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),(R Z6714 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4232,(R Z7593 u28 28),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u71 Z1171 71),(R (R (R Z5008 u14 14) u102 102) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2250,(R Z5712 u102 102),Z2250,Z2250⟩,⟨Z3384,(R Z6808 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z488 u76 76),(R Z4518 u102 102),Z7778,(R Z488 u76 76)⟩,⟨(R Z1469 u61 61),(R Z5149 u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R u112 Z2503 112) u128 128),(R Z6096 u116 116),(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,⟨Z3611,Z6894,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4763 u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1724,Z5286,Z1724,Z1724⟩,⟨Z2731,Z6380,Z2731,Z2731⟩,⟨Z3820,(R (R Z7135 u28 28) u116 116),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4080 u14 14) u102 102),Z7461,(R u65 Z26 65)⟩,⟨Z1047,(R Z4927 u14 14),Z1047,Z1047⟩,⟨(R u121 Z2128 121),(R (R Z5587 u100 100) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6740,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z270,Z4364,Z7634,Z270⟩,⟨(R u120 Z1223 120),(R (R Z5059 u84 84) u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2299,Z5826,Z2299,Z2299⟩,⟨Z3437,Z6826,Z3437,Z3437⟩⟩,⟨⟨Z553,Z4603,Z7827,Z553⟩,⟨(R u63 Z1566 63),(R Z5185 u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2585,(R Z6172 u75 75),Z2585,Z2585⟩,⟨Z3656,Z6939,Z3656,Z3656⟩⟩,⟨⟨Z811,(R Z4807 u76 76),Z811,Z811⟩,⟨Z1773,(R (R Z5427 u93 93) u117 117),Z1773,Z1773⟩,⟨(R u126 Z2816 126),(R Z6456 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3863,(R Z7195 u75 75),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4124 u84 84),(R Z7512 u28 28),(R u1 Z42 1)⟩,⟨Z1100,(R Z4964 u14 14),Z1100,Z1100⟩,⟨Z2175,Z5615,Z2175,Z2175⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6760 u75 75),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4422 u100 100),(R Z7685 u116 116),(R u7 Z316 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5096 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2345,Z5956,Z2345,Z2345⟩,⟨Z3506,Z6852,Z3506,Z3506⟩⟩,⟨⟨Z629,Z4688,Z629,Z629⟩,⟨(R Z1630 u64 64),(R Z5227 u93 93),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2626,Z6240,Z2626,Z2626⟩,⟨Z3715,Z6984,Z3715,Z3715⟩⟩,⟨⟨Z877,(R Z4830 u76 76),Z877,Z877⟩,⟨Z1828,(R Z5449 u100 100),Z1828,Z1828⟩,⟨(R u57 Z2935 57),Z6532,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3885,(R Z7244 u75 75),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4168 u84 84),(R Z7566 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),(R Z4985 u14 14),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2213,(R Z5667 u100 100),Z2213,Z2213⟩,⟨Z3333,Z6786,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z392 1),(R Z4478 u100 100),(R (R Z7739 u28 28) u116 116),(R u1 Z392 1)⟩,⟨(R Z1390 u75 75),(R (R Z5123 u84 84) u117 117),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u63 Z2417 63),(R Z6021 u116 116),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3547,(R Z6872 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4741 u14 14) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1675 1),(R Z5250 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2664 u116 116),Z6308,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3754,(R Z7044 u75 75),Z3754,Z3754⟩⟩,⟨⟨Z941,(R (R Z4857 u76 76) u102 102),Z941,Z941⟩,⟨Z1894,(R Z5512 u93 93),Z1894,Z1894⟩,⟨(R u121 Z2961 121),Z6628,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z3999 u76 76),(R (R Z7276 u75 75) u116 116),(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4056 u14 14),Z7416,(R u1 Z14 1)⟩,⟨Z989,(R (R Z4911 u14 14) u84 84),Z989,Z989⟩,⟨(R u7 Z1997 7),(R (R Z5547 u93 93) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3048 121),Z6719,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z194,Z4248,Z7598,Z194⟩,⟨Z1182,(R (R Z5017 u14 14) u117 117),Z1182,Z1182⟩,⟨Z2257,(R (R Z5739 u102 102) u117 117),Z2257,Z2257⟩,⟨Z3390,Z6812,Z3390,Z3390⟩⟩,⟨⟨Z500,(R (R Z4540 u102 102) u117 117),(R Z7796 u116 116),Z500⟩,⟨(R u62 Z1504 62),(R Z5159 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u57 Z2518 57),Z6112,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3616,(R Z6899 u116 116),Z3616,Z3616⟩⟩,⟨⟨Z758,(R Z4771 u76 76),Z758,Z758⟩,⟨Z1734,(R Z5299 u117 117),Z1734,Z1734⟩,⟨(R Z2741 u61 61),Z6404,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3830,Z7154,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4091 u14 14),Z7470,(R u65 Z30 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4932 u14 14),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2141,(R Z5592 u100 100),Z2141,Z2141⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6746 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4380 u93 93) u102 102),(R Z7641 u116 116),(R Z294 u72 72)⟩,⟨(R u57 Z1253 57),(R Z5064 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2310,(R Z5858 u117 117),Z2310,Z2310⟩,⟨Z3445,Z6832,Z3445,Z3445⟩⟩,⟨⟨Z561,Z4628,(R Z7838 u116 116),Z561⟩,⟨(R Z1600 u93 93),(R Z5210 u100 100),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2605,(R Z6188 u75 75),Z2605,Z2605⟩,⟨Z3665,(R Z6957 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4815 u76 76) u93 93) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,Z5433,Z1790,Z1790⟩,⟨(R u63 Z2839 63),Z6472,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3873,(R Z7203 u75 75),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4139 u84 84),Z7521,(R u65 Z63 65)⟩,⟨Z1105,(R (R Z4969 u14 14) u93 93),Z1105,Z1105⟩,⟨(R Z2185 u122 122),Z5641,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3317,Z6767,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z327 71),Z4448,(R (R Z7695 u28 28) u116 116),(R u71 Z327 71)⟩,⟨Z1352,(R (R (R Z5103 u84 84) u93 93) u100 100),Z1352,Z1352⟩,⟨(R u62 Z2356 62),Z5972,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3519,Z6856,Z3519,Z3519⟩⟩,⟨⟨(R Z650 u93 93),Z4703,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1638,(R Z5235 u100 100),Z1638,Z1638⟩,⟨Z2634,(R Z6256 u28 28),Z2634,Z2634⟩,⟨Z3725,(R Z6990 u116 116),Z3725,Z3725⟩⟩,⟨⟨(R u90 Z899 90),(R Z4836 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1838,Z5467,Z1838,Z1838⟩,⟨(R u57 Z2941 57),(R Z6560 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3939,(R (R Z7253 u28 28) u75 75),Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4174 u84 84) u117 117),Z7571,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z4992 u14 14) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2226,(R Z5675 u100 100),Z2226,Z2226⟩,⟨Z3351,Z6794,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z422 65),(R Z4489 u100 100),(R Z7750 u28 28),(R u65 Z422 65)⟩,⟨(R u90 Z1421 90),(R (R Z5129 u84 84) u100 100),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u112 Z2431 112),(R Z6036 u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3574,(R Z6881 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4746 u14 14) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R Z5256 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2670,Z6324,Z2670,Z2670⟩,⟨Z3776,Z7071,Z3776,Z3776⟩⟩,⟨⟨Z958,(R Z4866 u76 76),Z958,Z958⟩,⟨(R (R (R Z1921 u102 102) u103 103) u117 117),(R (R Z5517 u93 93) u117 117),(R (R (R Z1921 u102 102) u103 103) u117 117),(R (R (R Z1921 u102 102) u103 103) u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6652,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4008 u76 76) u102 102),(R Z7322 u28 28),(R (R Z4008 u76 76) u102 102),(R (R Z4008 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4068 u14 14) u93 93),(R Z7442 u116 116),(R u1 Z18 1)⟩,⟨Z1025,(R (R Z4916 u14 14) u84 84),Z1025,Z1025⟩,⟨(R u57 Z2095 57),(R Z5560 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3069 u127 127),Z6724,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4320,Z7608,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1199,(R (R Z5032 u14 14) u117 117),Z1199,Z1199⟩,⟨(R Z2267 u48 48),Z5759,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3417,Z6817,Z3417,Z3417⟩⟩,⟨⟨Z515,Z4560,Z7812,Z515⟩,⟨Z1554,(R Z5166 u84 84),Z1554,Z1554⟩,⟨(R u121 Z2547 121),Z6128,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3641,(R Z6905 u75 75),Z3641,Z3641⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z4776 u76 76),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5418 u93 93),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u62 Z2777 62),Z6420,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3839,(R Z7170 u116 116),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4107 u14 14) u117 117),(R Z7491 u28 28),(R u65 Z34 65)⟩,⟨Z1077,(R Z4953 u14 14),Z1077,Z1077⟩,⟨Z2159,(R Z5599 u102 102),Z2159,Z2159⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6751 u75 75),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4400 u93 93),Z7654,(R u7 Z302 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5069 u84 84) u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2321 u61 61),Z5890,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3470,(R Z6839 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z599,(R Z4633 u117 117),(R Z7852 u116 116),Z599⟩,⟨(R Z1604 u127 127),Z5216,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2611 u122 122),(R Z6204 u75 75),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3671,(R Z6969 u116 116),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4820 u76 76) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5438,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 Z2858 120),Z6492,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3877,(R Z7215 u75 75),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4147 u84 84) u102 102),(R Z7537 u116 116),(R u65 Z67 65)⟩,⟨Z1118,(R (R Z4974 u14 14) u93 93),Z1118,Z1118⟩,⟨Z2189,(R (R Z5654 u100 100) u102 102),Z2189,Z2189⟩,⟨Z3321,Z6773,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z335 7),(R Z4456 u117 117),Z7714,(R u7 Z335 7)⟩,⟨(R Z1363 u28 28),(R (R Z5110 u84 84) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2380 126),Z5988,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3525,(R Z6861 u116 116),Z3525,Z3525⟩⟩,⟨⟨Z683,(R Z4716 u117 117),Z683,Z683⟩,⟨(R (R Z1655 u94 94) u128 128),Z5239,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2655,Z6272,Z2655,Z2655⟩,⟨Z3733,Z7012,Z3733,Z3733⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4841 u76 76) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1844 u40 40),Z5483,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6576,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R (R Z3976 u14 14) u76 76),(R Z7261 u75 75),(R (R Z3976 u14 14) u76 76),(R (R Z3976 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨Z159,(R Z4184 u84 84),(R Z7578 u28 28),Z159⟩,⟨(R u7 Z1148 7),(R (R Z4997 u14 14) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2238 u75 75),(R Z5685 u100 100),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3357,Z6798,Z3357,Z3357⟩⟩,⟨⟨Z440,(R Z4495 u100 100),(R Z7755 u28 28),Z440⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5134 u84 84) u100 100) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u112 Z2484 112),Z6052,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3589,Z6886,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4753 u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),Z5268,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2680,(R Z6344 u116 116),Z2680,Z2680⟩,⟨Z3783,(R Z7080 u116 116),Z3783,Z3783⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4879 u76 76) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,(R (R Z5523 u93 93) u100 100),Z1931,Z1931⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6672,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨(R Z4020 u76 76),Z7329,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4035 u76 76) u117 117),(R Z7393 u116 116),(R u1 Z5 1)⟩,⟨Z974,(R (R Z4899 u76 76) u117 117),Z974,Z974⟩,⟨Z1949,(R (R Z5530 u93 93) u100 100),Z1949,Z1949⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6708,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z164,(R Z4208 u100 100),(R Z7589 u28 28),Z164⟩,⟨(R u71 Z1165 71),(R (R Z5004 u14 14) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2244,(R Z5700 u100 100),Z2244,Z2244⟩,⟨Z3376,Z6805,Z3376,Z3376⟩⟩,⟨⟨(R u90 Z483 90),(R Z4508 u100 100),Z7769,(R u90 Z483 90)⟩,⟨Z1459,(R (R Z5142 u84 84) u102 102),Z1459,Z1459⟩,⟨(R u112 Z2493 112),Z6076,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3596,(R Z6891 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4758 u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,Z5277,Z1712,Z1712⟩,⟨Z2723,(R Z6364 u28 28),Z2723,Z2723⟩,⟨Z3805,Z7124,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4076 u14 14) u100 100),(R (R Z7451 u28 28) u116 116),(R u65 Z23 65)⟩,⟨Z1041,(R Z4924 u14 14),Z1041,Z1041⟩,⟨(R u121 Z2121 121),(R (R Z5577 u93 93) u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6735,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z247,Z4352,(R Z7616 u116 116),Z247⟩,⟨Z1210,(R Z5049 u14 14),Z1210,Z1210⟩,⟨(R (R Z2292 u76 76) u100 100),Z5805,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3427,Z6822,Z3427,Z3427⟩⟩,⟨⟨Z548,Z4584,Z7819,Z548⟩,⟨(R u63 Z1560 63),(R (R Z5179 u84 84) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2576,Z6156,Z2576,Z2576⟩,⟨Z3649,Z6924,Z3649,Z3649⟩⟩,⟨⟨(R u112 Z794 112),(R Z4800 u76 76),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5423 u93 93),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u62 Z2792 62),(R Z6444 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3860,(R Z7191 u75 75),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4121 u84 84),Z7503,(R u1 Z39 1)⟩,⟨Z1088,(R Z4960 u14 14),Z1088,Z1088⟩,⟨Z2169,Z5611,Z2169,Z2169⟩,⟨(R u63 Z3229 63),(R Z6756 u75 75),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4408 u93 93) u117 117),Z7672,(R u7 Z309 7)⟩,⟨(R u90 Z1322 90),(R (R Z5091 u84 84) u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2336,Z5930,Z2336,Z2336⟩,⟨Z3501,Z6848,Z3501,Z3501⟩⟩,⟨⟨(R Z623 u14 14),Z4675,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1614,(R (R Z5224 u93 93) u102 102),Z1614,Z1614⟩,⟨Z2620,(R (R Z6228 u75 75) u116 116),Z2620,Z2620⟩,⟨Z3708,Z6978,Z3708,Z3708⟩⟩,⟨⟨Z859,(R (R Z4827 u76 76) u102 102),Z859,Z859⟩,⟨Z1822,(R Z5445 u100 100),Z1822,Z1822⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6520,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨Z3882,(R Z7227 u75 75),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z87,(R Z4157 u84 84),Z7561,Z87⟩,⟨(R Z1127 u94 94),(R Z4981 u14 14),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2208,(R (R Z5661 u100 100) u102 102),Z2208,Z2208⟩,⟨Z3326,(R Z6783 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z342 7),(R Z4473 u100 100),(R Z7734 u28 28),(R u7 Z342 7)⟩,⟨Z1376,(R Z5117 u84 84),Z1376,Z1376⟩,⟨Z2401,Z6008,Z2401,Z2401⟩,⟨Z3534,(R Z6867 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4738 u14 14) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1666 1),(R (R Z5247 u100 100) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2661 u116 116),Z6296,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3741,(R Z7040 u75 75),Z3741,Z3741⟩⟩,⟨⟨Z928,(R (R Z4849 u76 76) u102 102),Z928,Z928⟩,⟨Z1885,(R (R Z5509 u93 93) u100 100),Z1885,Z1885⟩,⟨(R u121 Z2958 121),Z6600,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z3984 u76 76),(R (R Z7270 u75 75) u116 116),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4052 u14 14) u84 84),(R Z7409 u116 116),(R u1 Z10 1)⟩,⟨Z982,(R (R Z4908 u14 14) u84 84),Z982,Z982⟩,⟨(R u7 Z1993 7),(R (R Z5540 u93 93) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),Z6715,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z4235,(R Z7594 u28 28),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u71 Z1172 71),(R (R Z5010 u14 14) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2251,(R Z5715 u102 102),Z2251,Z2251⟩,⟨Z3385,Z6809,Z3385,Z3385⟩⟩,⟨⟨Z496,(R Z4524 u102 102),(R Z7780 u116 116),Z496⟩,⟨(R Z1470 u61 61),(R Z5151 u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2507,Z6100,Z2507,Z2507⟩,⟨Z3613,Z6895,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,Z5287,Z1726,Z1726⟩,⟨Z2735,Z6392,Z2735,Z2735⟩,⟨Z3823,Z7137,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4083 u14 14),Z7464,(R u65 Z27 65)⟩,⟨Z1049,(R Z4928 u14 14),Z1049,Z1049⟩,⟨Z2131,(R Z5588 u100 100),Z2131,Z2131⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6741,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4371 u93 93),Z7636,(R Z271 u14 14)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5060 u84 84),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2304,(R Z5828 u117 117),Z2304,Z2304⟩,⟨Z3439,(R Z6827 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z555,Z4614,(R Z7828 u116 116),Z555⟩,⟨Z1574,(R (R Z5188 u84 84) u117 117),Z1574,Z1574⟩,⟨Z2586,(R Z6176 u75 75),Z2586,Z2586⟩,⟨Z3658,(R Z6944 u116 116),Z3658,Z3658⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4809 u76 76) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,(R Z5429 u93 93),Z1787,Z1787⟩,⟨Z2825,Z6460,Z2825,Z2825⟩,⟨Z3864,(R Z7198 u75 75),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4132 u84 84),Z7513,(R u1 Z43 1)⟩,⟨Z1101,(R (R Z4966 u14 14) u93 93),Z1101,Z1101⟩,⟨Z2177,Z5626,Z2177,Z2177⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6761 u75 75),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4423 u100 100),(R Z7688 u28 28),(R u7 Z317 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5098 u84 84) u117 117),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2346,Z5960,Z2346,Z2346⟩,⟨Z3512,Z6853,Z3512,Z3512⟩⟩,⟨⟨(R Z646 u93 93),(R Z4695 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5229 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2631,Z6244,Z2631,Z2631⟩,⟨Z3716,Z6985,Z3716,Z3716⟩⟩,⟨⟨(R Z885 u26 26),(R Z4832 u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1832,(R (R Z5450 u100 100) u117 117),Z1832,Z1832⟩,⟨(R u57 Z2936 57),(R Z6536 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3886,(R (R Z7246 u75 75) u116 116),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4170 u84 84),Z7567,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z4987 u14 14) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2217,(R (R Z5668 u100 100) u117 117),Z2217,Z2217⟩,⟨Z3337,Z6789,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z398 1),(R Z4480 u100 100),(R Z7741 u28 28),(R u1 Z398 1)⟩,⟨(R Z1391 u75 75),(R Z5125 u84 84),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u63 Z2418 63),(R Z6024 u116 116),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3548,Z6878,Z3548,Z3548⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4742 u14 14) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1677 1),(R Z5252 u100 100),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2665,(R Z6312 u28 28),Z2665,Z2665⟩,⟨Z3756,(R Z7049 u75 75),Z3756,Z3756⟩⟩,⟨⟨Z942,(R Z4859 u76 76),Z942,Z942⟩,⟨Z1897,(R Z5513 u93 93),Z1897,Z1897⟩,⟨(R u121 Z2962 121),Z6632,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4002 u76 76) u100 100),(R (R Z7288 u75 75) u116 116),(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4063 u14 14),Z7419,(R u1 Z15 1)⟩,⟨(R Z992 u28 28),(R (R Z4912 u14 14) u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2083,(R Z5549 u93 93),Z2083,Z2083⟩,⟨(R u121 Z3058 121),Z6720,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4313 u93 93),Z7599,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1187,(R Z5019 u14 14),Z1187,Z1187⟩,⟨Z2258,(R Z5741 u102 102),Z2258,Z2258⟩,⟨Z3412,Z6814,Z3412,Z3412⟩⟩,⟨⟨Z503,(R Z4547 u102 102),Z7799,Z503⟩,⟨(R u62 Z1509 62),(R Z5160 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 Z2535 121),Z6116,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,Z6900,Z3619,Z3619⟩⟩,⟨⟨Z764,(R (R Z4772 u76 76) u100 100),Z764,Z764⟩,⟨Z1736,Z5301,Z1736,Z1736⟩,⟨(R Z2744 u61 61),Z6408,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3833,Z7155,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4092 u14 14),(R Z7472 u116 116),(R u65 Z31 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4933 u14 14) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2147,(R Z5593 u100 100),Z2147,Z2147⟩,⟨(R u62 Z3191 62),(R Z6748 u75 75),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4384 u93 93),(R Z7643 u28 28),(R (R Z295 u72 72) u102 102)⟩,⟨(R u57 Z1254 57),(R Z5065 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2313,(R Z5864 u117 117),Z2313,Z2313⟩,⟨Z3446,Z6835,Z3446,Z3446⟩⟩,⟨⟨Z564,Z4630,(R Z7840 u116 116),Z564⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5211 u102 102),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6192 u75 75),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3666,Z6960,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4816 u76 76) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,Z5434,Z1791,Z1791⟩,⟨(R u63 Z2840 63),Z6480,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3874,(R Z7204 u75 75),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4140 u84 84),(R (R Z7529 u28 28) u116 116),(R u65 Z64 65)⟩,⟨Z1108,(R (R Z4970 u14 14) u93 93),Z1108,Z1108⟩,⟨(R Z2186 u122 122),Z5645,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3318,Z6768,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z328 71),Z4451,(R Z7703 u116 116),(R u71 Z328 71)⟩,⟨Z1355,(R (R Z5105 u84 84) u93 93),Z1355,Z1355⟩,⟨(R u62 Z2365 62),Z5976,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3521,Z6857,Z3521,Z3521⟩⟩,⟨⟨(R Z651 u93 93),Z4704,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1640,(R Z5236 u102 102),Z1640,Z1640⟩,⟨Z2635,Z6260,Z2635,Z2635⟩,⟨Z3727,(R (R Z6999 u28 28) u116 116),Z3727,Z3727⟩⟩,⟨⟨(R u90 Z907 90),(R (R (R Z4838 u76 76) u100 100) u102 102),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1839 u40 40),Z5476,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u57 Z2945 57),(R (R Z6564 u28 28) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3955,(R (R (R Z7255 u28 28) u75 75) u116 116),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4175 u84 84) u117 117),Z7572,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z4993 u14 14) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2232,(R (R Z5676 u100 100) u117 117),Z2232,Z2232⟩,⟨Z3352,Z6795,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z430 65),(R Z4490 u100 100),(R Z7751 u28 28),(R u65 Z430 65)⟩,⟨(R u90 Z1424 90),(R (R Z5130 u84 84) u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u112 Z2434 112),Z6040,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3575,(R Z6883 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4747 u14 14) u76 76) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),(R Z5262 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2674,Z6328,Z2674,Z2674⟩,⟨Z3778,(R Z7072 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z961,(R Z4870 u76 76),Z961,Z961⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5519 u93 93),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6660,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4010 u76 76),Z7323,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4069 u14 14),(R Z7444 u28 28),(R u65 Z19 65)⟩,⟨Z1027,(R (R (R Z4917 u14 14) u84 84) u117 117),Z1027,Z1027⟩,⟨(R u121 Z2112 121),(R Z5561 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3071,Z6725,Z3071,Z3071⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4322 u100 100),(R Z7610 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1203,(R Z5034 u14 14),Z1203,Z1203⟩,⟨(R u112 Z2269 112),Z5763,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3420,Z6818,Z3420,Z3420⟩⟩,⟨⟨Z517,Z4566,(R Z7813 u116 116),Z517⟩,⟨Z1555,(R Z5167 u84 84),Z1555,Z1555⟩,⟨(R u121 Z2548 121),(R Z6132 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,(R Z6906 u75 75),Z3642,Z3642⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z4778 u76 76),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5419 u93 93) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u62 Z2780 62),Z6424,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3840,(R Z7175 u75 75),Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4108 u14 14) u117 117),Z7492,Z35⟩,⟨Z1078,(R (R Z4954 u14 14) u100 100),Z1078,Z1078⟩,⟨Z2161,(R Z5603 u102 102),Z2161,Z2161⟩,⟨(R u126 Z3197 126),(R Z6752 u75 75),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4403 u93 93),(R Z7658 u116 116),(R u7 Z304 7)⟩,⟨(R u121 Z1276 121),(R Z5071 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2325,Z5894,Z2325,Z2325⟩,⟨Z3471,(R Z6840 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z615,(R Z4636 u117 117),Z615,Z615⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5218 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6208 u75 75),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3672,Z6971,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4821 u76 76) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5439 u117 117),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z6496 u28 28),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,⟨Z3878,(R Z7216 u75 75),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4151 u84 84),Z7542,(R u65 Z68 65)⟩,⟨Z1121,(R (R (R Z4975 u14 14) u93 93) u117 117),Z1121,Z1121⟩,⟨Z2194,(R (R Z5655 u100 100) u102 102),Z2194,Z2194⟩,⟨Z3322,Z6776,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z336 7),Z4463,(R Z7716 u116 116),(R u7 Z336 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2384 126),(R Z5992 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3527,Z6862,Z3527,Z3527⟩⟩,⟨⟨Z689,(R (R (R Z4733 u14 14) u76 76) u84 84),Z689,Z689⟩,⟨(R (R Z1656 u94 94) u128 128),Z5241,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2657,Z6280,Z2657,Z2657⟩,⟨Z3735,(R Z7014 u116 116),Z3735,Z3735⟩⟩,⟨⟨Z917,(R (R Z4843 u76 76) u100 100),Z917,Z917⟩,⟨Z1871,(R Z5484 u117 117),Z1871,Z1871⟩,⟨(R u121 Z2954 121),Z6580,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z3978 u76 76) u84 84),(R Z7262 u75 75),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨Z160,(R Z4197 u93 93),Z7581,Z160⟩,⟨(R u7 Z1149 7),(R (R (R Z4998 u14 14) u100 100) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2239 u75 75),(R Z5693 u100 100),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3359,Z6800,Z3359,Z3359⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4496 u100 100),(R (R Z7757 u28 28) u116 116),(R (R Z461 u14 14) u26 26)⟩,⟨Z1449,(R (R Z5136 u84 84) u100 100),Z1449,Z1449⟩,⟨(R u112 (R u104 Z2485 104) 112),Z6056,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3591,Z6887,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),Z5271,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2681,Z6348,Z2681,Z2681⟩,⟨Z3786,Z7096,Z3786,Z3786⟩⟩,⟨⟨(R Z968 u84 84),(R Z4881 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1933,(R (R Z5524 u93 93) u100 100),Z1933,Z1933⟩,⟨(R u57 Z3020 57),Z6692,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4026 u76 76),(R (R Z7360 u28 28) u116 116),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4042 u76 76),Z7398,(R u1 Z6 1)⟩,⟨Z976,(R (R Z4904 u14 14) u84 84),Z976,Z976⟩,⟨(R Z1950 u40 40),(R (R Z5536 u93 93) u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6712 u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z165,(R Z4212 u102 102),(R Z7590 u28 28),Z165⟩,⟨(R u71 Z1167 71),(R (R Z5006 u14 14) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2245,(R (R Z5703 u100 100) u117 117),Z2245,Z2245⟩,⟨Z3378,Z6806,Z3378,Z3378⟩⟩,⟨⟨(R u90 Z485 90),(R Z4514 u102 102),Z7772,(R u90 Z485 90)⟩,⟨Z1461,(R (R (R Z5144 u84 84) u102 102) u117 117),Z1461,Z1461⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6080,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3609,Z6892,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4759 u76 76) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1718,Z5279,Z1718,Z1718⟩,⟨Z2726,Z6368,Z2726,Z2726⟩,⟨Z3806,(R Z7126 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4077 u14 14) u102 102),Z7453,(R u65 Z24 65)⟩,⟨Z1044,(R (R Z4925 u14 14) u100 100),Z1044,Z1044⟩,⟨(R u121 Z2123 121),(R Z5579 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6737,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4354 u117 117),Z7622,(R Z268 u14 14)⟩,⟨(R u120 Z1212 120),(R (R Z5052 u14 14) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2295,(R Z5812 u117 117),Z2295,Z2295⟩,⟨Z3428,Z6823,Z3428,Z3428⟩⟩,⟨⟨Z550,Z4590,(R Z7821 u116 116),Z550⟩,⟨(R u63 Z1563 63),(R Z5181 u84 84),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2581,Z6160,Z2581,Z2581⟩,⟨Z3651,Z6925,Z3651,Z3651⟩⟩,⟨⟨(R u112 Z800 112),(R (R Z4801 u76 76) u100 100),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1765,(R Z5425 u93 93),Z1765,Z1765⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6448,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3861,(R (R Z7192 u28 28) u75 75),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4122 u84 84),Z7508,(R u1 Z40 1)⟩,⟨Z1089,(R Z4961 u14 14),Z1089,Z1089⟩,⟨Z2171,Z5612,Z2171,Z2171⟩,⟨(R u63 Z3230 63),(R Z6757 u75 75),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4415 u93 93),(R Z7676 u116 116),(R u7 Z314 7)⟩,⟨(R u90 Z1328 90),(R Z5092 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2342,Z5942,Z2342,Z2342⟩,⟨Z3503,Z6849,Z3503,Z3503⟩⟩,⟨⟨Z625,Z4676,Z625,Z625⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5225 u93 93),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2622,(R Z6232 u75 75),Z2622,Z2622⟩,⟨Z3710,(R Z6980 u116 116),Z3710,Z3710⟩⟩,⟨⟨Z864,(R Z4828 u76 76),Z864,Z864⟩,⟨Z1826,(R Z5446 u100 100),Z1826,Z1826⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6524,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨Z3883,(R Z7232 u75 75),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z88,(R Z4160 u84 84),(R Z7562 u116 116),Z88⟩,⟨(R Z1128 u94 94),(R Z4982 u14 14),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2209,(R Z5663 u100 100),Z2209,Z2209⟩,⟨Z3328,Z6784,Z3328,Z3328⟩⟩,⟨⟨Z387,(R Z4474 u100 100),(R Z7737 u28 28),Z387⟩,⟨(R Z1388 u75 75),(R Z5119 u84 84),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u63 Z2413 63),Z6016,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3545,Z6868,Z3545,Z3545⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4739 u14 14) u76 76) u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1672 1),(R Z5248 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2662 u116 116),Z6300,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3743,(R Z7042 u75 75),Z3743,Z3743⟩⟩,⟨⟨Z938,(R (R Z4851 u76 76) u102 102),Z938,Z938⟩,⟨Z1888,(R (R Z5510 u93 93) u102 102),Z1888,Z1888⟩,⟨(R u121 Z2959 121),Z6608,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z3990 u76 76),(R Z7274 u75 75),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4053 u14 14),Z7412,(R u1 Z12 1)⟩,⟨Z983,(R (R (R Z4909 u14 14) u84 84) u100 100),Z983,Z983⟩,⟨(R u7 Z1995 7),(R Z5545 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),Z6717,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4240 u117 117),(R (R Z7595 u28 28) u116 116),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u71 Z1174 71),(R Z5012 u14 14),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2252,(R Z5727 u102 102),Z2252,Z2252⟩,⟨Z3386,Z6810,Z3386,Z3386⟩⟩,⟨⟨Z497,(R Z4530 u102 102),(R Z7792 u116 116),Z497⟩,⟨(R Z1471 u61 61),(R (R Z5153 u84 84) u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u57 Z2509 57),(R Z6104 u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3614,Z6897,Z3614,Z3614⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4766 u76 76) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,(R Z5288 u117 117),Z1729,Z1729⟩,⟨Z2738,(R Z6396 u116 116),Z2738,Z2738⟩,⟨Z3824,Z7145,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4084 u14 14),Z7465,(R u65 Z28 65)⟩,⟨(R Z1070 u93 93),(R Z4929 u14 14),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2136,(R Z5589 u100 100),Z2136,Z2136⟩,⟨(R (R Z3120 u122 122) u128 128),Z6744,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4372 u93 93),Z7637,(R Z272 u14 14)⟩,⟨Z1235,(R (R Z5061 u84 84) u100 100),Z1235,Z1235⟩,⟨Z2306,Z5830,Z2306,Z2306⟩,⟨Z3441,(R Z6829 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z557,Z4615,(R Z7830 u116 116),Z557⟩,⟨Z1584,(R Z5208 u93 93),Z1584,Z1584⟩,⟨Z2592,(R Z6180 u75 75),Z2592,Z2592⟩,⟨Z3661,Z6950,Z3661,Z3661⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4813 u76 76) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,(R Z5431 u100 100),Z1788,Z1788⟩,⟨(R u63 Z2836 63),Z6464,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3866,(R (R Z7200 u75 75) u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4134 u84 84) u93 93),Z7518,(R u1 Z44 1)⟩,⟨Z1102,(R (R (R Z4967 u14 14) u93 93) u100 100),Z1102,Z1102⟩,⟨Z2180,(R Z5628 u117 117),Z2180,Z2180⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z6762 u75 75) u116 116),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4440,(R Z7690 u28 28),(R u71 Z324 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5100 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2348,(R Z5964 u75 75),Z2348,Z2348⟩,⟨Z3515,(R Z6854 u116 116),Z3515,Z3515⟩⟩,⟨⟨Z647,(R Z4696 u117 117),Z647,Z647⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5231 u93 93) u117 117),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2632,Z6248,Z2632,Z2632⟩,⟨Z3719,Z6986,Z3719,Z3719⟩⟩,⟨⟨(R u90 Z895 90),(R Z4833 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1833,(R Z5452 u100 100),Z1833,Z1833⟩,⟨(R u57 Z2937 57),(R Z6544 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨(R Z3895 u76 76),(R (R Z7248 u28 28) u75 75),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4171 u84 84),(R Z7568 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),(R Z4989 u14 14),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2220,(R Z5670 u100 100),Z2220,Z2220⟩,⟨Z3339,(R Z6791 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z418 65),(R Z4482 u100 100),(R Z7744 u28 28),(R u65 Z418 65)⟩,⟨(R Z1392 u75 75),(R (R (R Z5127 u84 84) u100 100) u102 102),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R Z2423 u48 48),Z6028,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3550,(R Z6879 u116 116),Z3550,Z3550⟩⟩,⟨⟨Z705,(R (R Z4743 u14 14) u76 76),Z705,Z705⟩,⟨(R u1 Z1678 1),(R Z5253 u100 100),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2668,Z6316,Z2668,Z2668⟩,⟨Z3763,(R (R Z7051 u75 75) u116 116),Z3763,Z3763⟩⟩,⟨⟨Z943,(R Z4860 u76 76),Z943,Z943⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5515 u93 93),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u121 Z2963 121),Z6644,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4004 u76 76) u100 100),(R (R Z7292 u75 75) u116 116),(R (R Z4004 u76 76) u100 100),(R (R Z4004 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4064 u14 14),(R Z7421 u116 116),(R u1 Z16 1)⟩,⟨(R Z996 u28 28),(R (R Z4913 u14 14) u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u57 Z2086 57),(R Z5551 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),Z6722,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4316 u93 93),Z7602,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1193,(R Z5027 u14 14),Z1193,Z1193⟩,⟨Z2262,(R (R Z5748 u102 102) u117 117),Z2262,Z2262⟩,⟨Z3413,Z6815,Z3413,Z3413⟩⟩,⟨⟨Z509,(R Z4548 u102 102),(R Z7801 u116 116),Z509⟩,⟨(R u62 Z1515 62),(R (R Z5161 u84 84) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u121 Z2541 121),Z6120,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,(R Z6903 u75 75),Z3620,Z3620⟩⟩,⟨⟨Z775,(R (R Z4773 u76 76) u102 102),Z775,Z775⟩,⟨Z1746,Z5305,Z1746,Z1746⟩,⟨(R Z2745 u61 61),(R Z6412 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3835,(R Z7156 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4100 u14 14),(R Z7484 u116 116),(R u65 Z32 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4935 u14 14),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2151,(R (R Z5594 u100 100) u117 117),Z2151,Z2151⟩,⟨(R u62 Z3192 62),(R Z6749 u75 75),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4392 u93 93),(R (R Z7650 u28 28) u116 116),(R (R Z296 u72 72) u102 102)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5067 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2316 u61 61),Z5874,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3447,(R Z6837 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R Z570 u28 28),Z4631,(R Z7849 u116 116),(R Z570 u28 28)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5212,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z6196 u28 28) u75 75),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3668,(R Z6961 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4817 u76 76) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,Z5435,Z1805,Z1805⟩,⟨(R u63 Z2842 63),Z6484,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3875,(R Z7211 u75 75),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4142 u84 84) u100 100),Z7531,(R u65 Z65 65)⟩,⟨Z1114,(R (R Z4971 u14 14) u93 93),Z1114,Z1114⟩,⟨(R Z2187 u122 122),(R Z5648 u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3319,Z6770,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z330 71),(R Z4454 u117 117),Z7708,(R u71 Z330 71)⟩,⟨Z1358,(R (R Z5107 u84 84) u93 93),Z1358,Z1358⟩,⟨(R (R Z2370 u14 14) u48 48),Z5980,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3522,Z6859,Z3522,Z3522⟩⟩,⟨⟨Z679,(R Z4713 u117 117),Z679,Z679⟩,⟨Z1649,Z5237,Z1649,Z1649⟩,⟨Z2651,Z6264,Z2651,Z2651⟩,⟨Z3729,Z7001,Z3729,Z3729⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z4839 u76 76) u100 100),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1840 u40 40),(R Z5477 u117 117),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u57 Z2946 57),(R Z6568 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3966,(R Z7257 u75 75),Z3966,Z3966⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4176 u84 84) u117 117),Z7575,Z141⟩,⟨(R u7 Z1145 7),(R (R Z4994 u14 14) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2236,(R Z5678 u100 100),Z2236,Z2236⟩,⟨Z3353,(R Z6796 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z431 65),(R Z4491 u100 100),(R (R Z7752 u28 28) u116 116),(R u65 Z431 65)⟩,⟨Z1427,(R (R Z5132 u84 84) u100 100),Z1427,Z1427⟩,⟨(R (R Z2453 u103 103) u127 127),Z6044,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3578,(R Z6884 u75 75),Z3578,Z3578⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4749 u14 14) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R (R Z5264 u102 102) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2675,Z6336,Z2675,Z2675⟩,⟨Z3780,Z7075,Z3780,Z3780⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4872 u76 76) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1923 u103 103) u117 117),(R (R (R Z5521 u93 93) u100 100) u102 102),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6664,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4012 u76 76),Z7325,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4071 u14 14),(R Z7445 u28 28),(R u65 Z20 65)⟩,⟨Z1030,(R (R Z4919 u14 14) u84 84),Z1030,Z1030⟩,⟨(R u121 Z2115 121),(R (R Z5562 u93 93) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3079,(R Z6729 u116 116),Z3079,Z3079⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4340,Z7612,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1205 u56 56),(R (R Z5043 u14 14) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2271,Z5777,Z2271,Z2271⟩,⟨Z3422,(R Z6819 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z518,Z4568,Z7814,Z518⟩,⟨Z1556,(R (R Z5168 u84 84) u117 117),Z1556,Z1556⟩,⟨(R Z2556 u117 117),Z6136,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3644,Z6919,Z3644,Z3644⟩⟩,⟨⟨(R Z783 u48 48),(R (R Z4780 u76 76) u117 117),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5420 u93 93) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u62 Z2781 62),Z6428,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3854,(R Z7179 u75 75),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4113 u14 14),Z7497,(R u1 Z36 1)⟩,⟨Z1079,(R (R Z4955 u14 14) u102 102),Z1079,Z1079⟩,⟨Z2162,(R (R Z5604 u102 102) u117 117),Z2162,Z2162⟩,⟨(R u126 Z3198 126),(R Z6753 u75 75),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4404 u93 93),Z7663,(R u7 Z305 7)⟩,⟨(R u121 Z1277 121),(R (R Z5088 u84 84) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2330,Z5906,Z2330,Z2330⟩,⟨Z3472,(R Z6841 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z618,Z4643,Z618,Z618⟩,⟨Z1606,Z5220,Z1606,Z1606⟩,⟨Z2613,(R Z6212 u75 75),Z2613,Z2613⟩,⟨Z3674,Z6973,Z3674,Z3674⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1817 u103 103),Z5441,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6500,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,⟨Z3879,(R (R Z7217 u28 28) u75 75),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4152 u84 84),(R Z7544 u116 116),(R u65 Z69 65)⟩,⟨(R Z1123 u94 94),(R (R Z4977 u14 14) u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2196,(R (R Z5657 u100 100) u102 102),Z2196,Z2196⟩,⟨Z3323,Z6779,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z337 7),Z4464,(R Z7728 u116 116),(R u7 Z337 7)⟩,⟨Z1369,(R (R Z5113 u84 84) u93 93),Z1369,Z1369⟩,⟨(R u126 (R u112 Z2386 112) 126),Z5996,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3528,Z6863,Z3528,Z3528⟩⟩,⟨⟨Z691,(R (R Z4734 u14 14) u76 76),Z691,Z691⟩,⟨(R (R Z1658 u94 94) u128 128),Z5242,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2658,Z6284,Z2658,Z2658⟩,⟨Z3737,(R Z7020 u116 116),Z3737,Z3737⟩⟩,⟨⟨Z919,(R (R Z4844 u76 76) u100 100),Z919,Z919⟩,⟨Z1873,Z5497,Z1873,Z1873⟩,⟨(R u121 Z2955 121),Z6588,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z3979 u76 76) u84 84),(R Z7265 u75 75),(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨Z161,(R Z4200 u93 93),Z7584,Z161⟩,⟨(R u71 Z1158 71),(R (R Z5000 u14 14) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2240 u75 75),(R (R Z5694 u100 100) u117 117),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3372,Z6802,Z3372,Z3372⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4498 u100 100) u117 117),(R (R Z7764 u28 28) u116 116),(R Z462 u14 14)⟩,⟨Z1450,(R (R Z5138 u84 84) u102 102),Z1450,Z1450⟩,⟨(R u112 Z2487 112),Z6060,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3593,Z6888,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4755 u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),Z5272,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2682,Z6352,Z2682,Z2682⟩,⟨Z3789,(R Z7097 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z969,(R (R Z4890 u76 76) u117 117),Z969,Z969⟩,⟨Z1934,(R (R Z5526 u93 93) u100 100),Z1934,Z1934⟩,⟨(R u57 Z3021 57),(R Z6696 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4028 u76 76),Z7367,(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4044 u76 76),Z7400,(R u1 Z7 1)⟩,⟨Z977,(R (R Z4906 u14 14) u84 84),Z977,Z977⟩,⟨(R u7 Z1990 7),(R (R Z5537 u93 93) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),Z6713,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z166,Z4224,(R Z7591 u28 28),Z166⟩,⟨(R u71 Z1169 71),(R (R Z5007 u14 14) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2246,(R Z5711 u102 102),Z2246,Z2246⟩,⟨Z3382,Z6807,Z3382,Z3382⟩⟩,⟨⟨(R u90 Z486 90),(R Z4516 u102 102),(R Z7774 u116 116),(R u90 Z486 90)⟩,⟨Z1464,(R (R Z5146 u84 84) u102 102),Z1464,Z1464⟩,⟨(R u112 (R u104 Z2498 104) 112),Z6092,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3610,Z6893,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4762 u76 76) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1723,Z5283,Z1723,Z1723⟩,⟨Z2729,Z6376,Z2729,Z2729⟩,⟨Z3808,(R Z7133 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4079 u14 14) u102 102),Z7454,(R u65 Z25 65)⟩,⟨Z1046,(R (R Z4926 u14 14) u102 102),Z1046,Z1046⟩,⟨(R u121 Z2125 121),(R (R Z5582 u93 93) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3107,(R Z6738 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R Z269 u14 14),(R Z4356 u117 117),(R Z7628 u116 116),(R Z269 u14 14)⟩,⟨(R u120 Z1217 120),(R Z5058 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2297,Z5823,Z2297,Z2297⟩,⟨Z3430,Z6825,Z3430,Z3430⟩⟩,⟨⟨Z551,Z4602,Z7822,Z551⟩,⟨Z1564,(R (R Z5183 u84 84) u117 117),Z1564,Z1564⟩,⟨Z2582,Z6168,Z2582,Z2582⟩,⟨Z3652,Z6926,Z3652,Z3652⟩⟩,⟨⟨(R (R Z805 u72 72) u76 76),(R Z4803 u76 76),(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨Z1770,(R Z5426 u93 93),Z1770,Z1770⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6452,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3862,(R Z7193 u75 75),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4123 u84 84),(R Z7510 u116 116),(R u1 Z41 1)⟩,⟨Z1098,(R (R Z4962 u14 14) u117 117),Z1098,Z1098⟩,⟨Z2173,(R Z5613 u117 117),Z2173,Z2173⟩,⟨(R u63 Z3231 63),(R Z6758 u75 75),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4416 u93 93),(R Z7683 u116 116),(R u7 Z315 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5094 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2344,Z5950,Z2344,Z2344⟩,⟨Z3505,Z6850,Z3505,Z3505⟩⟩,⟨⟨Z626,Z4687,Z626,Z626⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5226 u93 93),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2623,Z6236,Z2623,Z2623⟩,⟨Z3713,Z6983,Z3713,Z3713⟩⟩,⟨⟨Z868,(R Z4829 u76 76),Z868,Z868⟩,⟨Z1827,(R Z5448 u100 100),Z1827,Z1827⟩,⟨(R u57 Z2933 57),(R Z6528 u116 116),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3884,(R (R Z7238 u28 28) u75 75),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4167 u84 84),Z7563,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1129,(R Z4983 u14 14),Z1129,Z1129⟩,⟨Z2212,(R Z5666 u100 100),Z2212,Z2212⟩,⟨Z3331,Z6785,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z389 1),(R Z4475 u100 100),(R Z7738 u28 28),(R u1 Z389 1)⟩,⟨Z1389,(R Z5121 u84 84),Z1389,Z1389⟩,⟨(R u63 Z2415 63),Z6020,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3546,Z6871,Z3546,Z3546⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4740 u14 14) u76 76) u102 102),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1674 1),(R Z5249 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2663 u116 116),Z6304,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3752,(R (R Z7043 u28 28) u75 75),Z3752,Z3752⟩⟩,⟨⟨Z940,(R (R (R Z4855 u76 76) u102 102) u117 117),Z940,Z940⟩,⟨Z1893,(R Z5511 u93 93),Z1893,Z1893⟩,⟨(R u121 Z2960 121),Z6620,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z3996 u76 76) u93 93),(R Z7275 u75 75),(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4055 u14 14),(R Z7413 u28 28),(R u1 Z13 1)⟩,⟨Z986,(R (R (R Z4910 u14 14) u84 84) u102 102),Z986,Z986⟩,⟨(R u7 Z1996 7),(R Z5546 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3047 121),Z6718,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),Z4247,(R Z7596 u28 28),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1175 71),(R Z5013 u14 14),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2256,(R Z5738 u102 102),Z2256,Z2256⟩,⟨Z3388,Z6811,Z3388,Z3388⟩⟩,⟨⟨Z499,(R Z4535 u102 102),(R Z7794 u116 116),Z499⟩,⟨(R Z1473 u61 61),(R Z5155 u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u57 Z2512 57),Z6108,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3615,Z6898,Z3615,Z3615⟩⟩,⟨⟨(R Z754 u75 75),(R (R Z4770 u76 76) u93 93),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1731,Z5298,Z1731,Z1731⟩,⟨(R Z2740 u61 61),Z6400,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3825,Z7148,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4087 u14 14),(R Z7466 u116 116),(R u65 Z29 65)⟩,⟨(R Z1072 u117 117),(R Z4931 u14 14),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2138,(R Z5590 u100 100),Z2138,Z2138⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z6745,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z290,(R (R Z4374 u93 93) u100 100),Z7639,Z290⟩,⟨(R u57 Z1248 57),(R Z5063 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2308,Z5855,Z2308,Z2308⟩,⟨Z3443,Z6830,Z3443,Z3443⟩⟩,⟨⟨Z559,Z4616,(R Z7832 u116 116),Z559⟩,⟨Z1585,Z5209,Z1585,Z1585⟩,⟨Z2596,(R Z6184 u75 75),Z2596,Z2596⟩,⟨Z3663,Z6955,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4814 u76 76) u93 93) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1789,(R Z5432 u102 102),Z1789,Z1789⟩,⟨Z2837,Z6468,Z2837,Z2837⟩,⟨Z3868,(R Z7202 u75 75),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4136 u84 84) u93 93),(R Z7520 u116 116),(R u65 Z62 65)⟩,⟨Z1103,(R (R (R Z4968 u14 14) u93 93) u102 102),Z1103,Z1103⟩,⟨(R Z2183 u122 122),(R Z5639 u117 117),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6763 u75 75),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4447,(R Z7693 u28 28),(R u71 Z325 71)⟩,⟨Z1341,(R (R Z5102 u84 84) u93 93),Z1341,Z1341⟩,⟨(R u62 Z2354 62),Z5968,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3517,Z6855,Z3517,Z3517⟩⟩,⟨⟨(R Z649 u93 93),Z4702,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1637,(R Z5233 u93 93),Z1637,Z1637⟩,⟨Z2633,Z6252,Z2633,Z2633⟩,⟨Z3722,Z6988,Z3722,Z3722⟩⟩,⟨⟨Z897,(R (R Z4834 u76 76) u117 117),Z897,Z897⟩,⟨Z1834,(R Z5458 u102 102),Z1834,Z1834⟩,⟨(R u57 Z2940 57),(R Z6548 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z3898 u14 14),(R (R Z7249 u28 28) u75 75),(R Z3898 u14 14),(R Z3898 u14 14)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4172 u84 84),Z7569,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z4991 u14 14) u100 100) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2223,(R Z5674 u100 100),Z2223,Z2223⟩,⟨Z3341,Z6793,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z421 65),(R Z4484 u100 100),(R (R Z7746 u28 28) u116 116),(R u65 Z421 65)⟩,⟨(R Z1393 u75 75),(R (R Z5128 u84 84) u100 100),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u112 Z2428 112),Z6032,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3572,Z6880,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4745 u14 14) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),(R (R Z5254 u100 100) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2669,Z6320,Z2669,Z2669⟩,⟨Z3775,Z7069,Z3775,Z3775⟩⟩,⟨⟨Z954,(R (R Z4864 u76 76) u117 117),Z954,Z954⟩,⟨(R (R (R Z1920 u102 102) u103 103) u117 117),(R Z5516 u93 93),(R (R (R Z1920 u102 102) u103 103) u117 117),(R (R (R Z1920 u102 102) u103 103) u117 117)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6648 u116 116),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨(R (R Z4006 u76 76) u102 102),Z7320,(R (R Z4006 u76 76) u102 102),(R (R Z4006 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4067 u14 14) u93 93),Z7437,(R u1 Z17 1)⟩,⟨Z1023,(R (R Z4915 u14 14) u84 84),Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R (R Z5555 u93 93) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3060 121),Z6723,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4319,Z7605,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1194,(R Z5030 u14 14),Z1194,Z1194⟩,⟨(R Z2264 u48 48),(R Z5757 u117 117),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3415,(R Z6816 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z514,Z4554,(R Z7806 u116 116),Z514⟩,⟨Z1553,(R Z5163 u84 84),Z1553,Z1553⟩,⟨(R u121 Z2542 121),Z6124,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,(R Z6904 u75 75),Z3633,Z3633⟩⟩,⟨⟨(R Z779 u14 14),(R Z4774 u76 76),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1758,(R Z5308 u117 117),Z1758,Z1758⟩,⟨Z2772,Z6416,Z2772,Z2772⟩,⟨Z3837,(R Z7168 u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4103 u14 14),Z7490,(R u65 Z33 65)⟩,⟨Z1076,(R (R Z4952 u14 14) u93 93),Z1076,Z1076⟩,⟨Z2157,(R Z5596 u100 100),Z2157,Z2157⟩,⟨(R u62 Z3193 62),(R Z6750 u75 75),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4399 u93 93),Z7652,(R (R Z297 u72 72) u102 102)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5068 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2320 u61 61),(R Z5886 u75 75),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3469,Z6838,Z3469,Z3469⟩⟩,⟨⟨(R Z572 u28 28),Z4632,(R Z7851 u116 116),(R Z572 u28 28)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5214,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6200 u75 75),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3670,Z6965,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4818 u76 76) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5437,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2848 u56 56),(R Z6488 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3876,(R (R Z7213 u75 75) u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4144 u84 84) u100 100),Z7535,(R u65 Z66 65)⟩,⟨Z1115,(R (R Z4973 u14 14) u93 93),Z1115,Z1115⟩,⟨(R Z2188 u122 122),(R (R Z5653 u100 100) u102 102),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3320,Z6772,Z3320,Z3320⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z4455 u117 117),(R Z7710 u116 116),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1361,(R (R Z5109 u84 84) u93 93),Z1361,Z1361⟩,⟨(R u126 (R u112 Z2377 112) 126),Z5984,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3524,Z6860,Z3524,Z3524⟩⟩,⟨⟨Z680,(R Z4715 u117 117),Z680,Z680⟩,⟨(R (R Z1654 u94 94) u128 128),Z5238,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2652,Z6268,Z2652,Z2652⟩,⟨Z3732,(R Z7007 u116 116),Z3732,Z3732⟩⟩,⟨⟨(R u90 Z910 90),(R (R Z4840 u76 76) u100 100),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1842,Z5482,Z1842,Z1842⟩,⟨(R u57 Z2947 57),Z6572,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z3974 u14 14) u76 76),(R Z7258 u75 75),(R (R Z3974 u14 14) u76 76),(R (R Z3974 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨Z158,(R Z4183 u84 84),Z7577,Z158⟩,⟨(R u7 Z1146 7),(R (R Z4996 u14 14) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2237 u75 75),(R (R Z5683 u100 100) u117 117),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3355,Z6797,Z3355,Z3355⟩⟩,⟨⟨(R Z436 u75 75),(R Z4494 u100 100),(R Z7753 u28 28),(R Z436 u75 75)⟩,⟨(R u90 Z1433 90),(R (R Z5133 u84 84) u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u112 (R u104 Z2482 104) 112),Z6048,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,⟨Z3579,Z6885,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4751 u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),(R Z5266 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2676,Z6340,Z2676,Z2676⟩,⟨Z3782,Z7078,Z3782,Z3782⟩⟩,⟨⟨(R Z966 u84 84),(R Z4874 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1929,(R (R Z5522 u93 93) u100 100),Z1929,Z1929⟩,⟨Z3018,(R Z6668 u116 116),Z3018,Z3018⟩,⟨(R Z4014 u76 76),Z7326,(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4074 u14 14) u100 100),(R Z7446 u28 28),(R u65 Z21 65)⟩,⟨Z1032,(R Z4922 u14 14),Z1032,Z1032⟩,⟨(R u121 Z2117 121),(R (R Z5573 u93 93) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3092 u64 64),(R Z6731 u75 75),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4348,Z7614,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1206 u56 56),(R Z5045 u14 14),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u112 Z2274 112),(R Z5784 u117 117),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3424,Z6820,Z3424,Z3424⟩⟩,⟨⟨Z519,Z4571,(R Z7815 u116 116),Z519⟩,⟨(R u63 Z1557 63),(R Z5170 u84 84),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2560,Z6144,Z2560,Z2560⟩,⟨Z3645,Z6920,Z3645,Z3645⟩⟩,⟨⟨Z787,(R Z4782 u76 76),Z787,Z787⟩,⟨(R Z1762 u100 100),(R Z5421 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u62 Z2789 62),Z6436,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3858,(R Z7185 u75 75),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4115 u14 14),Z7498,(R u1 Z37 1)⟩,⟨Z1080,(R Z4956 u14 14),Z1080,Z1080⟩,⟨Z2164,(R Z5606 u102 102),Z2164,Z2164⟩,⟨(R u126 Z3207 126),(R (R Z6754 u28 28) u75 75),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4406 u93 93) u117 117),(R Z7665 u116 116),(R u7 Z306 7)⟩,⟨(R u90 Z1316 90),(R Z5089 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2332,Z5910,Z2332,Z2332⟩,⟨Z3489,(R Z6844 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z620 u14 14),Z4644,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1608,(R Z5222 u93 93),Z1608,Z1608⟩,⟨Z2617,(R Z6220 u75 75),Z2617,Z2617⟩,⟨Z3677,Z6974,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4824 u76 76) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,(R (R Z5443 u100 100) u102 102),Z1820,Z1820⟩,⟨(R u120 Z2908 120),Z6508,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3880,(R Z7223 u75 75),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4154 u84 84),Z7549,(R u65 Z70 65)⟩,⟨(R Z1124 u94 94),(R (R Z4979 u14 14) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2198,(R (R Z5658 u100 100) u102 102),Z2198,Z2198⟩,⟨Z3324,Z6780,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4470 u100 100) u102 102),(R Z7732 u116 116),(R u7 Z339 7)⟩,⟨Z1372,(R (R Z5115 u84 84) u100 100),Z1372,Z1372⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6000,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3530,Z6865,Z3530,Z3530⟩⟩,⟨⟨Z693,(R (R Z4736 u14 14) u76 76),Z693,Z693⟩,⟨Z1659,(R Z5243 u117 117),Z1659,Z1659⟩,⟨Z2659,(R Z6288 u116 116),Z2659,Z2659⟩,⟨Z3738,(R Z7032 u116 116),Z3738,Z3738⟩⟩,⟨⟨Z922,(R (R (R Z4845 u76 76) u100 100) u117 117),Z922,Z922⟩,⟨Z1876,(R Z5499 u117 117),Z1876,Z1876⟩,⟨(R u121 Z2956 121),Z6592,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z3980 u76 76) u84 84),(R Z7268 u75 75),(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨Z162,(R Z4206 u100 100),(R Z7586 u116 116),Z162⟩,⟨(R u71 Z1161 71),(R (R Z5002 u14 14) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2241 u75 75),(R Z5696 u100 100),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3373,Z6803,Z3373,Z3373⟩⟩,⟨⟨(R u90 Z472 90),(R Z4506 u100 100),(R (R Z7766 u28 28) u116 116),(R u90 Z472 90)⟩,⟨Z1455,(R (R Z5139 u84 84) u102 102),Z1455,Z1455⟩,⟨(R u112 (R u104 Z2489 104) 112),(R Z6064 u28 28),(R u112 (R u104 Z2489 104) 112),(R u112 (R u104 Z2489 104) 112)⟩,⟨Z3594,Z6889,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),(R Z5273 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2686,Z6356,Z2686,Z2686⟩,⟨Z3801,Z7103,Z3801,Z3801⟩⟩,⟨⟨Z971,(R Z4892 u76 76),Z971,Z971⟩,⟨Z1942,(R (R Z5527 u93 93) u100 100),Z1942,Z1942⟩,⟨(R u57 Z3022 57),Z6700,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4030 u76 76),Z7373,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43203 ok43203)
