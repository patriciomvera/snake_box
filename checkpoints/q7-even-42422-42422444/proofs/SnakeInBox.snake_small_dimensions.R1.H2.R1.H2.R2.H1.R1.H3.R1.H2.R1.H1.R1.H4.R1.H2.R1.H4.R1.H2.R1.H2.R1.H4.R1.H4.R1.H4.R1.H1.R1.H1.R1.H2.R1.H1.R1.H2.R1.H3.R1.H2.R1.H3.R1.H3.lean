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
private def s13618 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 855785095410728998) (lf 155653) (lf 155653)) (lf 16711622839) (lf 3293467) (lf 105558754033728)) (node (lf 1400971) (lf 117661100425350) (lf 3187075) (lf 828752500516749320)) (node (lf 2214846491) (lf 1892579) (lf 100060390408216) (lf 765688908372852748)) (node (lf 783720904639398026) (lf 991349) (lf 1116987273641295912) (lf 828753601236353050))) (node (node (node (lf 1597587) (lf 792726998811541546) (lf 1597587) (lf 1597587)) (lf 4228341791) (lf 3178801) (lf 1117018059967332428)) (node (lf 1433759) (lf 42336231399437) (lf 4832034827) (lf 7305676339897124077576)) (node (lf 1297071879269629968) (lf 61029942616103) (lf 1117010363385823256) (lf 909808493555613716)) (node (lf 4228259887) (lf 1693419988264583272) (lf 819749695282135084) (lf 792723697592205344))) (node (node (node (lf 13221568645) (lf 8781560002974881234992) (lf 13221568645) (lf 13221568645)) (lf 12953518256) (lf 3408193) (lf 7231790284410349322248)) (node (lf 7748434236364146507923) (lf 48934106488855) (lf 100064886734902) (lf 855758701897170952)) (node (lf 15369281699) (lf 66527500754985) (lf 12214435894) (lf 6125012669280108625942)) (node (lf 35737416605737) (lf 3350935) (lf 963870381587251254) (lf 111057654333472))) (node (node (node (lf 79790579942186610048679940) (lf 891817186803892286) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 55531042086981) (lf 3514795) (lf 6125012661583527231496)) (node (lf 48929945346069) (lf 48933972287513) (lf 1117019160754192486) (lf 74773770780680)) (node (lf 8486322024707295297670) (lf 1648378493358686254) (lf 622664) (lf 792716003695263766)) (node (lf 12416606373) (lf 3211535) (lf 1026920777310224438) (lf 855785095276511268)))) (node (node (node (node (lf 1106053) (lf 101166210547750) (lf 1106053) (lf 1106053)) (lf 34638576050203) (lf 3227941) (lf 8486529200181396406336)) (node (lf 9887797105876965343236) (lf 48933166964805) (lf 3416479) (lf 738665112659066888)) (node (lf 2080595991) (lf 1859747) (lf 105558753935384) (lf 909828289194442764)) (node (lf 26941055131661) (lf 8121147447) (lf 1026926274868150312) (lf 747682206847385626))) (node (node (node (lf 872488965) (lf 7453376411968333201450) (lf 872488965) (lf 872488965)) (lf 105565935550638) (lf 3359031) (lf 9150621013826612281444)) (node (lf 3288473613) (lf 7449862223) (lf 11543863340) (lf 7453277314084833198088)) (node (lf 2886000675) (lf 127008828350631) (lf 622632) (lf 7453232284685629177876)) (node (lf 4228243495) (lf 16712122552) (lf 1026915279751823404) (lf 909818389160312864))) (node (node (node (lf 11074183301) (lf 104465953521726) (lf 11074183301) (lf 11074183301)) (lf 13356277955) (lf 3162439) (lf 5682272789415183171592)) (node (lf 10000416900) (lf 118211594469526) (lf 105562444922938) (lf 882780299661443080)) (node (lf 1026915284114751620) (lf 57731139051561) (lf 589882) (lf 855766396733489174)) (node (lf 11215908654132681310224) (lf 3383707) (lf 864791188845625398) (lf 828753601907441700))) (node (node (node (lf 79791760605869320014209030) (lf 104460584681534) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 125357547602052) (lf 3285391) (lf 7305604282303086018568)) (node (lf 18143619751945) (lf 52232909905947) (lf 12885426200) (lf 6272568601973985820684)) (node (lf 26940786663433) (lf 1949872) (lf 15435874376) (lf 7453340372176197894166)) (node (lf 12349489300) (lf 3178773) (lf 963875879145439290) (lf 855774095059959844)))) (node (node (node (node (lf 1597573) (lf 7453340380972290916390) (lf 1597573) (lf 1597573)) (lf 4362575931) (lf 3260711) (lf 1117010363385823304)) (node (lf 139275) (lf 48933166964745) (lf 3539325) (lf 7010510420318724866056)) (node (lf 6375596055) (lf 107598678076773038304280612) (lf 117653516124184) (lf 7453376395475658784780)) (node (lf 97318390292645) (lf 16712130791) (lf 125351037042728) (lf 7453340374375221149722))) (node (node (node (lf 1409392645) (lf 909828291610361904) (lf 1409392645) (lf 1409392645)) (lf 105015575691422) (lf 3359035) (lf 6051162634893771505672)) (node (lf 1204243) (lf 14430134467) (lf 15301959780) (lf 882806691161735176)) (node (lf 15235063971) (lf 1071983720075411622) (lf 11543199788) (lf 909828289731313684)) (node (lf 16040468655) (lf 208914994790460) (lf 94564040409132) (lf 909831583300042784))) (node (node (node (lf 188423) (lf 108863999901766) (lf 188423) (lf 188423)) (lf 13624729795) (lf 3342663) (lf 6272568599774962565128)) (node (lf 84023517546408279781031942) (lf 1108003719927611542) (lf 105562445135936) (lf 891787499318853640)) (node (lf 88858040197222780681601030) (lf 15973761226) (lf 15301640250) (lf 6493992586751244533782)) (node (lf 105564995961004) (lf 3260681) (lf 8412580088802280210486) (lf 747687705076613156))) (node (node (node (lf 1122438) (lf 107758448476228) (lf 1122438) (lf 1122438)) (lf 56630151028807) (lf 3424627) (lf 747672307484590088)) (node (lf 50031738740763) (lf 6376087639) (lf 15301640216) (lf 7010456379322219577356)) (node (lf 57727649128485) (lf 13651122103079349665842) (lf 14362001492) (lf 8781559988681230073878)) (node (lf 34638307581975) (lf 3211543) (lf 117653516124218) (lf 90166933520420)))) (node (node (node (node (lf 1204363) (lf 909818390100131878) (lf 1204363) (lf 1204363)) (lf 35738356244535) (lf 3244331) (lf 136347495596108)) (node (lf 81605370723245044590002182) (lf 57729259970569) (lf 3441023) (lf 747672311242735624)) (node (lf 104464276209814) (lf 125909249589412) (lf 6040420376) (lf 675621310113693716)) (node (lf 95119165653132) (lf 16577781943) (lf 1035953265466703912) (lf 909811793433018394))) (node (node (node (lf 4630814725) (lf 882802289893998640) (lf 4630814725) (lf 4630814725)) (lf 1441187619047702560) (lf 3211583) (lf 7305541231908302716936)) (node (lf 10134659219) (lf 12544308436063486623764) (lf 9328721960) (lf 101164197412872)) (node (lf 1351717) (lf 66527500755045) (lf 136350985551916) (lf 891794095985967124)) (node (lf 16040452263) (lf 3195139) (lf 9150611975841031946284) (lf 108857557303328))) (node (node (node (lf 1237127) (lf 7453367415764194721854) (lf 1237127) (lf 1237127)) (lf 46734412128323) (lf 3277145) (lf 7305586267904576503816)) (node (lf 963870385950048390) (lf 66526426882121) (lf 126453166161992) (lf 909801898499457032)) (node (lf 819750800901554310) (lf 7315693645) (lf 12885590080) (lf 7453232285785140805654)) (node (lf 1466531) (lf 3195149) (lf 963870381587365942) (lf 765702103586127908))) (node (node (node (lf 352267) (lf 108858631241798) (lf 352267) (lf 352267)) (lf 56630687883331) (lf 3424633) (lf 74772696530952)) (node (lf 85232590957989897410068490) (lf 6913040483) (lf 4832165912) (lf 738667310608580620)) (node (lf 10994466657705893576714) (lf 1859795) (lf 15301640282) (lf 7010501423015074758682)) (node (lf 105015777091735) (lf 3162395) (lf 105558217130048) (lf 828759099599880230))))) (node (node (node (node (node (lf 286725) (lf 882806693175001126) (lf 286725) (lf 286725)) (lf 136902151184567) (lf 3211553) (lf 105559156686912)) (node (lf 1663115) (lf 126457193447558) (lf 3219847) (lf 7453223270889304653832)) (node (lf 2214846487) (lf 15504007363) (lf 105557411708952) (lf 7453277316283856453644)) (node (lf 1417261) (lf 958565) (lf 100059450884136) (lf 7010510430214329516058))) (node (node (node (lf 1597603) (lf 855785095679164458) (lf 1597603) (lf 1597603)) (lf 96111964126363120197550110) (lf 3211569) (lf 1117010363385823316)) (node (lf 95668115947654) (lf 5302214727) (lf 9328721944) (lf 7453250292487068925960)) (node (lf 10625612834976808763408) (lf 57731273252903) (lf 126450683035672) (lf 81369766297620)) (node (lf 3154468903) (lf 1693419988264583256) (lf 8412535047308448284716) (lf 909817289648668704))) (node (node (node (lf 10000375941) (lf 96764003287088) (lf 10000375941) (lf 10000375941)) (lf 1597507) (lf 3440961) (lf 7305577260705321746440)) (node (lf 1220629) (lf 52232641372183) (lf 100064886997046) (lf 855758702299824136)) (node (lf 11611185285) (lf 57731273269289) (lf 125356540198966) (lf 7010456384819777716246)) (node (lf 35737416572945) (lf 3449251) (lf 1026920777309962294) (lf 1071967769371164704))) (node (node (node (lf 79791760533807327459983364) (lf 909831584239665214) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15302435010) (lf 3391845) (lf 6272586614173472079880)) (node (lf 18143619768329) (lf 66526426865689) (lf 327704) (lf 7453151215494289850380)) (node (lf 26940786663461) (lf 1958119) (lf 688200) (lf 855785094336987158)) (node (lf 12416606357) (lf 3244303) (lf 105557948629050) (lf 909828290805055524)))) (node (node (node (node (lf 1138821) (lf 101166210596902) (lf 1138821) (lf 1138821)) (lf 32439015923739) (lf 3162407) (lf 125351037075528)) (node (lf 9887797121270128132100) (lf 57729259987013) (lf 3441021) (lf 6272640657369000624136)) (node (lf 4228112411) (lf 1876069) (lf 963875879145439256) (lf 7453340366678639755276)) (node (lf 33538124898341) (lf 974951) (lf 5100863528) (lf 7453250302382673575962))) (node (node (node (lf 1409359877) (lf 909820589123387434) (lf 1409359877) (lf 1409359877)) (lf 105565935550622) (lf 3408183) (lf 909820591069544490)) (node (lf 2214731785) (lf 5839167571) (lf 1138746) (lf 792708307113869320)) (node (lf 11208532131) (lf 135805189808295) (lf 737320) (lf 7453250299084138692628)) (node (lf 11879702699) (lf 16712122552) (lf 864785691287486508) (lf 909820588183601184))) (node (node (node (lf 13221666949) (lf 891820490707484740) (lf 13221666949) (lf 13221666949)) (lf 13624713411) (lf 3211591) (lf 675614713043927048)) (node (lf 1237015) (lf 135254360342678) (lf 9328869434) (lf 882780300064096264)) (node (lf 1368103) (lf 66527500509225) (lf 622650) (lf 909809593067241494)) (node (lf 106114751783085) (lf 3178761) (lf 864791189114060854) (lf 7453232293481722200100))) (node (node (node (lf 9195012228) (lf 104460584730686) (lf 9195012228) (lf 9195012228)) (lf 125357547602052) (lf 3342703) (lf 7453178234893030866952)) (node (lf 48930482233365) (lf 52232909840411) (lf 589848) (lf 6493929530858903093260)) (node (lf 57727649128487) (lf 974947) (lf 16643981384) (lf 855766398881218582)) (node (lf 11946721428) (lf 3195157) (lf 1026926274868150330) (lf 855774096133701668)))) (node (node (node (node (lf 1138823) (lf 855775194974240806) (lf 1138823) (lf 1138823)) (lf 4094124077) (lf 3309863) (lf 1035953265466703944)) (node (lf 253969) (lf 57729259986953) (lf 3359103) (lf 7305658325498614562824)) (node (lf 6375858207) (lf 107598678076773038304034852) (lf 125351037042712) (lf 909804096851623948)) (node (lf 97318390243469) (lf 16712130775) (lf 126450682888232) (lf 855768597904474138))) (node (node (node (lf 2483134469) (lf 101166881767472) (lf 2483134469) (lf 2483134469)) (lf 1581121) (lf 3391803) (lf 6272523563778688778248)) (node (lf 1543675923) (lf 14430134419) (lf 16643981319) (lf 891813890416492552)) (node (lf 11476983971) (lf 1108012517094375590) (lf 105564659515436) (lf 7453340371076686266388)) (node (lf 11745452199) (lf 210014640652350) (lf 1035922479140929580) (lf 909834881834975264))) (node (node (node (lf 319495) (lf 111063023157322) (lf 319495) (lf 319495)) (lf 14161600707) (lf 3260747) (lf 6493929528659879837704)) (node (lf 118209782145171) (lf 48934106603593) (lf 1026926277485690944) (lf 891787499989942280)) (node (lf 88859811084653856798556166) (lf 15973761194) (lf 16643981370) (lf 7453223278585886048278)) (node (lf 1466419) (lf 3293449) (lf 8486367065097252634678) (lf 7010528450110397169700))) (node (node (node (lf 1138699) (lf 107759119564868) (lf 1138699) (lf 1138699)) (lf 56630687899719) (lf 3252619) (lf 792708304429383688)) (node (lf 10404224882845061103626) (lf 6376087631) (lf 16643981336) (lf 7453178237092054122508)) (node (lf 57727112224777) (lf 2023651) (lf 737364) (lf 82470352125974)) (node (lf 11437512784544503578662) (lf 3227927) (lf 125351037042746) (lf 7010528451209908797478)))) (node (node (node (node (lf 1335435) (lf 909818391173873702) (lf 1335435) (lf 1335435)) (lf 4362592315) (lf 3260715) (lf 1117010363385823308)) (node (lf 1302667) (lf 57730333745161) (lf 3539327) (lf 747672311913824264)) (node (lf 10625612834976808763408) (lf 15369535652) (lf 117653516222488) (lf 7453160227091591118868)) (node (lf 96768634421388) (lf 16577650871) (lf 1117018059967332392) (lf 909811794104107034))) (node (node (node (lf 9463472261) (lf 7453376415266868084784) (lf 9463472261) (lf 9463472261)) (lf 106115691389105) (lf 3277119) (lf 7453115184498247565320)) (node (lf 10403094675) (lf 1761367) (lf 125353654517800) (lf 7231979435594699227144)) (node (lf 55528357437477) (lf 57731273498697) (lf 12214288438) (lf 909808494495481876)) (node (lf 16040583343) (lf 3285391) (lf 100060390441014) (lf 108858631045152))) (node (node (node (lf 1368199) (lf 882809986475393086) (lf 1368199) (lf 1368199)) (lf 46734412161093) (lf 3342681) (lf 7453160220494521352200)) (node (lf 963870386419851398) (lf 48934106505241) (lf 136348770959432) (lf 8781559980984648679432)) (node (lf 1035923583015338118) (lf 7315693613) (lf 12885639232) (lf 6494019608349008805910)) (node (lf 1466515) (lf 3260685) (lf 1026920777310076982) (lf 7453277329477995986980))) (node (node (node (lf 614411) (lf 111056983359562) (lf 614411) (lf 614411)) (lf 98530627489893313900199942) (lf 3449251) (lf 6125057697579801018376)) (node (lf 10403070090) (lf 15504023779) (lf 94562832187416) (lf 828753600296828940)) (node (lf 10994520702001000833034) (lf 1859763) (lf 126459138850916) (lf 7453223280784909303834)) (node (lf 9076626847213796245654) (lf 3195163) (lf 105558754000960) (lf 7453277330577507614758))))) (node (node (node (node (node (lf 286739) (lf 891813892429758502) (lf 286739) (lf 286739)) (lf 16711688377) (lf 3244321) (lf 1035933474257207360)) (node (lf 1155085) (lf 126458200121478) (lf 3375485) (lf 738665111585325064)) (node (lf 4228128799) (lf 15504007331) (lf 4832313368) (lf 792710506137124876)) (node (lf 26941055131685) (lf 958549) (lf 864791188308672552) (lf 7305658335394219212826))) (node (node (node (lf 7158066364012550996100) (lf 909828291207708714) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 106115691372703) (lf 3244337) (lf 1117018059967332436)) (node (lf 1140957193) (lf 6375989323) (lf 117656804573208) (lf 765686709752250376)) (node (lf 2617548835) (lf 61029808365607) (lf 11543085096) (lf 7453223277486374420500)) (node (lf 4228243499) (lf 1693419988130267224) (lf 94562832302124) (lf 792724797103849504))) (node (node (node (lf 11074117765) (lf 909831590682116158) (lf 11074117765) (lf 11074117765)) (lf 4765294659) (lf 3522881) (lf 7453151213295266594824)) (node (lf 1243006692703223812) (lf 118211661586583) (lf 1026920779927552054) (lf 7305793433487435923464)) (node (lf 15369347237) (lf 66527500738633) (lf 136351656640566) (lf 7453178242589612261398)) (node (lf 91880723694654925561987088) (lf 3514795) (lf 1035927976698921014) (lf 6980042784))) (node (node (node (lf 79791760605864921497911300) (lf 909831584642318398) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 13222035588) (lf 3424613) (lf 6493947543058389352456)) (node (lf 48930482233367) (lf 66526426767385) (lf 11543085080) (lf 5682272791614206427148)) (node (lf 22542605918217) (lf 1958063) (lf 14362001480) (lf 909828289865531414)) (node (lf 12416491669) (lf 3293455) (lf 105558217064506) (lf 101166076461092)))) (node (node (node (node (lf 1204357) (lf 101166210678822) (lf 1204357) (lf 1204357)) (lf 11584834534455804051498) (lf 3211559) (lf 117653516222536)) (node (lf 94567463469188) (lf 40136939708425) (lf 3473789) (lf 6494001586253917896712)) (node (lf 6375596059) (lf 57731139018789) (lf 5100863512) (lf 855760901994168332)) (node (lf 24741897609229) (lf 974903) (lf 5637734440) (lf 7453277323980437848090))) (node (node (node (lf 2483101701) (lf 909820590197129258) (lf 2483101701) (lf 2483101701)) (lf 105565935485086) (lf 3424567) (lf 5534653800828964536328)) (node (lf 3288473609) (lf 6107603027) (lf 1105992) (lf 792708308187611144)) (node (lf 11476967587) (lf 1108016365720846534) (lf 15301640232) (lf 7453277320681902964756)) (node (lf 11879702695) (lf 958573) (lf 94563100852268) (lf 909823886718533664))) (node (node (node (lf 13221798021) (lf 909834889216999492) (lf 13221798021) (lf 13221798021)) (lf 14161584323) (lf 3227975) (lf 6051207670890045292552)) (node (lf 84022336846697872777953286) (lf 1108003719927611542) (lf 125353654517818) (lf 882780300735184904)) (node (lf 30239321546787) (lf 16040681643) (lf 688186) (lf 82469277925398)) (node (lf 12953460911) (lf 3211529) (lf 864791189650931766) (lf 747687704002871332))) (node (node (node (lf 9195012228) (lf 891820484265033796) (lf 9195012228) (lf 9195012228)) (lf 15302434948) (lf 3482023) (lf 693629115714191368)) (node (lf 48929945329673) (lf 1558297154224275530) (lf 622616) (lf 7453160222693544607756)) (node (lf 57727112241161) (lf 811091) (lf 688204) (lf 909809594409762838)) (node (lf 12349374612) (lf 3227925) (lf 1035933474257109050) (lf 7453376408669798318116)))) (node (node (node (node (lf 1204359) (lf 855775195645329446) (lf 1204359) (lf 1204359)) (lf 4362575917) (lf 3162411) (lf 1117018059967332424)) (node (lf 385041) (lf 57730333745221) (lf 3383707) (lf 7453232278088559411208)) (node (lf 12819095707) (lf 15369781444) (lf 126450682888216) (lf 909804097522712588)) (node (lf 96768634470564) (lf 16712130743) (lf 136347495497768) (lf 882790195266093082))) (node (node (node (lf 4630618117) (lf 7453340386469849055280) (lf 4630618117) (lf 4630618117)) (lf 35738356162593) (lf 3440955) (lf 6493884492663606050824)) (node (lf 1812111379) (lf 48933972254741) (lf 16644137080) (lf 909828288926007304)) (node (lf 12013854883) (lf 1108016365720617126) (lf 11543314476) (lf 7305793440084505690132)) (node (lf 12819226795) (lf 210014640521278) (lf 1116987273641558060) (lf 107758045659168))) (node (node (node (lf 581639) (lf 111063023288394) (lf 581639) (lf 581639)) (lf 15235342531) (lf 3391829) (lf 7010438362724686807048)) (node (lf 118209782210711) (lf 66526426882133) (lf 1035933476740448320) (lf 909801897425715208)) (node (lf 88859811120685952352403462) (lf 15973564586) (lf 12885491776) (lf 738672808166719510)) (node (lf 3959873587) (lf 3326217) (lf 9150449851752004452406) (lf 7453250307880231714852))) (node (node (node (lf 106507) (lf 108857960104006) (lf 106507) (lf 106507)) (lf 47834057990211) (lf 3375481) (lf 855758700152094728)) (node (lf 10404368998033136959498) (lf 6376087583) (lf 3892641816) (lf 909804095509102604)) (node (lf 57727649128457) (lf 2023635) (lf 15301640276) (lf 909811792090497050)) (node (lf 11437512784544503578646) (lf 3277079) (lf 125351037075514) (lf 7453250308979743342630)))) (node (node (node (node (lf 1597579) (lf 91266445148198) (lf 1597579) (lf 1597579)) (lf 4362592311) (lf 3309867) (lf 125351037190220)) (node (lf 1433739) (lf 99739700883462732043010058) (lf 1105944) (lf 6494019600652427411464)) (node (lf 1297054836638023696) (lf 1892455) (lf 6040485912) (lf 675621313871790100)) (node (lf 3288719403) (lf 1117028512710705334) (lf 1117019159478976552) (lf 8781559990880253329434))) (node (node (node (lf 10000343173) (lf 909823887658270768) (lf 10000343173) (lf 10000343173)) (lf 12953567416) (lf 3350935) (lf 5534689829625983565832)) (node (lf 12013707411) (lf 52232775721031) (lf 126453166161960) (lf 7305766411889671651336)) (node (lf 10773096719422698307588) (lf 57731273498665) (lf 105565330604086) (lf 81370840498196)) (node (lf 1450033) (lf 3293443) (lf 100060658876470) (lf 111056580591648))) (node (node (node (lf 1630343) (lf 7453376422963449479230) (lf 1630343) (lf 1630343)) (lf 55530505183301) (lf 3391835) (lf 675614716802023432)) (node (lf 18143619768341) (lf 66526426882073) (lf 1035953267949748324) (lf 74773099642888)) (node (lf 1035927981061849222) (lf 7315497005) (lf 125357211287616) (lf 7453250300183650320406)) (node (lf 12282388643) (lf 3293453) (lf 1026920777310109750) (lf 792723700276658212))) (node (node (node (lf 1155211) (lf 1071967769371279434) (lf 1155211) (lf 1155211)) (lf 98531217785703672605851654) (lf 3506553) (lf 6272631650169745866760)) (node (lf 86871821664394) (lf 1876195) (lf 100059450884120) (lf 7453232280287582666764)) (node (lf 10994520702000933650442) (lf 1728691) (lf 136354743648356) (lf 738675008263716890)) (node (lf 9076653868811560468630) (lf 3244315) (lf 963875879145504832) (lf 792724799788285990))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 909828290939273254) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 136352328261814) (lf 3277089) (lf 963875879145603136)) (node (lf 9887652990688889487364) (lf 1035945575395639430) (lf 3391869) (lf 738665111987978248)) (node (lf 6375612447) (lf 1859779) (lf 105557948629016) (lf 855785093665898508)) (node (lf 33538393350187) (lf 991351) (lf 105557411708968) (lf 7453232287984164061210))) (node (node (node (lf 1089541) (lf 7453340383171314171946) (lf 1089541) (lf 1089541)) (lf 864796144030826654) (lf 3260721) (lf 1035953265466703962)) (node (lf 2214731789) (lf 6375989319) (lf 1138728) (lf 828759097586614280)) (node (lf 2885984291) (lf 56631493189671) (lf 589864) (lf 828753600833699860)) (node (lf 7449468971) (lf 2040054) (lf 94563100737580) (lf 101166210138144))) (node (node (node (lf 13221601413) (lf 104465953390654) (lf 13221601413) (lf 13221601413)) (lf 5033746499) (lf 3547567) (lf 666607517547266056)) (node (lf 10182981044251920580612) (lf 135254360342726) (lf 1035927979182309430) (lf 7453367386077380771848)) (node (lf 15369281669) (lf 66527500738601) (lf 12885426234) (lf 693636812295585814)) (node (lf 11215841098488869093392) (lf 3547567) (lf 1116992771199549494) (lf 6494001601647080685604))) (node (node (node (lf 79791760605869319544422404) (lf 909831585313407038) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 125357547602052) (lf 3457381) (lf 7010456377123196321800)) (node (lf 48929945346057) (lf 12691900403601495359512) (lf 475160) (lf 6051207673089068548108)) (node (lf 57727112241189) (lf 1958065) (lf 15301640264) (lf 7305766419586253045782)) (node (lf 12349489316) (lf 3326223) (lf 105558753935418) (lf 7453340379872779288612)))) (node (node (node (node (lf 1335429) (lf 7305766428382346068006) (lf 1335429) (lf 1335429)) (lf 11584834534455804051482) (lf 3227943) (lf 136347495596104)) (node (lf 9463480452) (lf 57730333745223) (lf 3506557) (lf 828753600028393480)) (node (lf 4228112407) (lf 107598678076773038304280644) (lf 5637734424) (lf 7453367388276404027404)) (node (lf 26941055082509) (lf 7986798647) (lf 117653516124200) (lf 909828290133966874))) (node (node (node (lf 4630585349) (lf 855785096081817648) (lf 4630585349) (lf 4630585349)) (lf 864796144030826654) (lf 3522871) (lf 5682227753418909384712)) (node (lf 3288604689) (lf 5704933443) (lf 1138760) (lf 855785093397463048)) (node (lf 12013838499) (lf 1108016365720846502) (lf 16643981352) (lf 855785094202769428)) (node (lf 12819243183) (lf 892989) (lf 1026915279751938092) (lf 111063023042592))) (node (node (node (lf 73735) (lf 107764488273988) (lf 73735) (lf 73735)) (lf 15235326147) (lf 3260743) (lf 6124994647185017716744)) (node (lf 84023517438318590189256710) (lf 135254360244374) (lf 126453166161978) (lf 891787498916200456)) (node (lf 56628540153895) (lf 15235375275) (lf 737338) (lf 6272631657866327261206)) (node (lf 12953460909) (lf 3227913) (lf 7896071254737473241142) (lf 747687704405524516))) (node (node (node (lf 9195012228) (lf 891820485338775620) (lf 9195012228) (lf 9195012228)) (lf 1630279) (lf 3391859) (lf 738665108095631368)) (node (lf 48930482233353) (lf 52232909938767) (lf 688152) (lf 6125012663782550487052)) (node (lf 26940786647049) (lf 811059) (lf 737356) (lf 909809595080851478)) (node (lf 1499191) (lf 3162391) (lf 1116998268757737530) (lf 909817291662245924)))) (node (node (node (node (lf 1597575) (lf 882796792335859750) (lf 1597575) (lf 1597575)) (lf 1564735) (lf 3195179) (lf 1117019159478976584)) (node (lf 647185) (lf 48933166948361) (lf 3408255) (lf 747672310840082440)) (node (lf 12819095703) (lf 15369781412) (lf 136347495497752) (lf 8781559983183671934988)) (node (lf 96768634470540) (lf 16577781975) (lf 136347495645224) (lf 909811793030365210))) (node (node (node (lf 2483200005) (lf 7453367408067613327408) (lf 2483200005) (lf 2483200005)) (lf 1441187619047702576) (lf 3522875) (lf 7010393326728413020168)) (node (lf 1812127763) (lf 12544308436063486623812) (lf 100064886702120) (lf 101164197281800)) (node (lf 15235080355) (lf 9076870067985174806694) (lf 125355869110316) (lf 882786896731209748)) (node (lf 12819226791) (lf 3162371) (lf 1026915279752085548) (lf 909835981346619424))) (node (node (node (lf 1122439) (lf 7305793463174249873470) (lf 1122439) (lf 1122439)) (lf 14161633475) (lf 3490133) (lf 7231799291609604079624)) (node (lf 819742003734659206) (lf 48934106603545) (lf 9328869448) (lf 909801897828368392)) (node (lf 127005875364007) (lf 15168258218) (lf 12885524544) (lf 828753600967917590)) (node (lf 1499315) (lf 3178765) (lf 100060658991158) (lf 765702102512386084))) (node (node (node (lf 221195) (lf 108858631192646) (lf 221195) (lf 221195)) (lf 56630151012419) (lf 3408249) (lf 909801896485847048)) (node (lf 10404369013426501148682) (lf 1859683) (lf 105557411561496) (lf 7453223273088327909388)) (node (lf 1400875) (lf 2023603) (lf 16643981396) (lf 6125057707475405668378)) (node (lf 105015777091751) (lf 3293463) (lf 136347495530554) (lf 765703202426667046)))) (node (node (node (node (lf 1335443) (lf 7453277332776530870314) (lf 1335443) (lf 1335443)) (lf 4228341815) (lf 3326251) (lf 1035953265466703948)) (node (lf 1302663) (lf 13624688778) (lf 4832034823) (lf 7010528434717234380808)) (node (lf 1297071879269629976) (lf 57731273482279) (lf 136347495596056) (lf 7453178241490100633620)) (node (lf 3288719399) (lf 2039929) (lf 819749695013699628) (lf 747687700647411744))) (node (node (node (lf 11074084997) (lf 909823888732012592) (lf 11074084997) (lf 11074084997)) (lf 12953567408) (lf 3375425) (lf 666607513789169672)) (node (lf 14161191059) (lf 52232775720983) (lf 136348770959400) (lf 7453340364479616499720)) (node (lf 11611185315) (lf 66527500755017) (lf 12214403126) (lf 6051225692985136201750)) (node (lf 35737416622121) (lf 3318163) (lf 100061195747382) (lf 111056983244832))) (node (node (node (lf 40134926082057) (lf 891817185730150462) (lf 40134926082057) (lf 40134926082057)) (lf 55531042054213) (lf 3318163) (lf 675614717204676616)) (node (lf 13745439023113) (lf 66526426865737) (lf 1117018061242564708) (lf 74773770731528)) (node (lf 1035927981531652230) (lf 1957999) (lf 136352327729216) (lf 7453277321781414592534)) (node (lf 12282388627) (lf 3162383) (lf 1116992771199696950) (lf 792723701350400036))) (node (node (lf 1269899) (lf 98531217821735768159698950) (lf 3539321) (lf 6493992579054663139336)) (node (lf 1302559) (lf 15369789635) (lf 864791188308672536) (lf 7453250294686092181516)) (node (lf 11611234467) (lf 135255098540210) (lf 136354877866086) (lf 6272640667264605274138)) (node (lf 12953526455) (lf 3277083) (lf 1026926274868215872) (lf 792724800862027814))))))
set_option maxRecDepth 524288 in
private def p13618 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1e408582090f5202bc01d86fd031205ec20e845f07ba10042c2428780f2101c20184690906106c1fd846e81e303c41438811106a1e441f78826917b009c03643ef918e1c2c1f7842191e21f9a1f7c19f00ee04a40c48179082e120c21180a902c6071a143c2870f1a1fec40f875f00ee042c10480b7035204a413b42878342231c14383ef0eba1bfc0f8842108fb23c43ea44218152014c0928163031e10840a843ef834201e409483ef0e8a1bb4104817d083211cc204847c8b0b021c00080f288fb062409488f10ea6058c019813c87df07c4094807900a606841f786f3031205e420c8473081e11f40b1840b80da00fc3bd43ef821e04a403c81a1041202dc13bc27702f90a1e0d087f50f0e1d6437e80790216082405b8189050305ec13bc41d08be100407940f18b0a204441a8791104e1afc3b4884501e2038c3d840f1917a02b4094807702d2067c14380b7021202b4094807702d2067c029802b09260f2c24083b707de102c0788007019e054c12182770576217402e8280917b02b445e87b0850f1ccc47e818511750a060298281050e0f2c18e848111b90a06030802f0502216245ec0e3016e042403b88d701e922ee0f287e68b0b16143fd87f50d2a1e1c3ac80790412042c05b88bb01e50fce0f287ca85df106420b847309060fcc1f082ef019d22ee08580ad07f6120c20187a901c6249a2c2c053035222ec2c281f10e8a1d7c32d875d00ee042c0b48209025205f420c8417083a11cc241845f08120f8420088bd0eda02b449848bd80ee03e400080b50e3607943a98185027922ee45e866b0f1a1d1408788bb0ee922f60d4805300ee042c45e8209025205f420c841708e6120c1f9840f087211f4488876512561aa43af816512061f6c06f893383ca1cb245ec10b117a207a498c2f3013124be121827705760c7441d892d80ba0a1a495c169046a19da45ec75d117a1a8a177c2ef013123f64698178917b22ec3d543ff91fa0ffa3b2c83102d21ad22c2c80703e21d921fcc48107f1033605980dd0199160e45e817c87fb014c1fe453b8b061612038c05700e101be29d821d0a8d00ee01d805900dd24a60dd80a2924f08d408d492588920f2a491c8bf0895248603b80f6923f0e04115491d834611f248dc1f109812466473841887cf0f9c04c49178432046a48ac48307f6105c237c17d000a03ca1efc3df01310efe1df815286e3122423783708b07086c2c145c1843a1702489c04f02ca00b403049118412088a487c8e708492436027840500c50a06124828091af0fec2418403023922ee07180ab02d2067c1e9441388d2101c08e43f7846a07221e9c04f07a6117c2098151000a000c45d43d3809e0f4c1fb88d6880b0f3c2398405023910ee234843a87fb02dc0848079041207c40798903119e0ff2485c45f083923ce0fc88f2921302e41f2490787c20262482c3cd07d7120c1f580c491d323a408d41b7825606da481c0b701990f1e02d83c6920306bc1164479870211e247fc211043608da219c489086523f6234841a91f7107422f83dc91c7064c0e8445580fa064c471444388aa110a47cc1ad02b123de1d083b108ee122424348f5813e23421d1c381055a0b8c1d143c5878a115a1e3c1ad078d23ce11d822888f30e1c1d0445d8912117222ac47b08f110fe2448454886308dc21f843091e300fc03648ef801601b21f2c059022e0f92476c179117b026445e8416882b120420a48eb88e6103a474c40511cf11cc1e7449380a605a424948e583de23264648228892b125421848d3882e234c0e3488d807a01b2249c02b00c10f6624183d881e30f7c20a809901e205f21dac3b50762223424948e3808a0232470c07900a604a446d8179081a237e241841688a3014c46d43c188a202641e083e687c70f8c04c444d88e6113246ec40b11b704a40a948d9848e0b0c13f48d780c2000406648d5810e07141ec88d38906108a468c03d00d5233e23983f2919b12041f741b7836e016c0fb8158919711a41ff48c98466046a463c03b00d923160f78228811f01f404748b99172102a461c10901992306240840a917f120c1fd44498902112245ec48307c10fd61fa8469082122ee066806107de22e624083ca916f120c1f54887807601aa1f2c1f901ad0efe2098099077e0f9223ec12902a10eee1dd8407024110be02d81b7078f04ac0ac4041808201b207ec07f01f908ae1c38886845308ac0508228826f0f1c2174135826a04dc1bf43a38572115c1d183c5878a11f21e4c4750792124c45ac38707690f0e23c83c3088608da459c1d703d122c61ca88af84020eaa097c12f004910fe1e4843e915b0e341da48ab887e10a624a842891530e041d1447188e20dc2453c1cd014522960da818091470e3410e81f2914300340108264913f094414f4421838e102c24084208507017414183970501119623483f482630ec4232847b091504be097813106fd227602e828291370174140437586e60de416542cf8172032214fc083053d0b2616783750591226616582c9072e225244bc08304960a7a44ac05d04920a0a036c05700d9224e15882b306fa223c0f34891876208dc24384890881223e0a381410049223624a8484911704cc0c0488987020e84188847708c712242314887874222161d9847511071254249488183aa086443fc2110419) (q (ReplayFast.packedGroup 6 0xb40bc891900c1093e057810101d200ac0308403079608cc466824f04510f5e463819d0f5202bc11ac6fd031208d2019c033024e0eee04388fb02f1093e0f781f90eb2037c1e74235911a1ca4018808707ae10540bc8127027b23c43e541238762111411c40f787d60fc204cc24f049a0dfa03ac90500c100fe20c8409027900ee01d80f7007e1e3440f8835025205ec39681a5041207bc0be841911d6054444687650d520594415403f813203dc01f8827104a1bfc3d582350f1601d43ea83bb0d46105c09143bb8dfe1eac11a878b015201dc0cf88dc80eb067c0b180a90066063c03a422383ca1e8a091c1e50e5500fe07b819f013200ec0f78129007e1bcc0c48179083223ac2c28150807f04a40cf81230832106c475843b02a2058c0b4803f08421afa01fc16902c604a420e81c1038600fc235863a807f01b401f846b0ded048e0be817904120624385409981ee00ec0f788c7013220d43c6881f0d520694104812902fa106420d88eb119605440b288310fb61eb409189328133231c07b803b01321e2c41386a302161eac11a84170e5607bc41380ad02d2067c412822302a204940d04223846a0eec20841218306023204cc0f7033e231c01d81ef0252048435f87910f6205a424983e10e66103446f809902f10486094819f03de04840b486770cd608d4104841d02fa237c21c41218252067c0f783e1081a104446f840702fa08243358775015a08d40828120838f0114046417b816a09da07bc78710221fd43fd8209034a042c11186fd01ee0624054817b11be108c403846d0d2a07943e5816f038d11b637e80a90fea06243c388f10f96049c23542238f0e204408587f5034a08243fd803b03de231c34a80ad0f5208d4111846d08721ca446f817d024e1f2c0f2880688db040447a42ef82220bba235c1a508dd01d603a88d4877f014c1df4277834a09da14ec2a511b1033608180cc84ff068c4704061809e0182033c04f00cd018e027806280d3013c03440f380ee03ca0a8c05302a1022e03a808a82f301e40bc40f580ee03d207cc07701f109f602a827c810f01d4043427b80aa09ea0aac05504fd054e029815481a3014c0a9405180a20342067c051019d01ee03d829c811301d404442b9870a0ae20bec07902f90e861c083a0874b0e041d242b7870a0ada0bdc07902f50c4e1c18312861f0e0c187431187060c42234c05911a1118623d8470885b11ec21644478912121a204c47308110fb623983ec87bf12041ef43b789020eda222c447088910de223843688af118422b446788da119a21ec43d08d5116e21e845a88b311a422c440788d2101a1dcc48307710ec624883b08917123c1d84487890e0ec2242c4850761117e24683b0877b122c1d84007877a001a1dcc3b9000d0ede1db8006880702ac0278402883b082408581a50445105e0278101015a03a40b4802b08050f86029891c879f02dc02888c282470404091405b80b623e2142c0811149056602d815882c3016c0b0415d80b605720adc05b02b5057e02d815e830302040c042518102222a06bc05901ad036e02c80da811b01f404640d980b2036207dc07f01f503c602e828480d70e441d3406584a2226a01dc0f100d6204441a8791104e067c03b81290f6202bc01d870b031205e420e845f07ba021c013802900da1afa01dc8350f621e44080882700ee00ec35f84930e6602bc4328065013306143f381e5108901960b48129033e014c0bc88e10832105c18e847309060f3c1f08099054e217444a885900ca218a249c0af020203a42028492905707943ed440391d20182200c1e50ded0a06056802b016a100207bc0790dfa1ca40c480b5050101ae03580f70f1a1aa43fd881f00ee042c10481a9025205f420b848308061eb4055811d01de20f2091c077016a03ca07bc06b01ee1e2c3fa86a3021605a409187aa884f0c1c012412382460fde077882a834307943ea4123846a02b409180ad0342101c234842707ed1e5e0568401920a124a07bc06b11fa04a407b866b0eea100438f878f046a0414056807903421e5c241841702f2061446dc1e50ef51e5e201811b084b03bc3cb440f8086023a200c169015a06840748493079e11cc21283f681ef04a402980790342042c104817d0832105c20e84730906117c1e7840f07c2108c20080f7015a05a404c88db063a240c11a87bf054e1edc44a87bd0f660196017829700c9240e0d081c881ef042c0d086770dae02bc04c82f301ed23f603c81a10d2a1e1c3d480ad0216082411a89150806048c40cc0ef103123d607482870235235e056849287df05d440d406b81e20164035878d0ff6207c03b810b041206a4094817d083a117c20083ef04ee02d446b872c87df01dc05880f280d703c40d083ef00d61e2c03b87ab015e08d401d86ff11bb01b4013803f0faa058c0c788d491af23d406b41c582d620b2035c1a100f204a401d806b0de61dd40c48179082e120c21181c50b0b05ac3cd406b834204a446b80590b0a058c06b88f500d600fc13b80b50e49235e05882768b0b068403c8129041205f420b8483084616140c486f5015e0fda2c2c1a100f208240be84170906108c0e286f5015211be03c820902fa107422f83dd04ee000404341c5834202bc11a81c487f706240c286f684ef01e4085820904ed0fbe0d087f50f0e) (ReplayFast.packedGroup 6 0x8d63cc82a906ce1e72081c1030ee900fe11d878e806700cc01f80f78cb623cc35a403f8d6a08ec0d781a3025219dc01f80f703a100ce177803307e611a411a40338252068c1ed83f500660ff2200c2fd06290ff647887e287eb02140d7823b111a07440c181790836242c20383dd023a1022177c2ef118e23cc38442ef834604a402983db118e1bb438481af00f208ec0e8818302f21c4c20d88cb016e0bbc07a43db820204243a540f7830605e2066c00503460f6c1fa866a806f014c0668037016603da1fac8c70de600cc20543db800a068c1ed813d07ea068c0198421034600cc094817b07fa100423488f10e491006478875287b700140d1813d07b60fd635f867704120a1c08e43db800a04a4463870b04ee0ff405a86ed08d21b8a1ddc6d705520d9c36d42af821604243b4413d821604043d84005806a1e1c09e8695000a1bf415787a9077604040d780a5005207440c1808708260f6a1ddc23b100d0abe09e8695000a1bf405287f50f0e20440d2820902160a1c08e87a8800b04f434a8035000a0abc0b9881a800b00d409e86950f0e1ea4002802d055f11543e54005815604041574003800a0f2c0308001000609da002c209034a0fe420a83b9000a05f21dcc209021603ca09ec035118e1ea440386fd014e1fd41dc8811047606bc0e8813d027206621dcc1a5006604f211ac35706f607a20e3c1930119061e06480bd03cd048618083568073091413d4035807200d441840d1822e01644944035807200d441240778052100a036c2fd06ad00d601c878f00ee04a40cf806d031200e41fa8235038a00d435a8041109901b601c878f00721c241fa80770072231c35a81690242124c398403b90fa0aa443d4039807600e403687fb0f1a207c38181a30f5a029c01987db038e1aa4499818701a10bb605383d1080e224408d41c78e061fec0d187ad014e00cc47887da8067063401940d181a206720e2c029014a0eea0cec0b50052029403a406d807200ec03b819d00da067c3c586f30252071438f8189015e00cc46d41c5815e00c40e3406d80da071437f82ed01d2038c39589090eb90bb60148169020202bc157c40500c1031605a80c4838b067c09481c5005208d20e2c16909261b8c48486ed01c61044200406d80da1a8c0e282af07e61d72157c0dd111a1caa0e2c06d038a138a036c2ed0772009c206806d055d10361dc80af033e037445e863b0c8a0624019846a877304a40cf82350c760ee437683f387ca0fbe006806c8773067c094823501ba223437142ed82520404057819f09c605ac38a818902f2104c20d42af8c76196c01889090c8908d605781c783120eea0cec077033e00e40ce878b0de604a40c480a9038e19ac0b483ee838f23c4019877a833b0fd43d540778f0e08d43fa40398076231c01c87fb0f1a207c35487ad01a2061c055810100ee068c094805300fa085c0e3806107960f341fc88c1082a0f7c45b83e108a205f40ea838f033a1d7c0fa8059022e242421580a30e5a11740dd80b5018e21041db80f5055e0aa4176419d80ee02dc0ce41c7834604a40298027005e20dc046818302f209fc20c88df063a239c483889500d209c441d419d834604a402980610796233446083df076e033c4978450830f03a4071872d12121d7a068c16d107d00e6463803b00721fd43c586a3033e01dc0b480ad030e1cac484875d021202dc3d581a101c6014c0928913005a0f2c1e683b9119a230412180cf01a20aec13c831d125a20a20c3c78b016a00ac3d580e90f2d00e64638439033a00e201fc419081a233c0f783ce807310e4463803b042e00e40c380390872071c01f8121808604841f9403f807e03a4111c0ef0e7500fe01f80450242088a238c24904c911be0f7823087e702bc1f9419d82d205ac36c41878cd6061c38f89090e8a038c20888da830f04a40ce80e90056235c1e583cd1182105445b815108a205e40be838f030e07541078435018a10b405981f4807300e43ba43e9819e23341f44439846a1e1a0e3c03b046a0fd40e3846f015e11ac094843888df010c036440d8202106c20388c887f707bc0fc824f0cb5071e0e388c70c8a03ac36a41c7825206741fd8179030a060c46381c70d050fee05781010252067420c841b11d6101c472815087eb08d401c83f502d605a40b1812907f6223434181e50ec90fee0ce83fb02f2242c1ee840d01521c52206c40d00da23c401380870ded0fee0c483fb11e218ea1fac16907e911b603080290e110a0609488c102a207bc1134223815a0fca01cc7af046a00e4140846d0e4202b41f98185044511b607687bc850300e414087af0822088a1ffc0f307fe05f2140c039046a0a043904439830a0fba208c0ad033a06141f5403f807e06141408724807f02b4094819d07d605e4392841911ce235a01cc23507ea1044054863b00821c3c094819d11e20fec37b8179007200fa208c1290872104431d446b83ca1a0a21cc8f102520fec1f7442383f208a2208c18907dd102637a84090e41103631d8645081300c404343f5918e19da1f9c12907df06744698178849f0f841fa83ce846b1ea4127823507de1a521ebc087000605e211ac19d015e231c11a424f8f5200ec1eb8695049e201a1f8c1010056100a127c24f0e5224243ac83f1030a0fca1f8c19d015e038c1f983eb824e))) (q (ReplayFast.packedGroup 6 0xd42001c3d911be0f5a000c001000601c435183f70f55000e00080350006001400380ab014a1bd43d78129081e1dd403b872102f623cc3d84007800a001c335877500ae029c44386f2800f00140018001006a001c4468677014e103c31d4007825201c400340058002009c00284250ee900160138003000200d40438005006e24240444037834604a403c83db0076038c3b6876f02da01d41df8321006d00ee1ed81a3025201e43df87c102da0d9c3e182a906420efa002c0350002000c013808b01de218c04580ef027a04a4029800506ce00ea045c13d0252014c3d887bf000a0aa404540918612109a045c3670f8502263d780ef10a5021e03b808911e604a4043817b04461c82044c73101d21eba043c73301d21ec203bc0770e9603a438d407781be038c3904075855200de1b38770804f000c0948001006a01c43358677000e1ad433580270d7e242432d80e50da9009e080812900a60eec00240078cee191406e80f7004d000e00080030d2a20643d44003911a000a002c079034a08242c14003800223c43e581270f0e1ca405a87a901ba201c3ac827707e62042000c001000a000c35180ab0f55000e00180058002001c05587750002001c05280ab0dea000400380ab000a00d401b807700ea1ebc11d89090e96231412740758002001c05587b1041213d201bc001000e02ac0028035006e01d403bc16d0f8101d605580910126025439087af005602d43e088f30e9601d41e5806705320a4c3d987b7008e11c203ac12900a6233446083b7019e114412182bb04f20c7449687b680d3026413240378002001c05580050252024c04a87b10e42082405a83fe800f001c038866a800f0004002803500d2001c04488c70d6a06bc11d88e30d0600dc0b386d8806f08ec1fd8228800f00dc04380070e12029c3d74007835e04a404b809500a608ec1f981d100ea060c05a81790832107c48583ed119e23ac21e8077000e029c37683cf06ce053c1b08716800f0f7404886f50062022c063800704b201043d94077918a0f8201bc8c70c8a1ad433b81af047623cc471865b0d06231401b4069800201a403b8089911a021e31d80a70ced01de00280010126025401a88c70cee04a435f820902fa106c21d841911d60a1c27a807702a6107411986d902ce0c8434186db0362238a03bc21d023d01d639080a70dc501a6002812900e2009e35f817b0c89000600280350002009c034882500ea085c3c5862b037a01dc39589090eba042405b80c50dfe00a403083cb079a0fe41ec8087011203cc109835d05da1eaa062c72b12121d74084823b035e238c3ea891307a2101c08e87aa80ef00ac03083cd116e03143c54069800220940008005004e01a403ac16d105901a641381a90f16042c03480750e5613dc27a82190342049448988b902a101a611987ab08060fc401681a10e5500ce0eb81e6804f00043518003800a138c23e81671059000600280350066000c00080270de603340148061079601a43c74027800206bc01381650ef61e3c11d88e2804f00043c781af034608ec471877b1226009c1e580ff0501009e0d1807900a6244c1e5823507bd000603b816d10aa08ec0008101021201dc0b28027035e07440c184230252068c0e286ec804f009c3d740778002040407f81af00ee1bd401480610796230423783e080ef000403e81af03260f6a013c23b035e238c3d14001834604a4000802702da215411d81af03a2060c0e28714804f0004013846d07a2101c08140278252068c03b8026800306bc00083d1080e062c0b28105046608ec08d87ae831700041e583d1080e23041f081ef031623243d7419380b2045c051418b80020f2c034c1a302521054013c179030606bc11d81d0800306bc4898001020a08ec22a87e28003244c0308069004e0004015818b038e1f8a0c5c1af034604a403c80530476238c0e88725030624240bc827f0ea6106446f831d119e241c0678271057603c43f6410582da238c3f74003806600140d18129006a000c3c881050316064c1e58415044205f20c9c6f300520334030418b8066000c01a8005020a1e4406686f30052068c094807700c205f41e588c107c208642018774820b1e440c581050ee9062e3c887750316059422a877a83171e3c0d1812903160f2c1e888c1082a101c1f0891702f9062e48980610ef600ac0f2871e819b05b43cd400380660014001816d019a042c43340cd80660014001816d10ce0014019800302ca05b40d18129041205f420d88cb080e03343f781e5020704743d740cd877202d408e8720800704f40014077834601e4029841911be239c475890700c201a4228802f005209c418e870f112a1c42001c035000a00cc0668003108a000c03b80cb037a01d439984f71176068c09483eb1226062c1e588c1082a0f84228817d071e082c0fa808d915608da03ac0b5005601d203bc233011a000c38580770f61023611981a300061ec41f8808d0e65033606680030ed103360d182af07a607c442280b7019a1f9c22a870b033a079439940cd83460f4c0f8812900f2014c01689130796233446083df076e033c2288243057609d418e892d10b9023601f818303260fac3f3403f80860232019c005006a0334019866b007e1d141f9878e807f040c0d781a3025201e4029803f03a2060c0bc88df120e) (q (ReplayFast.packedGroup 6 0x5621f7c3ef01b10aae0eb81ff009207a20dcc0b901b1057e0dc815e81b7045c06d411f85560b5408f42cb86fa0ddc16543fb86020cba1fcc1ff11650fde0ff8032826b04d40ae41c7854e071a13dc2a3048e09ea1fac2fd06a50fce0718754826307540f940578262015a1f8c1cf06d10a761c1829c8397072c05143ed8096228406443d3821a1b241e986de8793034c0fd41dd83ba0f221dbc3b706350fae10d84fc85db0e6c17643e983ae02621cbc36306a509b61cb826c87c3051c06641b183622084382818d0fb906c60d88185031e1c020d8c6f903121f5a032c23b065a01920d5c1ab03620d4a1efc2fd04960d8c08183528077022c01d4181835606021eec82f0e0e063c3f043db81420742096c0cd05fa022c09640fd822a03f21ebc3d70e46191c071871c87b3073c0cd43d781ba1974074874c81bb037406f867885d31ed440b86c910721cdc20b8794841f10cc1b882e9041d0f56108821b047104b617e803b06ae04b41e241c583ae07121e9c28b0d9d0ee61cc81dd06fd02fe05f83b8879f086c2dd43cd84920f0a1ddc3bb0a750f261cd826c878b0d5c1b28180878707640ed802483bb07740ef80248777087410f858685df0e1c17743b98bde087c2ea43b784ca0bfc18b43a58d7220cc0b4880c87470e6c15981df06fd0e560f681eb03ae081a1c9c14503350d3e10d85c0867f086c43f43378bce087c2e640bf843a086c2e340bd817a02fc1bf432186421fe40b686a680a70bf4029433583aa053c451432182d605d434742d3866a0c8417082d30a150cd630385fb05b61422190c50705ae17f2188c32106220b8416b861086630b7c172851a865b0e5c19743218c46147c16d860e8623145c1698520861b081c0f3422184420eca181c39706fe01661818058860b013413380230291047e08f83a485df221445442ed85620dfa166c2fb06310ae60e082368447088c1d942b786be0da2157c04b04cd0a761ad844680ef098403b4087870a021a14cc1bd03290a3e03b817a850f04c4188428186960cfc2cc4279872e0cda13ac38d043a0eca136c2b306fd0936223847708f1002600484ac821b09d412640f9821a03e212cc055053909460d98250825704ac0ac41ad835a057a127c12b02b9033617e8316818f15341088558816713bc27582df09e5027e096814880b30c14012405786b20c3a00ac3591111002602c8009002a015c14882930ee5015e02c80570cba0a24136865680630ab415b401787860e9200ac00904f2005406f8259058600c200ac279002a002407082c10061005602b800904da093a004c00900ba00543dd805d05361ee200ac00904f203a424e400980ba015c13c82810d9e015c02e80170012005415a82650d8900c606684a4802b015c02e80590cb2038400a86390012023a00ac05700ba016432c80b3002a19a408483e90061005604f801501f900c601880c68503015c02e80590cb21b3c15f86d084ff09fc3598297109509fe14882890d6109e600b80150012099413f80c904f109fe00a80090192017402b827f0c860a5c39a427f85220a24320427980ba015c3238739051a1cda13bc28f052a1b12126c24d10da0a6c437424d852e093213ac28d05260a44439425984b20a34148826d10e1096612c805d10ea0a6c43c4271879211e2136c01700120992131c6d305121b3212cc05700ba1b4436e828f0dc1093e364828b0dbd093614c887684970bec18b424386f20dcc166420b84161a6a11dc33506e60cc211ac21b1169080e1ca8203075108ae0b181650d55088e11b8221888a126a105c1630d5907c61a6834f0659071e122828904f503e617580f880a3042405b805082f305e420f843d06c107161cd837e836b0bec18a408b862e0c54026808a8243020c040812082a7054c0c841af8756020c040837306ad06a618b837b03cd06861c883a8833b02740c9c01b02b1064609380830016020400d806d06ae0dec0a481e683170d7c1d9417d86c60da20bdc4770749049e09384a902a701f404081cf032d049e2558127027b020c040806c824f049c10284b5027a129c0c1801b001605240a9813b0961054e04087d882a30e0410f822a827b060c00d800b029202740ac809b046204f40a88347043e12da0a8c21f098904f604087d30fe6059c25341278236081425a801b0306020c03e800b010204f411d806d06aa05241b18127041205440a984bb067212f20a9c341068e13720a8c70d031a1faa093c1830036002c0a4809d02b201f403f8127096e13141a3813b0ef9049e0a8818d024e1de20a8c6e50dde07c4378413d813a026c118823e824f1ddc0f8873e824b04dc23f411f878a0ae208ec3930755046e00c809b01ad021e04382b6822706cc099815a82230a640b9830d0b21042e0d6812b02b504161c583b2820706ac0c880ff825a0602066c059019903de1c983a681e70b9c22d83d4819b017416440c5821202dc07940b5835e074204cc30307320dfa04bc1af046102561c383a28127098c008826c8117092c1324089874e0dcc18b408788ae122a03bc43f08c60c3c1b682b680eb05140f54053828a0c5a023c379062e0c54026824d04c900ee17e8350806f0e1c4544035836a08b2013c047011d001e0138109000d009e013874302221e4a013c10f0216044c3a34007821a042c3b540058602) (ReplayFast.packedGroup 6 0x240b8428b80120ee20e5c00903950a0600488a684fb0024447427b8012224a051c00901450096004802480db01b42aa41b184c215820c2c2110aa901ce1ad807281b707e406d407785c601da0bdc3470672164a03bc07702f50246004809082db0d641de416390021abc0b6884881c703240f54085830a038c07780e507e6058c3274003800606c4073808482df05bc0b1869080af0d6417c805684cf05bc34b425984b2099c31483490c2d099e1a1833d0c2909662ca859b0676167212bc2130a6909361c183850c49077617681dc848f095c1f4417f861205fc1a94007800e1aba122c38111ed090e1ba832c822f045c11e83da84770af415f876684730ddc1bd832e84330864310835d0b7108661ad83590b69023610c808d066908be276835909e108b62e883590b95034e10d80d2844f0b8c17285628443039431e40d38472110c23c40c181a603020e3c89d048501be037821b043e14f2091c2190245029610f88ac80ef0d6403b4029814a00a2070c2bd038d037607080dc81af035c188420b868a0a02097c049025d06ce08481b282630e3c09840cb81960b42104c3810499080e16f828e81af035c16c833081af035c16e82e30c19035e28782d50a2101e603c88ec810b021406b86e883e3080401941af840a069e0f38377075506960ea837083170bdc1b5818b06a5063e0c78533042214c20c7c2150426151a02ec05d0799021604280d70e9e063c3ad419d801e007c06440d983b603620c9c34f0b9d06261ae83590b6d06160c281890ce605943d2418982de058c33841858f4219bc0b4879e801b007c006814882f31f3c0b6868682eb10141cb889f03e105c61b280a282c30f0c0f5415b85560fda0acc2110a9d01f603e821d043e140a0aac2bb1135054e194832b06fd018e05580ef00c504f610883fe82370c041a6832e8233069c0bc410f83ce22cc080c049019103e607c85d1043e17aa07cc21d0436170a028c403043a0142076c0e701da03bc38c40f581f6046206bc0d7031a061437540d78dce06243a840c5872202de1b183fa815302a43f2880d02ca1ae2054c0a902da059c34040a98f9205cc34740a7835a04cc1cb407f86420e9203ec3eb09fd0156105807f00aa01f4105807f00aa19fa04ec09d0ae20b842b2409d85b60b5c2b1409b843a0f3a03fc20b02e205cc0b3868c80fb05ac33d407b84221522039c3590b5901b610a853480a3086c2e2404f819a040c036401387022242000c4a700020d2c257400181020e5c000801d1139001e06f872e8003000425a88b1094e01ec009809b013a064c0b680a7045e020c040807f000e1dfc3fa87f305d6132c26882190985001e03d8013013602740c9816d014e046c03f822f000e013c041807d00e601443c387850dde1d043c182a50526029416181a5078209ea028c07b013a026c117816d0026064c04180511022203c175829309ad029e04e809b045e020403f87f7102601443c4407b8406054a02ac16d02ea05cc3e3400b813a026c1164001827a0002001c1af000618c40c28634800706240c6867e800323bc000800b000622c427040038002002c06b832300060cf445884be8007027404d801b09be1334101822d09a6086c0ad86908003002c06b807b06460004041808106a90006263838d013a006c0b080550136020c03e8073010201fc1af8001054608c40a984d5099e087413a8211044218dc333869f0936040405381a302521114483800305720efa03dc09d0036058404d808100fe1a2c33082310d22054c028c20909920874260400b813a026c0058051073208c2028c3010666002c0ac83a907a9002e06b808300fa0074005808100fe0f54208811b0826001c02886490c5a194432f865b05d60a9c12380a900f60a84133865681530bac104845311962482028c4110236104c18e808100fe014433686a5041202a404186d7048e0a8c00e800b04fa0a2c13486ca80a30c74041801d0016020403f82a70586014433586a3041202dc0aa824504d21b1a05bc07f010619ac054c44b117e0312028c31d00fa01fc12c844b117e0144054862f041202dc07c405184b2113c23282c3010201fc33180b700a2087c11340a9863a096422682a7021e0154039807f034a03d41f180a90cca06741b3823a88270c74041807f0d7e199c32a86c301eb042405b82eb04b2112c45f80f488230e4445743d589be12fc1a484da844f020403f86630ca21a9412c892301f106be319867d031e1a7206bc1af01ae12d20acc09d013607dc11840d787220ea41008127013a006c0ac869300fe19a404086a10136006406b82270cb21af4104891a835f0f5420881af067a0cec25c41af835e027400d84bb02b61a4c0a782010989104626f833d097d0f5625e84dd06921362110c21b04420f52206c92504f507f61cc81fc88170c041a9429984220864440823702ee0a62204c219042222420eec1dd0049049610f8389068204c40928478851f096c1ac8345051d04c60a78130841710241058688881310240b481650fbd10263e8816f0ffd101e10f81d504190e5e1808396880b0d8c00244038bda087c2e943ff9102086421841938326028a1fec1e50481038e1fe80ef01c61d821fec3ff0ca50fce1fe80ef07e50ffe07286aa87fb1a14072864c836702dc06740298052018a099c1330366)))) (q (q (ReplayFast.packedGroup 6 0xa7410440c7801a03342ae803d801a04041528101007a01d400682b100ee031a081c60105be17e2080c101007a075c2b681eb0ade02542764101807a01d408040d180ea082201ec00d007a0a94006803d018e080c03d403d81a204340818347041215041a3847908fe111423b8433019a00f414c854a81a3003408685cb02060d1c0668479041211dc21985e501a20544092817706be102c302410d82060d641a38208821705dc19f41038a5204041a2852682030d6410440e9801e04fa06fc0df048900f61d7803d06b20d6c2d385a1080e04940bb83970b6500f61c38213048a00f407485a306ba1772074c21f08f211d421484770866247c13882a9070e04940ea840703e605dc0a6839702320d7430f403d8bea0d742d4402d801a03a40ed81d906f60ddc0168395007a0e5c099811a807f05e40b981670d3100f601f80c9033a00f40ae8207045201bc3f088010e0e1abc0b2852507ba06340c0882281d3003418640178382005a073c44708560cd2072c13b0075015e130805681c703c402340bd817a009206fc36b0075036e0de82b681af0d641d840d1845a101c2f583590bc9030e0c4861c80bb017429c40b78422111c1d88441086e0a62056c0ad01de039432a40ad8cea039c3a440838046020a04fc5630362159a04bc2d1055d006604f80970031027e42b86bb0522216a04bc29705121af2048c091043e08742f240918b7a086c2e54083860e00b2039c193043e0d3c2f4406980e6182c1ae85ae80cb0cdc10d821d0b7d0186149884680bb08542af403b87060a1a016c3c506a10066360828d10bd0036038800c800f001c3b1400d801a090401d800d005a08f4112839b03ae056c1fc83f7021e082c145801903f6042c17d81cb00c900ee006824100d201840a3802d039e064401d8091001a07a40a3802d039e0644064802107da09ec02e8373062900ee00681cf005a064413d823d06ee0dec04b827d00760c52034c1cf005a003411e810100d2025a030c02d001a073c11e81cd03ce0184034c117059501960eb810080bb073c140889d04f900ee167805c801b020c032800d005a01a40a3814506ce228401d4069862e092c0344083805a049c032809f03c205040a3808300d20c5204fc319059a01a2032c00d00ca027c0e78304813f07fc102803700ca00340ff83c7008e073c1478283016e2272032c00d00ca07ac0ec837b039e0d9c0c0835280cb024c0f1800d040a07fc03281cf01c62274141817480cb00dc023c3d3021a09dc131400d847e00340168401008e22841f28898801b01940f281ff024e08140068093047e10bc11983f102e2034408a80ad006d0036032802d047e003414783e5013d02b60e480b305ca026204fc36906c62274164409985c215da048c14101070bec040405b8602016a040c26d04ae0092032c08100ca07ac1bd831680cb00b4040823f12120192040c02d010207ac0ed823f07ca0b2a040c23f03ba242401681e30472038c1b4829f06ea0f12034c37906e60bfc44e82c680cb030c18b406187ee08c202dc363080a01941cb404d84fe0582016c071046601341fb81af019a035c034805b06d20d8c0af80f104b2015436f87f1103a210c016819f00c203a406f8239036a0f4c056405b809a06bc06683f7039e077402d822a80d306bc06b80cd07ee02640f381ed06ee00dc0c3825107a60044496404d8102096c120836907fa08fc06b81ff03c20d8c06d81b701e20e741eb804d08020f4c12c84f90dbe0b5440e404d809a01a2040c1cf039a02040ff820506ce04ac06b80ff07ea047a040c367039e040c1fa835306f6040201dc0830102027c048803a81d303a436f408386a60d54041809084b708141204239881e0f62115c0d7023f00dc1b3809307a603c411c811e82d3096c115868502d21f7212dc7fd04ce1f320e4c3d704b506d60f1804b01c609a208fc89b01e206d407140ad8b1e163408f859480c302b40b481c9121e0182074c73d01bf037c07442d582d2210a168c0210022032212dc2e909d613bc12d84ec859f012c02681ec84c70434131412783fe049a15cc88d11e207b20b0c161109d0a2e0f381e900920b3a0b0c6b7051a214204cc2b903d9021e1c2845f08ce097c187836d010d016604c8059051500c630080310c0504fe09f8160858723c4446839481d31dcc0dc83ef0e7a1b7c07487c481870bec061425982f60962126c3810499043e0eb810e8573012c0c342b189d2084427342a58aae08442a542138aa2084c29b429d8aa208442ae42938ec6039c35740e380460084008814901c509f608b82d08203079c0f4800d020107760ec81dc841702f406441c7800209f203ac1c7041605140e3820b06360c5c1db837b009601d20e3c12d0415030e17f81c6812b030c04a428f804600440a4420b851e05ee105817b04160a4c2c84251872e0d8c05b83f104a10a3e1cc817484eb070447f425785620a3a01bc56b054a14fc13a803708ee159c2a4821f05de0d7c1f88257053a14d213ac53f00f60a842b385550ac20d641c084471122125c0de82b704e90aae1ac85d680cb04cc03242a58ac60b8c05942a384221412150c09b0b92026c10f85e285270d043094185868e149a03dc07b030a178a0eec19d03d5002600481dc825f002409741618012058202cc00900b10a3e004830282e3) (q (ReplayFast.packedGroup 6 0x18c001859f070601a400a85a480230034013804b0b56149c0368030801f000c01380368017000c0164009829e0c741bb837d026a0cf400682a11029001609d81390b3e00342e4800503a60dec04d85bb042200240bb820d086e013c2eb4009871606540de822306be0d4a002c00d0b9204ec2cf8139063a026c2dd8211008204e40f5888d02de00342e4838305562242001c003116215ac0058009001e000c0a2804b000a158c03b8560801f000c45880750ad5002e45880030ad6000c006806d001204e4013804b00d201ba004c1f10006004c2b540038016080400682c30012000c023400b8012002c001804c801723c40194009804e024a001c00304aa094c0088021003a008c0eb800900b203c2001c1d711362274001800b02ae07f416283010389002e44e800b0242028a005c89b113a000c0eb80d503fa0ca41d180f48007012444e889b03ee07e400183670485000e006800b0092227444d81d70086003c00b81150006006c022801f01f9006e0068034802f003c024800d001601c444d800303ca00f4012801b031e005a001c00d0092010c0cd818f03f207dc0388017033a00e4142803f0006149200bc1f9042e08040068051005e138c27984e509d201d400b400f801a0124021889d0016003c05181bb06d1003e00781f903ee01c4100805503360a140cd801309e600fc001858080ab02840a180ff072d011604082fb0291010e03881f703f2023c022804300aa01442714049913a226c024810e80c70854018404f8706035a024c2b303be054c048403185f20cf40184041826606b40ca403980aa138a014c2110245005610880e6800b013c03184a3002a145c02080290a2a00e41b1800480530a8c271833d05f20124014803a808308cc271804909f6010410a835b0a2a0be419e803a809304e400a851706160e0c271804903e2140428280b700530d6428640158616019423c801508ea11fc09c8883088a138c0248071073e128424f8505006e084406988ff046a00a40de81bf03860aa4083819507ce10f41b0831d02260152032c34709c5005623c8475110611dc21983870a0a086c03280150a19018e006850680830d8c020401b803603a202bc38300ad006610080f70031013e013804b8be600342ff804b0c2a00dc1c38075074200a423f835f088a0212025c06b001a17fc10d88b10bb608442c88613066a023409b81bd09360adc0824041860201041b440498a2604ec27d40418356074201cc363018a029c1b4402f805e089c059402f89e602642b5402787c200bc17e8315004e225c1328393010500be02782fd011500ae1ef817c8053086c04a40018f4e0274014880300021c9c04b8809056a0a5c287402980520104347880d05362022014c0b51016041c0008727012e00ac055890c8003000401787570096200c40484690d1e0a5c01440018072201401787570172012c4018809012e0f4422c82d111360a0c15d82c508d21a3c14b82e7101a000403a812f005a10040548590805f00e4402804b1006025c024802101761e04031888d0d1e00bc03383cb119a05540d940638096200c40482951019012602588031012012414b80ac8053025c01480b08093202c40482bf0096200c04b87a7111a1a3c0178063019201240094039881e1bec137807f0eae030401c407f9012012c4018289012e11a4347802907961124070880a8073202402588030512025c1608039089e11940d98781017603ea025c04b100a027c03f404b80960924044826b0352071c406409f815a009c37d8809012e027c15e880a81130224058c40f0df5022612480b90eae02ec3c081090162202404b8155019e11941e8888d0d1e022401440b580821a3a03fc897100d019e347809700ce00a403f80a908aa1bea031c0f300c502b6446868e813f0a442068028812f1e9c04b809d80e21a3a04bc0ef1011022614d880c800b08041808399116605fc00281f1009202f2042c8ff037a0da2039c00d040d01be03a80de80cb0dbc085818a80a30f5c076805101ba03ac325405181da088431f403f810a05a200cc00d040e01ac0448093003223c4006808900de0a84114803f013a13aa01fc09f10b500660448071007e03c4049800d04520064028806500e603e4139825f067621ba037c0f100dd00fe05a8527001a0a8405681dd02ba103c0cc81770112223402a81bd05a224b404b81b9001a08a4066803f05a608ec2ec813d0be102b60568089012502b605680b5801a031c10340ad8a4e022400681b9111a0b4449681dd02ba015405a82a1019a00fc11d80ad0a2100fe01f886a819b00340718229054221a442d87e902221b02044c00d040e02240a2812c818f07ac1bb83a680df08a4037801881832014153880a812b01d448f4035806a24040cb40798252068c03c40918736024201ec1df007902460ef83c8807b0acc0604005848e0012018c35b01c900b6185803d005a0d141a3858a805b003401e802d054a0822016c479012211dc21f8387005a17e4081860104be00c201ec03d068a061201ec359002604e423c847708c60c4c12e809e805b0ebc23a847f110611141d980db046d004e0638095007a03340098075001a0402009c39f005a0034066803d053a03e400981bd03360654463813300aa14b204ac39f007a00340668575045e0e5404a85788203) (ReplayFast.packedGroup 4 0x2c2bf402f80160172016c00b0431009600584b28047002c30c40218016177a00fc00b0c350076005852e8037002c29c4017801617da00ac00b0abd004e0058552801f1514005c003004e002c006800f0a8500461a4800480130044001800d0026165c03980088027009c2bc852b002a004c00b851d0a32015c0358522802f14ac00a80050ae60b84009808706b215ba00ac005004e0d242bc40118022004c068820900b614ac0168341004e189a008c015004e004200ac00300a600b42f0800d001d004e0ac800d0ab50046061818906b616c2007c1ef005a003c2f581ef0b12049402d8608801f003c1cf825903de016a007c00f03de00b41c483a108ee10cc2bd839702ee22042a8400f843a00440de800f056e247a008c1ef043a00b41c4800f074211fc222829d046d003e18e817a801313cc00280030572017c05f82290d5d0016004800f034200142b440098032003a002c527000a003400180130b92178c098842b0bf20034013804b07060d6403d8446800b08cc293831d0006009c02582f9067a004c1148005027200240a785bb04220aac01d40098006093c40a40058466000c00882290026149c19e8005029e00240f58015014e205200ac40f0335001611980030452149c19e80050fd5004e00182a08023009c293804b0022))) (q (ReplayFast.packedGroup 3 0x4a005c00b004e00b2005c009001a002c01a80168017008c156802103de08a41c6821f03aa0eb41d78037014a0ecc178835f006605dc2038435085a11840f982f702960c941a88031113e00ac13c800b06b2007a019c21f071a0ecc1af80a505e207541a9835503160fd41bc8373113e083c230800b085600cc0fa80cb003d00de1c6821f03aa125c24c8433034a10b420382f703e605dc1cb83570062227c18f832710c1008e01a80228043008401ac35900a6002a002c05f000900ce1c1816c8043000c010402983aa0e3410d8211088e12141da8409005210ac24a82f505e602bc0f980791101002e005857c8063) (q (ReplayFast.packedGroup 2 0x138a003c0090016000c478811d000e06e403040018012002c08e8001000e06e40388060800f07a406c80068003138c004882f00d6093c000400791e2001a000c00102d62122005c1a7001300340098003002e014c004824d0016060c0078015004a00a200bc015004e0934017801d0016111c220801b04ea) (ReplayFast.packedGroup 1 0x100320022000c001001a000c03883bb00fa001401380f900221ae2000c00d000608a4001800b00020f1c478800702c6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13618 : (runProg 6 (evenMask 217) (s13618,get4 s13618 0) p13618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h14 h28 h63 h64 h76 h84 h90 h93 h94 h104 h112 h116 h117 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u126 (R u112 (R u110 Z2377 110) 112) 126)
  have u106 := (R u126 (R u112 (R u110 Z2386 110) 112) 126)
  have u78 := (R u126 (R u112 (R u110 Z2390 110) 112) 126)
  have u111 := (R u112 (R u110 (R u104 Z2482 104) 110) 112)
  have u108 := (R u112 (R u110 (R u104 Z2491 104) 110) 112)
  have u80 := (R u112 (R u110 (R u104 Z2495 104) 110) 112)
  have good : Claims4 f s13618 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7588 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u90 Z1424 90),Z3447,(R (R Z5598 u102 102) u106 106)⟩,⟨(R u71 (R u65 Z232 65) 71),(R (R Z1813 u100 100) u103 103),Z3866,(R Z6796 u28 28)⟩,⟨(R u7 Z707 7),(R u121 (R u117 Z2544 117) 121),(R (R Z4801 u76 76) u100 100),(R Z6978 u108 108)⟩,⟨(R Z1070 u93 93),(R u62 (R u57 Z2966 57) 62),(R Z5071 u84 84),(R Z7322 u28 28)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z7639 u108 108),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u63 Z1569 63),Z3545,(R Z5741 u102 102)⟩,⟨(R u71 Z330 71),Z1931,(R (R Z4003 u76 76) u100 100),Z6822⟩,⟨(R (R Z782 u14 14) u48 48),Z2620,(R Z4874 u76 76),(R Z7076 u80 80)⟩,⟨(R u7 Z1137 7),(R (R Z3093 u28 28) u64 64),(R Z5211 u102 102),(R Z7400 u80 80)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7722,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1658 u80 80) u94 94) u128 128),Z3615,Z6740⟩,⟨Z436,Z2198,(R Z4316 u93 93),(R Z6852 u108 108)⟩,⟨(R u90 Z899 90),Z2675,(R (R (R Z4955 u14 14) u78 78) u102 102),Z7175⟩,⟨Z1193,Z3328,(R Z5422 u93 93),(R (R Z7477 u80 80) u116 116)⟩⟩,⟨⟨⟨Z162,(R Z7780 u116 116),Z162,Z162⟩,Z1729,Z3763,Z6766⟩,⟨Z550,Z2257,Z4704,(R (R Z6881 u111 111) u116 116)⟩,⟨Z969,(R (R Z2848 u53 53) u56 56),(R (R (R (R Z4991 u14 14) u78 78) u100 100) u102 102),(R Z7244 u108 108)⟩,⟨(R u90 Z1316 90),Z3384,(R Z5482 u109 109),(R Z7522 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7593 u28 28) u108 108),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1461,Z3491,Z5638⟩,⟨(R Z269 u14 14),Z1820,Z3875,(R Z6804 u116 116)⟩,⟨(R u7 Z716 7),(R u121 (R u117 Z2551 117) 121),(R (R Z4828 u76 76) u106 106),(R Z6995 u28 28)⟩,⟨Z1079,(R u57 Z3022 57),(R Z5121 u84 84),(R Z7329 u111 111)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z7667,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1601 u93 93) u127 127),Z3572,Z5855⟩,⟨(R u7 Z337 7),(R u7 Z1997 7),(R (R Z4056 u14 14) u78 78),Z6833⟩,⟨(R u1 Z823 1),Z2655,(R (R (R (R Z4910 u14 14) u78 78) u84 84) u102 102),Z7101⟩,⟨(R u7 Z1146 7),(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z5229 u93 93),(R Z7417 u80 80)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7739 u28 28) u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z1689 65),Z3642,Z6748⟩,⟨(R (R (R Z488 u76 76) u78 78) u106 106),(R (R Z2237 u108 108) u111 111),(R Z4372 u93 93),(R Z6859 u108 108)⟩,⟨(R Z913 u84 84),Z2682,(R (R (R (R Z4967 u14 14) u78 78) u93 93) u100 100),(R Z7193 u80 80)⟩,⟨(R Z1207 u56 56),Z3341,(R Z5431 u100 100),(R Z7491 u28 28)⟩⟩,⟨⟨⟨Z166,(R (R Z7792 u108 108) u116 116),Z166,Z166⟩,(R (R Z1762 u100 100) u106 106),Z3823,Z6772⟩,⟨Z557,Z2308,(R (R (R Z4738 u14 14) u76 76) u78 78),Z6905⟩,⟨Z976,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R (R Z4997 u14 14) u78 78) u100 100),Z7259⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z3412,(R Z5512 u93 93),(R Z7535 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7599,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u62 Z1504 62),Z3503,(R Z5678 u100 100)⟩,⟨(R u7 Z302 7),Z1827,Z3879,Z6809⟩,⟨(R u7 Z723 7),Z2582,(R (R Z4840 u76 76) u100 100),Z7016⟩,⟨Z1103,(R u121 Z3046 121),(R (R Z5132 u84 84) u100 100),Z7364⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z7691 u28 28),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1605 u93 93) u127 127),Z3589,Z6717⟩,⟨Z387,(R u121 Z2123 121),(R (R Z4100 u14 14) u78 78),(R Z6840 u28 28)⟩,⟨(R u65 Z847 65),(R Z2662 u116 116),(R (R (R Z4923 u14 14) u78 78) u93 93),(R Z7131 u28 28)⟩,⟨(R u71 Z1165 71),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R Z5260 u102 102) u109 109),(R Z7455 u80 80)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z7750 u28 28) u108 108),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u65 Z1698 65),Z3651,Z6752⟩,⟨Z519,(R Z2241 u111 111),(R Z4440 u109 109),(R Z6866 u111 111)⟩,⟨Z938,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R Z4973 u14 14) u78 78) u93 93),Z7204⟩,⟨(R (R Z1229 u72 72) u84 84),Z3355,Z5437,(R Z7499 u116 116)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R Z7812 u108 108) u111 111),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,Z1771,Z3837,(R Z6780 u80 80)⟩,⟨Z615,(R u63 Z2413 63),(R (R (R Z4745 u14 14) u76 76) u78 78),Z6923⟩,⟨Z983,(R (R u57 Z2948 57) u61 61),(R (R (R Z5012 u14 14) u78 78) u106 106),Z7282⟩,⟨Z1358,Z3424,(R (R Z5523 u93 93) u100 100),(R (R Z7562 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7619 u108 108),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1554,Z3521,(R (R Z5715 u102 102) u106 106)⟩,⟨(R u7 Z317 7),Z1834,Z3883,(R Z6815 u111 111)⟩,⟨(R (R Z754 u80 80) u111 111),(R (R Z2610 u116 116) u122 122),(R (R (R Z4851 u76 76) u102 102) u109 109),(R Z7038 u80 80)⟩,⟨(R (R Z1127 u94 94) u118 118),(R u121 Z3059 121),(R Z5178 u84 84),(R Z7385 u111 111)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7708 u108 108),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1629 u28 28) u64 64),Z3608,Z6724⟩,⟨(R u65 Z415 65),(R Z2159 u46 46),(R (R Z4144 u84 84) u100 100),(R (R Z6846 u28 28) u116 116)⟩,⟨Z864,Z2668,(R (R Z4935 u14 14) u78 78),(R Z7154 u108 108)⟩,⟨(R u71 Z1174 71),Z3319,Z5301,(R (R Z7470 u80 80) u108 108)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7770,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1717,Z3729,Z6757⟩,⟨(R Z543 u76 76),Z2250,(R Z4496 u100 100),(R Z6872 u116 116)⟩,⟨(R Z964 u84 84),(R u62 Z2789 62),(R (R (R Z4981 u14 14) u78 78) u106 106),Z7221⟩,⟨(R u121 (R u90 Z1270 90) 121),Z3373,(R Z5445 u100 100),(R Z7510 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z7830 u111 111) u116 116),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1779,Z3860,(R (R Z6789 u80 80) u108 108)⟩,⟨Z625,(R u57 Z2509 57),(R (R (R Z4756 u76 76) u84 84) u100 100),(R Z6955 u108 108)⟩,⟨(R Z1046 u53 53),(R u121 Z2961 121),(R (R (R Z5030 u14 14) u78 78) u109 109),Z7311⟩,⟨Z1373,Z3441,(R (R Z5587 u100 100) u102 102),(R Z7578 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7589 u28 28),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1427,Z3470,(R (R Z5600 u102 102) u109 109)⟩,⟨(R u71 (R u65 Z233 65) 71),(R (R Z1814 u100 100) u103 103),Z3868,Z6800⟩,⟨(R u7 Z710 7),(R u121 Z2547 121),(R (R Z4813 u76 76) u93 93),Z6986⟩,⟨Z1076,(R u62 (R u57 Z2970 57) 62),(R (R Z5088 u84 84) u93 93),Z7323⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z7643 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1574,Z3546,(R Z5759 u106 106)⟩,⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R u7 Z1990 7),(R (R Z4004 u76 76) u100 100),Z6823⟩,⟨(R Z783 u48 48),Z2623,(R (R Z4878 u76 76) u109 109),(R (R Z7078 u80 80) u108 108)⟩,⟨(R u7 Z1141 7),(R (R Z3094 u28 28) u64 64),Z5216,(R Z7405 u80 80)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7728 u108 108) u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1659,Z3616,Z6741⟩,⟨Z440,Z2207,(R Z4340 u109 109),(R Z6853 u111 111)⟩,⟨(R u90 Z907 90),Z2676,(R (R Z4960 u14 14) u78 78),Z7179⟩,⟨Z1199,Z3333,(R Z5425 u93 93),(R Z7478 u80 80)⟩⟩,⟨⟨⟨Z163,(R Z7783 u108 108),Z163,Z163⟩,(R (R (R Z1759 u100 100) u102 102) u106 106),Z3776,Z6767⟩,⟨Z551,Z2258,(R (R (R (R Z4733 u14 14) u76 76) u78 78) u84 84),Z6895⟩,⟨Z971,(R u120 (R u117 Z2852 117) 120),(R (R (R (R Z4992 u14 14) u78 78) u100 100) u106 106),(R Z7248 u28 28)⟩,⟨(R u90 Z1317 90),Z3385,(R (R Z5509 u93 93) u100 100),(R Z7525 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7594 u28 28) u111 111),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1464,Z3498,(R (R Z5657 u100 100) u102 102)⟩,⟨(R Z272 u14 14),Z1821,Z3876,Z6806⟩,⟨(R u7 Z719 7),Z2560,(R Z4829 u76 76),Z7003⟩,⟨Z1081,(R u63 (R u57 Z3029 57) 63),(R (R (R Z5127 u84 84) u100 100) u102 102),Z7337⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z7674 u108 108),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1602 u93 93) u127 127),Z3574,Z6469⟩,⟨(R u7 Z339 7),(R u57 Z2086 57),(R (R (R Z4068 u14 14) u78 78) u93 93),(R Z6835 u108 108)⟩,⟨(R u65 Z840 65),Z2659,(R (R (R (R Z4913 u14 14) u78 78) u84 84) u109 109),Z7112⟩,⟨(R u71 Z1158 71),(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z5235 u100 100),(R Z7428 u80 80)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7741 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z1692 65),Z3644,(R Z6749 u80 80)⟩,⟨Z493,(R (R Z2238 u108 108) u111 111),(R (R Z4392 u93 93) u109 109),(R Z6860 u111 111)⟩,⟨Z917,Z2686,(R (R (R (R Z4968 u14 14) u78 78) u93 93) u102 102),(R Z7196 u80 80)⟩,⟨Z1210,Z3351,(R Z5432 u102 102),Z7495⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z7794 u111 111) u116 116),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,(R (R Z1763 u102 102) u106 106),Z3825,Z6773⟩,⟨Z559,Z2310,(R (R (R (R Z4739 u14 14) u76 76) u78 78) u100 100),Z6906⟩,⟨Z977,(R u57 Z2939 57),(R (R (R Z5000 u14 14) u78 78) u100 100),(R Z7262 u111 111)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z3413,(R Z5515 u93 93),(R Z7537 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7602 u111 111),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u62 Z1509 62),Z3505,(R Z5693 u100 100)⟩,⟨(R u7 Z304 7),Z1828,Z3880,Z6811⟩,⟨(R u7 Z725 7),Z2586,(R (R Z4843 u76 76) u100 100),(R Z7024 u111 111)⟩,⟨Z1114,(R u121 Z3047 121),(R (R Z5133 u84 84) u100 100),(R Z7367 u111 111)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7695 u28 28) u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1606,Z3591,Z6719⟩,⟨(R u1 Z389 1),(R u121 Z2125 121),(R (R Z4113 u14 14) u78 78),(R Z6841 u28 28)⟩,⟨(R u65 Z849 65),(R Z2663 u116 116),(R (R Z4924 u14 14) u78 78),Z7139⟩,⟨(R u71 Z1167 71),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z5263 u102 102),(R Z7462 u80 80)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z7755 u28 28) u108 108),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u65 Z1700 65),Z3666,Z6753⟩,⟨Z535,Z2244,Z4448,(R Z6867 u116 116)⟩,⟨Z940,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R Z4977 u14 14) u78 78) u93 93),Z7209⟩,⟨Z1235,Z3357,Z5438,Z7503⟩⟩,⟨⟨⟨Z194,(R (R Z7813 u108 108) u116 116),Z194,Z194⟩,Z1773,Z3854,(R Z6782 u80 80)⟩,⟨(R Z620 u14 14),(R u63 Z2415 63),(R (R (R Z4749 u14 14) u76 76) u78 78),Z6926⟩,⟨Z986,(R u121 Z2955 121),(R (R (R (R Z5013 u14 14) u78 78) u106 106) u109 109),(R (R Z7288 u108 108) u116 116)⟩,⟨(R Z1363 u28 28),Z3425,(R (R Z5526 u93 93) u100 100),Z7569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7621 u116 116),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u63 Z1557 63),Z3522,(R Z5723 u102 102)⟩,⟨(R u71 Z324 71),Z1838,Z3886,(R Z6816 u116 116)⟩,⟨(R Z779 u14 14),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z4859 u76 76) u106 106),Z7047⟩,⟨(R (R Z1128 u94 94) u118 118),(R u121 Z3060 121),(R Z5181 u84 84),(R Z7386 u116 116)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7712,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1637,Z3610,Z6725⟩,⟨(R u65 Z418 65),Z2189,(R Z4168 u84 84),Z6848⟩,⟨Z877,Z2669,(R (R (R Z4952 u14 14) u78 78) u93 93),(R Z7159 u108 108)⟩,⟨(R u71 Z1175 71),Z3324,(R (R Z5419 u93 93) u100 100),(R (R Z7472 u80 80) u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z7772 u108 108),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1723,Z3732,Z6758⟩,⟨(R Z544 u76 76),Z2251,(R Z4508 u100 100),Z6873⟩,⟨(R Z966 u84 84),(R u62 Z2790 62),(R (R (R Z4983 u14 14) u78 78) u109 109),Z7227⟩,⟨(R u121 (R u90 Z1271 90) 121),Z3376,(R Z5448 u100 100),Z7516⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z7837 u108 108) u111 111),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1787,Z3861,Z6793⟩,⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R u121 Z2535 121),(R (R Z4772 u76 76) u100 100),(R Z6961 u28 28)⟩,⟨(R Z1047 u53 53),(R u121 Z2962 121),(R (R Z5042 u14 14) u78 78),Z7314⟩,⟨Z1391,Z3443,(R (R Z5588 u100 100) u106 106),Z7582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z7590 u28 28),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u90 Z1433 90),Z3471,(R Z5603 u102 102)⟩,⟨Z247,(R (R Z1816 u100 100) u103 103),Z3873,(R Z6802 u108 108)⟩,⟨(R u7 Z713 7),(R u121 Z2548 121),(R (R (R Z4814 u76 76) u93 93) u100 100),(R Z6988 u108 108)⟩,⟨Z1077,(R u62 (R u57 Z2971 57) 62),(R Z5089 u84 84),Z7325⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z7646 u28 28),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1585,Z3547,(R Z5777 u106 106)⟩,⟨(R u7 Z335 7),(R u7 Z1992 7),(R Z4014 u76 76),(R Z6826 u111 111)⟩,⟨(R u1 Z814 1),Z2626,(R (R (R Z4904 u14 14) u78 78) u84 84),Z7089⟩,⟨(R u7 Z1143 7),(R (R Z3097 u28 28) u64 64),(R (R Z5223 u93 93) u100 100),(R Z7412 u80 80)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7735 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u1 Z1663 1),Z3619,Z6742⟩,⟨(R (R Z461 u14 14) u26 26),Z2230,Z4348,Z6856⟩,⟨(R u90 Z908 90),Z2680,(R (R Z4964 u14 14) u78 78),Z7182⟩,⟨Z1203,Z3337,(R Z5426 u93 93),(R (R (R Z7484 u80 80) u108 108) u116 116)⟩⟩,⟨⟨⟨Z164,(R Z7784 u111 111),Z164,Z164⟩,(R (R (R Z1760 u100 100) u102 102) u106 106),Z3778,Z6768⟩,⟨Z553,Z2262,(R (R (R Z4734 u14 14) u76 76) u78 78),Z6901⟩,⟨Z973,(R u120 (R u117 Z2855 117) 120),(R (R (R Z4993 u14 14) u78 78) u100 100),(R Z7251 u28 28)⟩,⟨(R u90 Z1328 90),Z3388,(R (R Z5510 u93 93) u102 102),(R (R Z7529 u28 28) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7595 u28 28) u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1469 u61 61),Z3500,(R (R Z5663 u100 100) u106 106)⟩,⟨(R (R Z294 u72 72) u78 78),Z1822,Z3877,Z6807⟩,⟨(R u7 Z720 7),Z2576,(R (R (R Z4838 u76 76) u100 100) u102 102),(R Z7007 u116 116)⟩,⟨Z1082,(R u63 (R u57 Z3031 57) 63),(R (R (R Z5128 u84 84) u100 100) u106 106),Z7347⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7676 u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1603 u93 93) u127 127),Z3575,Z6714⟩,⟨(R u7 Z340 7),(R u57 Z2089 57),(R (R (R Z4074 u14 14) u78 78) u100 100),(R Z6837 u116 116)⟩,⟨(R u65 Z843 65),(R Z2660 u116 116),(R (R (R Z4915 u14 14) u78 78) u84 84),Z7122⟩,⟨(R u71 Z1161 71),(R u62 Z3188 62),(R (R Z5247 u100 100) u102 102),(R Z7438 u80 80)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7742 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z1694 65),Z3645,Z6750⟩,⟨Z514,(R Z2239 u108 108),(R Z4400 u93 93),(R Z6861 u116 116)⟩,⟨Z919,(R u117 Z2761 117),(R (R (R (R Z4969 u14 14) u78 78) u93 93) u106 106),(R (R Z7198 u80 80) u108 108)⟩,⟨(R u120 Z1217 120),Z3352,(R Z5433 u106 106),(R Z7497 u108 108)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z7799 u108 108),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,(R (R (R Z1764 u100 100) u102 102) u106 106),Z3830,(R Z6776 u111 111)⟩,⟨Z561,(R (R Z2316 u46 46) u61 61),(R (R (R (R Z4740 u14 14) u76 76) u78 78) u102 102),Z6911⟩,⟨Z980,(R u57 Z2945 57),(R (R (R (R Z5002 u14 14) u78 78) u102 102) u106 106),(R Z7280 u111 111)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z3415,(R Z5516 u93 93),Z7546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7603 u116 116),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u62 Z1515 62),Z3517,(R Z5696 u100 100)⟩,⟨(R u7 Z305 7),Z1832,Z3881,Z6812⟩,⟨(R u71 Z745 71),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z4844 u76 76) u100 100),(R Z7025 u116 116)⟩,⟨(R (R Z1124 u94 94) u118 118),(R u121 Z3048 121),(R (R Z5136 u84 84) u100 100),(R Z7373 u108 108)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7699,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1614,Z3593,Z6720⟩,⟨(R u1 Z392 1),Z2151,(R (R Z4116 u14 14) u78 78),(R Z6842 u28 28)⟩,⟨(R u65 Z851 65),(R Z2664 u116 116),(R (R (R Z4925 u14 14) u78 78) u100 100),Z7145⟩,⟨(R u71 Z1169 71),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5266 u102 102),(R (R Z7464 u80 80) u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z7757 u28 28) u116 116),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u65 Z1701 65),Z3708,Z6755⟩,⟨Z538,Z2245,Z4452,(R Z6870 u108 108)⟩,⟨Z943,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R Z4979 u14 14) u78 78) u100 100),(R Z7211 u108 108)⟩,⟨(R u57 Z1248 57),Z3359,Z5441,Z7506⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z7827 u108 108) u111 111),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1776,Z3858,(R Z6784 u80 80)⟩,⟨(R Z621 u14 14),(R u63 Z2417 63),(R (R (R Z4754 u76 76) u84 84) u93 93),(R Z6940 u80 80)⟩,⟨Z989,(R u121 Z2956 121),(R (R (R Z5015 u14 14) u78 78) u106 106),(R Z7301 u80 80)⟩,⟨(R Z1364 u28 28),Z3427,(R (R Z5536 u93 93) u102 102),Z7572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7628 u108 108) u116 116),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u63 Z1560 63),Z3524,(R (R Z5726 u102 102) u109 109)⟩,⟨(R u71 Z325 71),Z1893,(R (R (R Z3974 u14 14) u76 76) u78 78),Z6818⟩,⟨(R (R Z780 u14 14) u48 48),Z2613,(R (R (R Z4860 u76 76) u106 106) u109 109),(R Z7049 u108 108)⟩,⟨(R u7 Z1132 7),(R Z3069 u127 127),(R Z5185 u84 84),Z7387⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7719 u108 108),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1655 u80 80) u94 94) u128 128),Z3613,Z6731⟩,⟨(R u65 Z421 65),Z2194,(R Z4172 u84 84),Z6849⟩,⟨(R Z885 u26 26),Z2670,(R (R Z4953 u14 14) u78 78),(R (R Z7168 u108 108) u116 116)⟩,⟨Z1182,Z3325,(R (R Z5420 u93 93) u102 102),(R (R Z7475 u80 80) u108 108)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7776,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1724,Z3735,(R Z6760 u108 108)⟩,⟨Z547,Z2252,Z4676,(R (R Z6878 u108 108) u111 111)⟩,⟨(R Z967 u84 84),(R u62 Z2792 62),(R (R Z4985 u14 14) u78 78),Z7232⟩,⟨(R u121 Z1276 121),Z3378,(R Z5458 u102 102),(R Z7518 u108 108)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z7839 u108 108),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1788,Z3863,Z6794⟩,⟨(R (R Z651 u93 93) u109 109),(R u121 (R u117 Z2538 117) 121),(R (R Z4799 u76 76) u93 93),Z6965⟩,⟨(R Z1049 u53 53),(R u121 Z2963 121),(R (R Z5045 u14 14) u78 78),(R Z7318 u116 116)⟩,⟨Z1393,Z3445,(R Z5589 u100 100),(R Z7584 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z7591 u28 28),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R Z1445 u76 76) u84 84),Z3472,(R Z5608 u106 106)⟩,⟨(R Z268 u14 14),(R Z1817 u103 103),Z3874,(R Z6803 u111 111)⟩,⟨(R u7 Z714 7),(R u121 (R u117 Z2550 117) 121),(R (R Z4826 u76 76) u100 100),(R Z6992 u28 28)⟩,⟨Z1078,(R u63 (R u57 Z3019 57) 63),(R (R Z5102 u84 84) u93 93),Z7326⟩⟩,⟨⟨⟨Z35,Z7654,Z35,Z35⟩,(R Z1600 u93 93),Z3548,(R Z5823 u109 109)⟩,⟨(R u7 Z336 7),(R u7 Z1995 7),(R (R (R Z4052 u14 14) u78 78) u84 84),(R Z6829 u28 28)⟩,⟨(R u1 Z817 1),Z2629,(R (R (R (R Z4909 u14 14) u78 78) u84 84) u100 100),(R Z7097 u28 28)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R Z5224 u93 93) u102 102),(R (R Z7413 u28 28) u80 80)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7737 u28 28) u108 108),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u1 Z1672 1),Z3620,(R Z6744 u108 108)⟩,⟨(R Z462 u14 14),(R (R Z2236 u108 108) u111 111),Z4352,Z6857⟩,⟨(R u90 Z910 90),Z2681,(R (R (R Z4966 u14 14) u78 78) u93 93),(R Z7185 u111 111)⟩,⟨(R Z1205 u56 56),Z3339,(R Z5429 u93 93),Z7490⟩⟩,⟨⟨⟨Z165,(R Z7785 u116 116),Z165,Z165⟩,(R (R Z1761 u100 100) u102 102),Z3780,Z6770⟩,⟨Z555,(R Z2267 u48 48),(R (R (R (R Z4737 u14 14) u76 76) u78 78) u93 93),Z6903⟩,⟨Z974,(R u120 (R u104 Z2914 104) 120),(R (R (R Z4996 u14 14) u78 78) u100 100),Z7258⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z3390,(R (R Z5511 u93 93) u106 106),Z7533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7598,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1470 u61 61),Z3501,(R (R Z5670 u100 100) u106 106)⟩,⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z1826,Z3878,(R Z6808 u28 28)⟩,⟨(R u7 Z722 7),Z2581,(R (R (R Z4839 u76 76) u100 100) u106 106),Z7010⟩,⟨Z1088,(R u57 Z3033 57),(R (R Z5129 u84 84) u100 100),(R Z7356 u28 28)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7688 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1604 u127 127),Z3579,Z6715⟩,⟨(R u7 Z342 7),(R u57 Z2091 57),(R (R (R Z4076 u14 14) u78 78) u100 100),(R Z6839 u28 28)⟩,⟨(R u65 Z845 65),(R Z2661 u116 116),(R (R (R Z4919 u14 14) u78 78) u84 84),(R Z7128 u28 28)⟩,⟨(R u71 Z1163 71),(R u62 Z3192 62),(R Z5252 u100 100),(R (R Z7447 u28 28) u80 80)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z7744 u28 28) u108 108),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u65 Z1695 65),Z3647,Z6751⟩,⟨Z515,(R (R Z2240 u108 108) u111 111),(R Z4404 u93 93),(R Z6865 u108 108)⟩,⟨Z926,(R u117 Z2764 117),(R (R (R (R Z4971 u14 14) u78 78) u93 93) u109 109),Z7203⟩,⟨(R u120 Z1223 120),Z3353,Z5434,(R Z7498 u111 111)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z7801 u116 116),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,Z1765,Z3835,(R Z6779 u80 80)⟩,⟨Z564,Z2412,(R (R (R (R Z4741 u14 14) u76 76) u78 78) u106 106),Z6919⟩,⟨Z982,(R u57 Z2946 57),(R (R (R (R Z5004 u14 14) u78 78) u102 102) u109 109),(R Z7281 u116 116)⟩,⟨Z1341,Z3422,(R Z5519 u93 93),(R Z7555 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7608 u108 108),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1553,Z3519,(R Z5700 u100 100)⟩,⟨(R u7 Z306 7),Z1833,Z3882,(R Z6814 u108 108)⟩,⟨(R u71 Z748 71),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z4847 u76 76) u100 100),Z7026⟩,⟨(R (R Z1126 u94 94) u118 118),(R u121 Z3058 121),(R (R Z5170 u84 84) u109 109),(R Z7384 u108 108)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7706,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1628 u28 28) u64 64),Z3596,Z6722⟩,⟨(R u1 Z398 1),(R Z2157 u46 46),(R Z4132 u84 84),(R (R Z6844 u28 28) u108 108)⟩,⟨(R u65 Z853 65),Z2665,(R (R Z4931 u14 14) u78 78),(R Z7148 u108 108)⟩,⟨(R u71 Z1172 71),Z3317,(R Z5286 u109 109),(R Z7468 u80 80)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z7769,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u65 Z1703 65),Z3713,Z6756⟩,⟨(R Z540 u76 76),Z2246,(R (R Z4484 u100 100) u109 109),(R Z6871 u111 111)⟩,⟨Z961,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R Z4980 u14 14) u78 78) u102 102),(R Z7217 u28 28)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z3372,(R (R Z5443 u100 100) u102 102),(R Z7508 u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z7828 u108 108) u116 116),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1777,Z3859,(R Z6787 u80 80)⟩,⟨(R Z623 u14 14),Z2507,(R (R Z4755 u76 76) u84 84),Z6953⟩,⟨Z1023,(R u121 Z2957 121),(R (R (R Z5019 u14 14) u78 78) u106 106),Z7307⟩,⟨Z1372,Z3428,(R (R Z5540 u93 93) u102 102),(R Z7575 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7637,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u63 Z1566 63),Z3525,(R Z5738 u102 102)⟩,⟨(R u71 Z327 71),(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R Z4001 u76 76) u100 100),Z6820⟩,⟨(R (R Z781 u14 14) u48 48),Z2617,(R (R Z4866 u76 76) u106 106),Z7062⟩,⟨(R u7 Z1135 7),Z3071,(R Z5210 u100 100),(R Z7398 u80 80)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7721 u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1656 u80 80) u94 94) u128 128),Z3614,(R Z6733 u80 80)⟩,⟨(R u65 Z422 65),Z2196,(R Z4184 u84 84),Z6850⟩,⟨(R u90 Z895 90),Z2674,(R (R (R Z4954 u14 14) u78 78) u100 100),Z7174⟩,⟨Z1187,Z3326,(R (R Z5421 u93 93) u106 106),(R (R Z7476 u80 80) u111 111)⟩⟩,⟨⟨⟨Z161,(R Z7778 u108 108),Z161,Z161⟩,Z1726,Z3756,(R Z6761 u111 111)⟩,⟨Z548,Z2256,Z4688,(R (R Z6879 u108 108) u116 116)⟩,⟨(R Z968 u84 84),Z2825,(R (R Z4989 u14 14) u78 78),Z7242⟩,⟨(R u121 Z1277 121),Z3382,(R Z5462 u102 102),(R Z7520 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1791,Z3864,Z6795⟩,⟨Z705,(R u121 Z2541 121),(R Z4800 u76 76),Z6976⟩,⟨(R u117 Z1056 117),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5049 u14 14) u78 78),Z7320⟩,⟨(R u90 Z1421 90),Z3446,(R Z5592 u100 100),(R Z7586 u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13618 ok13618)
