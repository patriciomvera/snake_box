import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s31864 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116553870016523) (lf 57349) (lf 57349)) (node (lf 2886000675) (lf 704552) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 675614717875765256) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411994831) (lf 8191327250706466537534) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 900799099506311300) (lf 16644104312) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062946280693907596) (lf 128654404042796) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569875) (lf 7969669056758351577100) (lf 14698569875) (lf 14698569875)) (lf 2105593)) (node (node (lf 10805715081) (lf 136347495612440) (lf 10805715081) (lf 10805715081)) (node (lf 1107989974220062870) (lf 8634058116775067467840) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 990912328639266970) (lf 7969885233938512265236) (lf 990912328639266970) (lf 990912328639266970)) (lf 3391789)) (node (node (lf 14698143899) (lf 8412670146501176623132) (lf 14698143899) (lf 14698143899)) (node (lf 46734412161093) (lf 136353669906516) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726941351) (lf 7969849211738563002400) (lf 135805726941351) (lf 135805726941351)) (lf 3408231))) (node (node (node (lf 1335429) (lf 11543085067) (lf 1335429) (lf 1335429)) (node (lf 25841275035683) (lf 1117021358502264872) (lf 25841275035683) (lf 25841275035683)) (node (lf 51132458688525) (lf 747672311913824264) (lf 51132458688525) (lf 51132458688525)) (node (lf 811059) (lf 999917871512141912) (lf 811059) (lf 811059))) (node (node (lf 81000834017446539126980612) (lf 1116978477548142616) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 8412616117599299239990) (lf 11745452199) (lf 11745452199)) (node (lf 121510330671253) (lf 828755799320117260) (lf 121510330671253) (lf 121510330671253)) (lf 3211529)) (node (node (lf 14161240211) (lf 981870486713860124) (lf 14161240211) (lf 14161240211)) (node (lf 4362592311) (lf 8634031099575349706824) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 6494001593950499291158) (lf 1826911) (lf 1826911)) (lf 3375425)) (node (node (lf 86322065875085) (lf 8634103132980131954716) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377247941) (lf 1117019159478976598) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731139051561) (lf 891813892429758502) (lf 57731139051561) (lf 57731139051561)) (lf 3424627))) (node (node (node (lf 1409392645) (lf 981896874993221643) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 8486367059599694495788) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 8191210127429340741640) (lf 5302214727) (lf 5302214727)) (lf 974935)) (node (node (lf 253963) (lf 900819985864507416) (lf 253963) (lf 253963)) (node (lf 11215908654132681310224) (lf 119858981978166) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48934106603545) (lf 7453376395475658784780) (lf 48934106603545) (lf 48934106603545)) (lf 3162391)) (node (node (lf 84023517438318590189256710) (lf 9150359765465805717532) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1441187619047702576) (lf 8412670172889455689804) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6913024035) (lf 855766399552307222) (lf 6913024035) (lf 6913024035)) (lf 3162443)) (node (node (lf 6375612447) (lf 981884780365135912) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768159698950) (lf 9150621013826612281444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071986469458690250) (lf 8781650069469870669862) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3506557))) (node (node (node (lf 319495) (lf 125351037157387) (lf 319495) (lf 319495)) (node (lf 15772016811) (lf 9150503889449974857772) (lf 15772016811) (lf 15772016811)) (node (lf 13893214409) (lf 5534689831825006821388) (lf 13893214409) (lf 13893214409)) (lf 140754200477912)) (node (node (lf 1695879) (lf 1053952271081603096) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578646) (lf 9150485886046581620800) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 828750302298767380) (lf 1794139) (lf 1794139)) (lf 3522845)) (node (node (lf 48930482233365) (lf 8633941003393546321948) (lf 48930482233365) (lf 48930482233365)) (node (lf 1153027619828400288) (lf 8486529206778466173004) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 13134604257418382426180) (lf 7969876230037792391194) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3178841)) (node (node (lf 14966841503) (lf 13422362664) (lf 14966841503) (lf 14966841503)) (node (lf 48933166948361) (lf 6493920521460625080328) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941733) (lf 999895881279586352) (lf 1941733) (lf 1941733)) (lf 1105944)))) (node (node (node (node (lf 548869) (lf 1105960) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 1026940568519524392) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 828750301493461000) (lf 120410282221763) (lf 120410282221763)) (node (lf 2105583) (lf 891820485338775620) (lf 2105583) (lf 2105583))) (node (node (lf 106507) (lf 1053967664244621323) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 9150611975841031946284) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400632900) (lf 7305604284502109274124) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3195139)) (node (node (lf 1319057) (lf 1053962166686400536) (lf 1319057) (lf 1319057)) (node (lf 16711688377) (lf 128655746220096) (lf 16711688377) (lf 16711688377)) (node (lf 6241869901) (lf 8191327227616722354196) (lf 6241869901) (lf 6241869901)) (lf 3178801)) (node (node (lf 18143888236565) (lf 10469687324) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926090784102505085681668) (lf 8634112170965712289876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108016365720846502) (lf 891800694129475616) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342697))) (node (node (node (lf 1597575) (lf 12214255627) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 8043600165833586163756) (lf 56628540153895) (lf 56628540153895)) (node (lf 12249124504285601103884) (lf 7969786148149640167432) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 2023635)) (node (node (lf 95118293049477) (lf 119852807553048) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452263) (lf 8412634131997808754742) (lf 16040452263) (lf 16040452263)) (node (lf 990909030104334484) (lf 765688909446594572) (lf 990909030104334484) (lf 990909030104334484)) (lf 3326217)) (node (node (lf 10537312403) (lf 1053928081825529884) (lf 10537312403) (lf 10537312403)) (node (lf 12953575607) (lf 1053952271081717832) (lf 12953575607) (lf 12953575607)) (node (lf 6376054815) (lf 7969741119849947774998) (lf 6376054815) (lf 6376054815)) (lf 3506497)) (node (node (lf 121506840682645) (lf 900814488306286632) (lf 121506840682645) (lf 121506840682645)) (node (lf 8412670172896167502018) (lf 136354072559706) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925227) (lf 101166210678822) (lf 1925227) (lf 1925227)) (lf 3424633))) (node (node (node (lf 10000343173) (lf 1026932871938015243) (lf 10000343173) (lf 10000343173)) (node (lf 1333122667527872550) (lf 900814489246040108) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 7449731143) (lf 882780300735184904) (lf 7449731143) (lf 7449731143)) (lf 16712130791)) (node (node (lf 647215) (lf 1053942375476805656) (lf 647215) (lf 647215)) (node (lf 11879686289) (lf 125356540198966) (lf 11879686289) (lf 11879686289)) (node (lf 66526426865737) (lf 909804097522712588) (lf 66526426865737) (lf 66526426865737)) (lf 3293463)) (node (node (lf 819742003734659206) (lf 8043600157037493141532) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691389105) (lf 1026932871938097228) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 891795196571336726) (lf 15369789603) (lf 15369789603)) (lf 3391821)) (node (node (lf 4228112407) (lf 1116992771199516712) (lf 4228112407) (lf 4228112407)) (node (lf 8486430125394151096454) (lf 5460866824533992112136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071985919098699946) (lf 909820590197129258) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3408255))) (node (node (node (lf 1368199) (lf 14630469643) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 8486457131592242069548) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758963857) (lf 6272559594774731063308) (lf 13758963857) (lf 13758963857)) (lf 893021)) (node (node (lf 7600842271574581133446) (lf 13690830872) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091735) (lf 8486421113790339317824) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287955625000986) (lf 6494001592850987663380) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3211559)) (node (node (lf 1269787) (lf 8043681221830785957916) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 9150639015030982262860) (lf 5033746499) (lf 5033746499)) (node (lf 129757741859012) (lf 7305658338692754096160) (lf 129757741859012) (lf 129757741859012)) (lf 3473755)) (node (node (lf 35736342732825) (lf 954875276826345512) (lf 35736342732825) (lf 35736342732825)) (node (lf 119310502125765) (lf 7453151213295266594824) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906480301) (lf 891820490707484740) (lf 15906480301) (lf 15906480301)) (lf 954848891969896476)))) (node (node (node (node (lf 548875) (lf 126452897726504) (lf 548875) (lf 548875)) (node (lf 15369347235) (lf 15301640232) (lf 15369347235) (lf 15369347235)) (node (lf 129207314768067) (lf 7969714090555602108424) (lf 129207314768067) (lf 129207314768067)) (node (lf 140753462198448) (lf 999906876395864132) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1155211) (lf 864776894657298456) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 8043645207327418089526) (lf 7449468971) (lf 7449468971)) (node (lf 121510599237843) (lf 7453205258689818394636) (lf 121510599237843) (lf 121510599237843)) (lf 3285391)) (node (node (lf 1812111379) (lf 16643981336) (lf 1812111379) (lf 1812111379)) (node (lf 1556634) (lf 9150611986836148224064) (lf 1556634) (lf 1556634)) (node (lf 6241755165) (lf 6125039690877872898070) (lf 6241755165) (lf 6241755165)) (lf 3326257)) (node (node (lf 51129505521677) (lf 8486484144393913319452) (lf 51129505521677) (lf 51129505521677)) (node (lf 117111747289283) (lf 1035947767908483158) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755045) (lf 8781623044573571514400) (lf 66527500755045) (lf 66527500755045)) (lf 3457387))) (node (node (node (lf 1335443) (lf 12886007872) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 9150404810258172526636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 882806691161735176) (lf 112713566560397) (lf 112713566560397)) (lf 958565)) (node (node (lf 6346382602072256233604) (lf 864785690750451736) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416622125) (lf 116560447045686) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106488855) (lf 7969786150348663422988) (lf 48934106488855) (lf 48934106488855)) (lf 3260685)) (node (node (lf 117108525670533) (lf 7527046286976412385308) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691372703) (lf 128656283091016) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610177917086) (lf 792716004769005590) (lf 122610177917086) (lf 122610177917086)) (lf 3195205)) (node (node (lf 990879889489084564) (lf 11543085096) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8412670172895966150788) (lf 8634112174264247173210) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13355938164705535475754) (lf 7305793449980110340134) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3539321))) (node (node (node (lf 1155205) (lf 14228217940) (lf 1155205) (lf 1155205)) (node (lf 90068884478223274941366282) (lf 8486403088396713525292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1827023) (lf 891787499989942280) (lf 1827023) (lf 1827023)) (lf 2039929)) (node (node (lf 1302673) (lf 981890277923356696) (lf 1302673) (lf 1302673)) (node (lf 3691405331) (lf 8634103147273783115830) (lf 3691405331) (lf 3691405331)) (node (lf 12691760790363645214744) (lf 6124994653782087483412) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3522841)) (node (node (lf 819742003734659206) (lf 7379562406379015110684) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 141300197744801) (lf 119860458373196) (lf 141300197744801) (lf 141300197744801)) (node (lf 15772442819) (lf 999881587628425238) (lf 15772442819) (lf 15772442819)) (lf 3391829)) (node (node (lf 10805829783) (lf 12885426216) (lf 10805829783) (lf 10805829783)) (node (lf 1646665) (lf 6493884492663606050824) (lf 1646665) (lf 1646665)) (node (lf 7315742765) (lf 972878686393663536) (lf 7315742765) (lf 7315742765)) (lf 3539327))) (node (node (node (lf 40134926016521) (lf 15301927012) (lf 40134926016521) (lf 40134926016521)) (node (lf 90673421238059478307651596) (lf 1116987273641639980) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728595) (lf 7231790286609372577804) (lf 1728595) (lf 1728595)) (lf 2105581)) (node (node (lf 3288473613) (lf 14227767320) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669463) (lf 8043735284817523802176) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733439131) (lf 792714905257377812) (lf 121510733439131) (lf 121510733439131)) (lf 3326247)) (node (node (lf 87421711769747) (lf 9150485866255372320796) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235326147) (lf 1117009263874195540) (lf 15235326147) (lf 15235326147)) (node (lf 57731273252903) (lf 7305703374689027883040) (lf 57731273252903) (lf 57731273252903)) (lf 3514795)) (node (node (lf 106113677910173) (lf 1035940071326973992) (lf 106113677910173) (lf 106113677910173)) (node (lf 14564270277) (lf 6124994647185017716744) (lf 14564270277) (lf 14564270277)) (node (lf 7449927759) (lf 108864000032838) (lf 7449927759) (lf 7449927759)) (lf 10469212171)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918828887084204043) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369347205) (lf 1035953265466703912) (lf 15369347205) (lf 15369347205)) (node (lf 8634058123378647646346) (lf 7231871349203642138632) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974947) (lf 999907975907491910) (lf 974947) (lf 974947))) (node (node (lf 1155085) (lf 85767678558232) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 9150449851752004452406) (lf 11879702699) (lf 11879702699)) (node (lf 117112149942421) (lf 7305658327697637818380) (lf 117112149942421) (lf 117112149942421)) (lf 3449251)) (node (node (lf 10403094675) (lf 900805692213231644) (lf 10403094675) (lf 10403094675)) (node (lf 4362575917) (lf 8633995070778330677320) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 7231844335302459260950) (lf 14832804045) (lf 14832804045)) (lf 3244351)) (node (node (lf 85837127663781805736230924) (lf 126454307012636) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125907840344261) (lf 16643981398) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500754985) (lf 7969786164642314584102) (lf 66527500754985) (lf 66527500754985)) (lf 3309935))) (node (node (node (lf 1089541) (lf 13422878792) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 864785692227010604) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832738445) (lf 999900281473581064) (lf 14832738445) (lf 14832738445)) (lf 8121147495)) (node (node (lf 7527046286980775231620) (lf 981879282806915096) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416572945) (lf 981884780365398070) (lf 35737416572945) (lf 35737416572945)) (node (lf 103367511405016791359471638) (lf 101164465848332) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3244303)) (node (node (lf 1237015) (lf 94568469331996) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 9150611991234194735176) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 972878684648833046) (lf 6913040483) (lf 6913040483)) (lf 3227975)) (node (node (lf 1302559) (lf 1116987273641295912) (lf 1302559) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 128658296356966) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411962059) (lf 891803992664358950) (lf 131407411962059) (lf 131407411962059)) (lf 3391869))) (node (node (node (lf 1613957) (lf 1117009265149542484) (lf 1613957) (lf 1613957)) (node (lf 11611234467) (lf 8043699245025388494892) (lf 11611234467) (lf 11611234467)) (node (lf 16040714443) (lf 972852293282758664) (lf 16040714443) (lf 16040714443)) (lf 1693419988130267224)) (node (node (lf 1433739) (lf 1053947873035026456) (lf 1433739) (lf 1433739)) (node (lf 34638307680279) (lf 109964048269376) (lf 34638307680279) (lf 34638307680279)) (node (lf 16644776148) (lf 7969669061156398088212) (lf 16644776148) (lf 16644776148)) (lf 3277083)) (node (node (lf 18143619768329) (lf 8043645193033766928412) (lf 18143619768329) (lf 18143619768329)) (node (lf 869299194036617376) (lf 125358016593996) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 59930430971973) (lf 828753601236353050) (lf 59930430971973) (lf 59930430971973)) (lf 3539285)) (node (node (lf 12819095707) (lf 1116998268757737512) (lf 12819095707) (lf 12819095707)) (node (lf 57730333745223) (lf 5534689829625983565832) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941739) (lf 891809490222497840) (lf 1941739) (lf 1941739)) (lf 100064618266648))) (node (node (node (lf 79791760605864921497911300) (lf 15435874315) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611234445) (lf 8634058105779951190060) (lf 11611234445) (lf 11611234445)) (node (lf 14698586323) (lf 8191020978444014092300) (lf 14698586323) (lf 14698586323)) (lf 7449862207)) (node (node (lf 9731940489) (lf 1117009263874179096) (lf 9731940489) (lf 9731940489)) (node (lf 855785096552431766) (lf 1026926274868330560) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 120410684874907) (lf 101165002719252) (lf 120410684874907) (lf 120410684874907)) (lf 3195179)) (node (node (lf 120407060603027) (lf 8633995046589074866204) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 8634058127770183745620) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 972878685319921696) (lf 131407143526599) (lf 131407143526599)) (lf 3457381)) (node (node (lf 864779649745649808) (lf 1026937269984591912) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 972888033719779464) (lf 7231799291609604079624) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943823) (lf 118759604682840) (lf 16040943823) (lf 16040943823)) (lf 94560953106443))))) (node (node (node (node (node (lf 90117) (lf 9060401192) (lf 90117) (lf 90117)) (node (lf 1368227) (lf 128649974693928) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 828747002958528520) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411994799) (lf 972881980096708670) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 900799099506311300) (lf 16643981323) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 136350985551916) (lf 1433647) (lf 1433647)) (node (lf 981901281160872082) (lf 675616916899020812) (lf 981901281160872082) (lf 981901281160872082)) (lf 17249018049)) (node (node (lf 11879456905) (lf 14630469656) (lf 11879456905) (lf 11879456905)) (node (lf 12953526455) (lf 9150566950839874437184) (lf 12953526455) (lf 12953526455)) (node (lf 999919527894007962) (lf 8191246162823429537812) (lf 999919527894007962) (lf 999919527894007962)) (lf 3440941)) (node (node (lf 14698111123) (lf 8486457122796149047324) (lf 14698111123) (lf 14698111123)) (node (lf 55530505183301) (lf 8486529211176512684116) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143297191) (lf 7305793446681575456800) (lf 131407143297191) (lf 131407143297191)) (lf 3424615))) (node (node (node (lf 1597573) (lf 1026915279751708683) (lf 1597573) (lf 1597573)) (node (lf 30239321546787) (lf 7084369473998944649260) (lf 30239321546787) (lf 30239321546787)) (node (lf 59928551710733) (lf 828755799051681800) (lf 59928551710733) (lf 59928551710733)) (node (lf 679987) (lf 1071975465952804952) (lf 679987) (lf 679987))) (node (node (lf 81000834017453136398098442) (lf 109955994943512) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819226795) (lf 8486403093894271664182) (lf 12819226795) (lf 12819226795)) (node (lf 990910679573217476) (lf 7010528436916257636364) (lf 990910679573217476) (lf 990910679573217476)) (lf 3227913)) (node (node (lf 945840594210685075) (lf 10469310492) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 4362592287) (lf 9150539933640156676168) (lf 4362592287) (lf 4362592287)) (node (lf 6376087639) (lf 828753600967917590) (lf 6376087639) (lf 6376087639)) (lf 3408193)) (node (node (lf 121506572230805) (lf 8634112140179386712092) (lf 121506572230805) (lf 121506572230805)) (node (lf 117111747289221) (lf 125358956118106) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500509225) (lf 909828290939273254) (lf 66527500509225) (lf 66527500509225)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 13691314252) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128487) (lf 8633941012189639344172) (lf 57727649128487) (lf 57727649128487)) (node (lf 6375989323) (lf 855758702970912776) (lf 6375989323) (lf 6375989323)) (lf 974903)) (node (node (lf 385035) (lf 981884780365135896) (lf 385035) (lf 385035)) (node (lf 11879702701) (lf 8412697182392592056374) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882121) (lf 8191246158425383026700) (lf 66526426882121) (lf 66526426882121)) (lf 3211543)) (node (node (lf 84023517546408279848181766) (lf 7084369465202851627036) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1441187619047702560) (lf 8486457149184428113996) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15504023779) (lf 7305793441184017317910) (lf 15504023779) (lf 15504023779)) (lf 3195211)) (node (node (lf 2080595991) (lf 12214255656) (lf 2080595991) (lf 2080595991)) (node (lf 127007083520195) (lf 9150639028225121796196) (lf 127007083520195) (lf 127007083520195)) (node (lf 1071986469458690218) (lf 999900283755282474) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3539325))) (node (node (node (lf 581639) (lf 126452897726550) (lf 581639) (lf 581639)) (node (lf 15771984035) (lf 8043735273822407524396) (lf 15771984035) (lf 15771984035)) (node (lf 1695949) (lf 5682263784414951669772) (lf 1695949) (lf 1695949)) (lf 140754200477880)) (node (node (lf 1433759) (lf 1117002666804314136) (lf 1433759) (lf 1433759)) (node (lf 11437512780695877238806) (lf 8043699256020504772672) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909905995) (lf 7305631310497920057364) (lf 52232909905995) (lf 52232909905995)) (lf 3244321)) (node (node (lf 48929945329673) (lf 9150449837458353291292) (lf 48929945329673) (lf 48929945329673)) (node (lf 1597507) (lf 8634103159368411021388) (lf 1597507) (lf 1597507)) (node (lf 13134604257418583777348) (lf 8191327230915257237530) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3359067)) (node (node (lf 1318945) (lf 1026930672914726952) (lf 1318945) (lf 1318945)) (node (lf 57729259970569) (lf 828743704423596040) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941709) (lf 972881985465417790) (lf 1941709) (lf 1941709)) (lf 196619)))) (node (node (node (node (lf 548871) (lf 327691) (lf 548871) (lf 548871)) (node (lf 15235080355) (lf 1035947767908483112) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 7010483398720960593928) (lf 129206375243971) (lf 129206375243971)) (node (lf 1958065) (lf 8781541999571487998020) (lf 1958065) (lf 1958065))) (node (node (lf 221195) (lf 1117019160485757030) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 8634112148975479734316) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400632852) (lf 7453178237092054122508) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3219847)) (node (node (lf 1450129) (lf 15301640216) (lf 1450129) (lf 1450129)) (node (lf 136352328261814) (lf 136352327729216) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869853) (lf 972858890352525332) (lf 6241869853) (lf 6241869853)) (lf 3211569)) (node (node (lf 18143888236557) (lf 1116978477548617756) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926681079912863791333380) (lf 9150621005030519259220) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1071983720075411622) (lf 8191264183819008819232) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359083))) (node (node (node (lf 1204363) (lf 1026920777309929483) (lf 1204363) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 100067101294636) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980293) (lf 8191147077034557440008) (lf 13758980293) (lf 13758980293)) (lf 1859795)) (node (node (lf 112710479093893) (lf 327704) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040583343) (lf 8486421108292781178934) (lf 16040583343) (lf 16040583343)) (node (lf 990910679573102740) (lf 8781415867995595816972) (lf 990910679573102740) (lf 990910679573102740)) (lf 3178765)) (node (node (lf 117108525670547) (lf 1116978477548240924) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953575599) (lf 119860189937736) (lf 12953575599) (lf 12953575599)) (node (lf 14967062734) (lf 8191102048734865047574) (lf 14967062734) (lf 14967062734)) (lf 3522881)) (node (node (lf 121506840682637) (lf 918828887084204072) (lf 121506840682637) (lf 121506840682637)) (node (lf 7822338331541218279556) (lf 8486529214475047567450) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61030076801099) (lf 1071957877524906022) (lf 61030076801099) (lf 61030076801099)) (lf 3449251))) (node (node (node (lf 1122437) (lf 1053954470104891403) (lf 1122437) (lf 1122437)) (node (lf 1333122667058085896) (lf 8043681230626878980140) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 7449862223) (lf 8781532959386884407304) (lf 7449862223) (lf 7449862223)) (lf 16712130743)) (node (node (lf 81605370723245044590002182) (lf 900825483422728216) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460881) (lf 126456051843126) (lf 12953460881) (lf 12953460881)) (node (lf 48933972287513) (lf 972854492306014220) (lf 48933972287513) (lf 48933972287513)) (lf 3326231)) (node (node (lf 86871553228934) (lf 100066027552796) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691389089) (lf 1035940071327055948) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772475619) (lf 8191264178321450680342) (lf 15772475619) (lf 15772475619)) (lf 3457357)) (node (node (lf 6375596055) (lf 900825483422728232) (lf 6375596055) (lf 6375596055)) (node (lf 1035937878814244998) (lf 5534653800828964536328) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941613) (lf 972870984980430890) (lf 1941613) (lf 1941613)) (lf 3441023))) (node (node (node (lf 1630343) (lf 14630871130) (lf 1630343) (lf 1630343)) (node (lf 33538393350157) (lf 8634031084182186917932) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679505) (lf 6493920523659648335884) (lf 1679505) (lf 1679505)) (lf 892989)) (node (node (lf 1187857) (lf 1026932871938015256) (lf 1187857) (lf 1187857)) (node (lf 135802505339063) (lf 8633995066380284166208) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765570287955624935450) (lf 828753600833699860) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3227943)) (node (node (lf 10404098780955983101962) (lf 109961632350236) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 13356277955) (lf 14227783764) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 8191102054232423186464) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 35736342732817) (lf 981896874993221672) (lf 35736342732817) (lf 35736342732817)) (node (lf 14564270279) (lf 7969660047360073564168) (lf 14564270279) (lf 14564270279)) (node (lf 1957999) (lf 972885284000301124) (lf 1957999) (lf 1957999)) (lf 954848888546885643)))) (node (node (node (node (lf 286739) (lf 136348502523944) (lf 286739) (lf 286739)) (node (lf 1876131) (lf 15435874344) (lf 1876131) (lf 1876131)) (node (lf 8043708269824413548682) (lf 8191075019440519381000) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 958563) (lf 909835983359918150) (lf 958563) (lf 958563))) (node (node (lf 1269899) (lf 900805692213133336) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 105565330604086) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530437) (lf 7969714092754625363980) (lf 119311307530437) (lf 119311307530437)) (lf 3318163)) (node (node (lf 1812127763) (lf 1053967664244621336) (lf 1812127763) (lf 1812127763)) (node (lf 12752076954) (lf 112163608428616) (lf 12752076954) (lf 12752076954)) (node (lf 14832853205) (lf 6493974572352735019030) (lf 14832853205) (lf 14832853205)) (lf 3359031)) (node (node (lf 85837127663781805736280084) (lf 8634058096983858167836) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125907840311491) (lf 15301640278) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498697) (lf 999887085186564128) (lf 57731273498697) (lf 57731273498697)) (lf 3506539))) (node (node (node (lf 1597587) (lf 12885426187) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 7379562415175108132908) (lf 127005875298467) (lf 127005875298467)) (node (lf 14832738501) (lf 891813890416492552) (lf 14832738501) (lf 14832738501)) (lf 958549)) (node (node (lf 7526974222789667537028) (lf 900814488306286616) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416622121) (lf 8412670160794827784246) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232641372183) (lf 792710507210866700) (lf 52232641372183) (lf 52232641372183)) (lf 3293453)) (node (node (lf 14295474325) (lf 7822194192156302082076) (lf 14295474325) (lf 14295474325)) (node (lf 12819292335) (lf 136352864600136) (lf 12819292335) (lf 12819292335)) (node (lf 14966964382) (lf 855785094336987158) (lf 14966964382) (lf 14966964382)) (lf 3342661)) (node (node (lf 990879889489084556) (lf 1026915279751708712) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412670172896167501956) (lf 126459138850916) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13355938164705535279146) (lf 7969876236634862157862) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 1026937269984591883) (lf 13221601413) (lf 13221601413)) (node (lf 10994736874783047434250) (lf 8633977040986658373676) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1958095) (lf 8781541966586139164680) (lf 1958095) (lf 1958095)) (lf 13872496543863466164312)) (node (node (lf 1433745) (lf 12885426200) (lf 1433745) (lf 1433745)) (node (lf 1515669) (lf 9150639002936354357302) (lf 1515669) (lf 1515669)) (node (lf 136903762026697) (lf 6493929535256949604372) (lf 136903762026697) (lf 136903762026697)) (lf 3162395)) (node (node (lf 18143619768341) (lf 7527136358968959959068) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288670369) (lf 8412697194487219961932) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772442787) (lf 1071939182069088278) (lf 15772442787) (lf 15772442787)) (lf 3424597)) (node (node (lf 12819112095) (lf 1026926274868150312) (lf 12819112095) (lf 12819112095)) (node (lf 48933166964805) (lf 828739306377019400) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693645) (lf 999900284157935664) (lf 7315693645) (lf 7315693645)) (lf 85770966892555))) (node (node (node (lf 40134926082057) (lf 15301640203) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532865973856059404) (lf 119858310889516) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5839167571) (lf 7305577262904345001996) (lf 5839167571) (lf 5839167571)) (lf 2105565)) (node (node (lf 2214731785) (lf 1026937269984591896) (lf 2214731785) (lf 2214731785)) (node (lf 105015642742935) (lf 116561118134336) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510733373595) (lf 855785094202769428) (lf 121510733373595) (lf 121510733373595)) (lf 3424553)) (node (node (lf 10671595675) (lf 112160655638556) (lf 10671595675) (lf 10671595675)) (node (lf 13624729795) (lf 119860995244116) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 792721502327144480) (lf 61029808136231) (lf 61029808136231)) (lf 3375461)) (node (node (lf 864779649745649808) (lf 1053954470104891432) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13490495625) (lf 6493929528659879837704) (lf 13490495625) (lf 13490495625)) (node (lf 7449927727) (lf 1071965575314260038) (lf 7449927727) (lf 7449927727)) (lf 10470121500)))) (node (node (node (node (lf 1106053) (lf 954857684640038923) (lf 1106053) (lf 1106053)) (node (lf 1876101) (lf 1053967664244621352) (lf 1876101) (lf 1876101)) (node (lf 8634058124478159274122) (lf 7305658325498614562824) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974931) (lf 8781650087062056714310) (lf 974931) (lf 974931))) (node (node (lf 42334217805837) (lf 981870486713761816) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 7527172402059630149686) (lf 11879702695) (lf 11879702695)) (node (lf 121510599237829) (lf 7969741114352389636108) (lf 121510599237829) (lf 121510599237829)) (lf 3514795)) (node (node (lf 14161191059) (lf 918820090991149084) (lf 14161191059) (lf 14161191059)) (node (lf 4362575901) (lf 116561655005256) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 7305631311597431685142) (lf 14832803997) (lf 14832803997)) (lf 3277119)) (node (node (lf 88521223397525) (lf 128653330300956) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377215173) (lf 1035953265466703958) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273269289) (lf 8191147093527231856678) (lf 57731273269289) (lf 57731273269289)) (lf 3342703))) (node (node (node (lf 872488965) (lf 1117002667811340360) (lf 872488965) (lf 872488965)) (node (lf 1035927981061849222) (lf 8043645201829859950636) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906480269) (lf 101164197412872) (lf 15906480269) (lf 15906480269)) (lf 8121147479)) (node (node (lf 139275) (lf 11543085080) (lf 139275) (lf 139275)) (node (lf 91880723694654925561987088) (lf 12214517814) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1777753) (lf 7453340366678639755276) (lf 1777753) (lf 1777753)) (lf 3260687)) (node (node (lf 30238650343447) (lf 8412490002516081475612) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738356260897) (lf 9150620998433449492552) (lf 35738356260897) (lf 35738356260897)) (node (lf 7181475939) (lf 999900282413105174) (lf 7181475939) (lf 7181475939)) (lf 3260743)) (node (node (lf 2214846491) (lf 900819985864507432) (lf 2214846491) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 136354877866086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411962027) (lf 8191327237512327004198) (lf 131407411962027) (lf 131407411962027)) (lf 3416479))) (node (node (node (lf 1105927) (lf 1106006) (lf 1105927) (lf 1105927)) (node (lf 129204227498147) (lf 112161729380396) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972615) (lf 8781623031379431981064) (lf 14966972615) (lf 14966972615)) (lf 141303956299961)) (node (node (lf 1695883) (lf 918844280247222296) (lf 1695883) (lf 1695883)) (node (lf 34638307581975) (lf 8412616123096857378880) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354006204616) (lf 675621314945531924) (lf 136354006204616) (lf 136354006204616)) (lf 3293467)) (node (node (lf 48930482233367) (lf 105563585773596) (lf 48930482233367) (lf 48930482233367)) (node (lf 1153027620231119024) (lf 126457528238156) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 107598678076773038304280644) (lf 909828290133966874) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359063)) (node (node (lf 14966579355) (lf 918844280247222312) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964745) (lf 5682263782215928414216) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726117) (lf 8191327243009885143088) (lf 15906726117) (lf 15906726117)) (lf 109960223064088))) (node (node (node (lf 79791760605869319544422404) (lf 15704342535) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15906218155) (lf 9150566939844758159404) (lf 15906218155) (lf 15906218155)) (node (lf 14295916739) (lf 666609717644263436) (lf 14295916739) (lf 14295916739)) (lf 210014640652382)) (node (node (lf 10805715085) (lf 704536) (lf 10805715085) (lf 10805715085)) (node (lf 1107989974287311014) (lf 119859653066816) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 999920078253867210) (lf 7305793440084505690132) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244331)) (node (node (lf 14698127515) (lf 9150503880653881835548) (lf 14698127515) (lf 14698127515)) (node (lf 15235375299) (lf 125358553464916) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 999900283084193824) (lf 131407143526567) (lf 131407143526567)) (lf 3506533)) (node (node (lf 105563922088080) (lf 1035944469373550632) (lf 105563922088080) (lf 105563922088080)) (node (lf 1663051) (lf 7305586267904576503816) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 122058139566174) (lf 16040943791) (lf 16040943791)) (lf 100064618266664))))) (node (node (node (node (node (lf 155653) (lf 119852807553035) (lf 155653) (lf 155653)) (node (lf 1400995) (lf 136347495612456) (lf 1400995) (lf 1400995)) (node (lf 120410416455883) (lf 6125039683181291503624) (lf 120410416455883) (lf 120410416455883)) (node (lf 1076488969238724782) (lf 7453376426261984362564) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 109960357789828) (lf 16644137080) (lf 109960357789828) (lf 109960357789828)) (node (lf 3288719403) (lf 8486529189186280128556) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 6272586616372495335436) (lf 1744981) (lf 1744981)) (lf 2105537)) (node (node (lf 1187977) (lf 1026940568519524376) (lf 1187977) (lf 1187977)) (node (lf 16711622839) (lf 125357211287616) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 891794097059708948) (lf 1810525) (lf 1810525)) (lf 3457325)) (node (node (lf 8043492070650799079562) (lf 8634031075386093895708) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042054213) (lf 8634103163766457532500) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805189808295) (lf 7969876233336327274528) (lf 135805189808295) (lf 135805189808295)) (lf 3457383))) (node (node (node (lf 1204359) (lf 954863182198259723) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 7379517379178834346028) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458639373) (lf 828759097586614280) (lf 51132458639373) (lf 51132458639373)) (node (lf 13651122103079349665842) (lf 1071978764487688286) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 95118293082253) (lf 112155286634520) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452267) (lf 8043699250522946633782) (lf 16040452267) (lf 16040452267)) (node (lf 990910679573217428) (lf 7453250294686092181516) (lf 990910679573217428) (lf 990910679573217428)) (lf 3260681)) (node (node (lf 1220629) (lf 1026906483658653724) (lf 1220629) (lf 1220629)) (node (lf 4228309039) (lf 13422477384) (lf 4228309039) (lf 4228309039)) (node (lf 6376087631) (lf 7010510428015306260502) (lf 6376087631) (lf 6376087631)) (lf 3440961)) (node (node (lf 121506572230797) (lf 9150638988642703196188) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907840311429) (lf 126458467762266) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282128667113555558440) (lf 972878685722574886) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3375481))) (node (node (node (lf 4630683653) (lf 13690830859) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241161) (lf 9150449846254446313516) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731147) (lf 7305793433487435923464) (lf 7449731147) (lf 7449731147)) (lf 7986798647)) (node (node (lf 647179) (lf 12214255640) (lf 647179) (lf 647179)) (node (lf 12953460911) (lf 8486484158687564480566) (lf 12953460911) (lf 12953460911)) (node (lf 48934106505241) (lf 891789699013197836) (lf 48934106505241) (lf 48934106505241)) (lf 3227927)) (node (node (lf 84023517546408279781031942) (lf 7379517370382741323804) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1441187619047604256) (lf 981896874993303628) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772459235) (lf 7969876227838769135638) (lf 15772459235) (lf 15772459235)) (lf 3260747)) (node (node (lf 4228112411) (lf 1026920777309929512) (lf 4228112411) (lf 4228112411)) (node (lf 127007486189767) (lf 91267317694502) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071986469458493610) (lf 101166479114282) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3359103))) (node (node (node (lf 1122439) (lf 136348770959446) (lf 1122439) (lf 1122439)) (node (lf 8633859947400709554314) (lf 116559775957036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695945) (lf 5903624713299868942348) (lf 1695945) (lf 1695945)) (lf 136905708208312)) (node (node (lf 1695903) (lf 112155958018072) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503480342) (lf 112163071557696) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232909840411) (lf 7969714097152671875092) (lf 52232909840411) (lf 52232909840411)) (lf 3277089)) (node (node (lf 48930482233353) (lf 7822320292945868685340) (lf 48930482233353) (lf 48930482233353)) (node (lf 4765294659) (lf 9150611993433217990732) (lf 4765294659) (lf 4765294659)) (node (lf 15369789637) (lf 6494001599448057430048) (lf 15369789637) (lf 15369789637)) (lf 3391835)) (node (node (lf 35736342749213) (lf 1035937872303685672) (lf 35736342749213) (lf 35736342749213)) (node (lf 57730333745161) (lf 7231790284410349322248) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941677) (lf 999903583229689918) (lf 1941677) (lf 1941677)) (lf 128652189450264)))) (node (node (node (node (lf 155659) (lf 1138728) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 1053962166686400552) (lf 15235113123) (lf 15235113123)) (node (lf 129207314784459) (lf 7231844327605877866504) (lf 129207314784459) (lf 129207314784459)) (node (lf 1941681) (lf 8191327254005001420868) (lf 1941681) (lf 1941681))) (node (node (lf 352267) (lf 774704900767711256) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 9150638997438796218412) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726246480931749908) (lf 7969687071156861091852) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3227907)) (node (node (lf 1204243) (lf 15435874328) (lf 1204243) (lf 1204243)) (node (lf 12819194011) (lf 8486529200181396406336) (lf 12819194011) (lf 12819194011)) (node (lf 6241820749) (lf 999880488116797460) (lf 6241820749) (lf 6241820749)) (lf 3244337)) (node (node (lf 15944730714125) (lf 119857237147676) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853827) (lf 9150639019429028773972) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108012517094375590) (lf 8191327234213792120864) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391851))) (node (node (node (lf 1335435) (lf 1035927978913873974) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 8412535047308448284716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832738507) (lf 792708308187611144) (lf 14832738507) (lf 14832738507)) (lf 16510632146)) (node (node (lf 112711552835717) (lf 125351036780568) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959783715651750) (lf 8633995060882726027318) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775721031) (lf 7305703363693911605260) (lf 52232775721031) (lf 52232775721031)) (lf 3195149)) (node (node (lf 14295408787) (lf 6715389547731715719196) (lf 14295408787) (lf 14295408787)) (node (lf 12953575583) (lf 125357748158536) (lf 12953575583) (lf 12953575583)) (node (lf 122610177917086) (lf 747680008495218710) (lf 122610177917086) (lf 122610177917086)) (lf 3547567)) (node (node (lf 121506572181645) (lf 94563771711528) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412634141899923931268) (lf 8634103167064992415834) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076604459) (lf 7305766428382346068006) (lf 61030076604459) (lf 61030076604459)) (lf 3473785))) (node (node (node (lf 13221568645) (lf 981901273039798283) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 109962706092076) (lf 1400875) (lf 1400875)) (node (lf 1695947) (lf 7969885227341442498568) (lf 1695947) (lf 1695947)) (lf 16577781943)) (node (node (lf 1187979) (lf 954868679756480536) (lf 1187979) (lf 1187979)) (node (lf 864788446912544912) (lf 128655075131446) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426865689) (lf 8781650055176219508748) (lf 66526426865689) (lf 66526426865689)) (lf 3424537)) (node (node (lf 100065692762246) (lf 8412535038512355262492) (lf 100065692762246) (lf 100065692762246)) (node (lf 141300197744825) (lf 1053954470104973388) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007363) (lf 8191327228716233981974) (lf 15504007363) (lf 15504007363)) (lf 3490125)) (node (node (lf 6375858207) (lf 918839882200645672) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177416278150) (lf 5903588682303826657288) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315742821) (lf 855785096081817648) (lf 7315742821) (lf 7315742821)) (lf 3473791))) (node (node (node (lf 1122313) (lf 1026940568519524363) (lf 1122313) (lf 1122313)) (node (lf 11068316686594672508940) (lf 981879282807259180) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1646737) (lf 828743704692031500) (lf 1646737) (lf 1646737)) (lf 761917)) (node (node (lf 1140957193) (lf 1053954470104891416) (lf 1140957193) (lf 1140957193)) (node (lf 101717107859607) (lf 9150503900445091135552) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765561280206010400794) (lf 747678908983590932) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3260711)) (node (node (lf 85232590831888008332066826) (lf 8412616103305648078876) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 1026937269984608340) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616135) (lf 747685506053357600) (lf 61029942616135) (lf 61029942616135)) (lf 3539291)) (node (node (lf 87045020344130017658339344) (lf 13690830888) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13490512009) (lf 666607518621007880) (lf 13490512009) (lf 13490512009)) (node (lf 7449960551) (lf 107764488405060) (lf 7449960551) (lf 7449960551)) (lf 981870486713761803)))) (node (node (node (node (lf 548883) (lf 819749699509993516) (lf 548883) (lf 548883)) (node (lf 1417349) (lf 15704342568) (lf 1417349) (lf 1417349)) (node (lf 8634004080183119200394) (lf 720650714149552136) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 958547) (lf 8191327255104513048646) (lf 958547) (lf 958547))) (node (node (lf 1400971) (lf 918820090991050776) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 8412580088802280210486) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530389) (lf 6494001588452941152268) (lf 119311307530389) (lf 119311307530389)) (lf 3326211)) (node (node (lf 3422740499) (lf 774704900767809564) (lf 3422740499) (lf 3422740499)) (node (lf 1392794) (lf 8412634141893413404744) (lf 1392794) (lf 1392794)) (node (lf 14832853197) (lf 828750302432985110) (lf 14832853197) (lf 14832853197)) (lf 3408183)) (node (node (lf 85837127663781805736280076) (lf 9150566931048665137180) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125908377182403) (lf 15435874390) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273498665) (lf 828755801064947750) (lf 57731273498665) (lf 57731273498665)) (lf 3244399))) (node (node (node (lf 1597603) (lf 954873081225707592) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 7527136367765052981292) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906480325) (lf 909828288926007304) (lf 15906480325) (lf 15906480325)) (lf 2023543)) (node (node (lf 7527046280383705464964) (lf 918828887084204056) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416605737) (lf 8634031089679745056822) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151174) (lf 855785093665898508) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162383)) (node (node (lf 14295408773) (lf 774704903586414620) (lf 14295408773) (lf 14295408773)) (node (lf 12819292319) (lf 8486529204579442917448) (lf 12819292319) (lf 12819292319)) (node (lf 122610177917086) (lf 882806692101259286) (lf 122610177917086) (lf 122610177917086)) (lf 3162439)) (node (node (lf 990878240020267148) (lf 1035922479140667432) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 128658162139236) (lf 1630279) (lf 1630279)) (node (lf 13355929156955920744490) (lf 7969885243834116915238) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3219847))) (node (node (node (lf 1220741) (lf 1035944471588290644) (lf 1220741) (lf 1220741)) (node (lf 11745468587) (lf 9150485875051465343020) (lf 11745468587) (lf 11745468587)) (node (lf 13893198023) (lf 7969903241739952013320) (lf 13893198023) (lf 13893198023)) (lf 1693419988264583272)) (node (node (lf 1695889) (lf 1026926274868150296) (lf 1695889) (lf 1695889)) (node (lf 1507476) (lf 7822320312737077985344) (lf 1507476) (lf 1507476)) (node (lf 136354006204616) (lf 828744804740546580) (lf 136354006204616) (lf 136354006204616)) (lf 3195163)) (node (node (lf 13745439023113) (lf 7822284264148849655836) (lf 13745439023113) (lf 13745439023113)) (node (lf 141300197695649) (lf 8486484170782192386124) (lf 141300197695649) (lf 141300197695649)) (node (lf 8634112179769926238370) (lf 7305631313796454940698) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473749)) (node (node (lf 14966595743) (lf 1035933474257109032) (lf 14966595743) (lf 14966595743)) (node (lf 57729259987013) (lf 7969624018563054534664) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693613) (lf 101166881767472) (lf 7315693613) (lf 7315693613)) (lf 1105931))) (node (node (node (lf 79790579942186610048679940) (lf 15301959780) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068532865974057410572) (lf 8412697176895033917484) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 6107603027) (lf 7453151215494289850380) (lf 6107603027) (lf 6107603027)) (lf 1941725)) (node (node (lf 3288473609) (lf 1035944469373550616) (lf 3288473609) (lf 3288473609)) (node (lf 135802505322647) (lf 981890277923536960) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066907) (lf 891813891221798932) (lf 122610245066907) (lf 122610245066907)) (lf 3457321)) (node (node (lf 120407194837147) (lf 8412634117704157593628) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161600707) (lf 8412697198885266473044) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 855785095008075808) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391845)) (node (node (lf 88521290514576) (lf 981901273039798312) (lf 88521290514576) (lf 88521290514576)) (node (lf 119310502109321) (lf 828744803935240200) (lf 119310502109321) (lf 119310502109321)) (node (lf 13503516619794991923246) (lf 111063023288394) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1026906483658555403)))) (node (node (node (node (lf 1138821) (lf 981879282806915083) (lf 1138821) (lf 1138821)) (node (lf 125355869618308) (lf 1117018059967332392) (lf 125355869618308) (lf 125355869618308)) (node (lf 1679437) (lf 7969741112153366380552) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 1071965570348154950) (lf 974899) (lf 974899))) (node (node (lf 80999653353768227677749252) (lf 10469212184) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 7822320307239519846454) (lf 12819243183) (lf 12819243183)) (node (lf 121510599237781) (lf 8191102043237306908684) (lf 121510599237781) (lf 121510599237781)) (lf 3383707)) (node (node (lf 10403111059) (lf 954848888546983964) (lf 10403111059) (lf 10403111059)) (node (lf 4094009373) (lf 8412670170690432434248) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 7969714098252183502870) (lf 14832738461) (lf 14832738461)) (lf 3309887)) (node (node (lf 88521223397517) (lf 136349911810076) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111478853765) (lf 1053967664244621398) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500738633) (lf 855785095410728998) (lf 66527500738633) (lf 66527500738633)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 954875276826345483) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981531652230) (lf 105564659515436) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707854107422429315212) (lf 7305766411889671651336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121147447)) (node (node (lf 253969) (lf 1026915279751708696) (lf 253969) (lf 253969)) (node (lf 11215841098488869093392) (lf 1026920777310191670) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106603593) (lf 7969849200743446724620) (lf 48934106603593) (lf 48934106603593)) (lf 3293455)) (node (node (lf 47832447000599) (lf 8486276978811053899804) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356162593) (lf 8043735291414593568844) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 101165136936982) (lf 7181492323) (lf 7181492323)) (lf 3293511)) (node (node (lf 2214846487) (lf 918834384642424872) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821732469624815622) (lf 136355146301546) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407411765419) (lf 972868785957175334) (lf 131407411765419) (lf 131407411765419)) (lf 3441021))) (node (node (node (lf 73735) (lf 704523) (lf 73735) (lf 73735)) (node (lf 15772000427) (lf 8412634126500250615852) (lf 15772000427) (lf 15772000427)) (node (lf 16040714439) (lf 999873891047030792) (lf 16040714439) (lf 16040714439)) (lf 136905775325369)) (node (node (lf 1302663) (lf 109956934729752) (lf 1302663) (lf 1302663)) (node (lf 11437260579116744491030) (lf 8486403099391829803072) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16644776136) (lf 7969687075554907602964) (lf 16644776136) (lf 16644776136)) (lf 3375389)) (node (node (lf 48929945346057) (lf 8412580074508629049372) (lf 48929945346057) (lf 48929945346057)) (node (lf 1153027620231119008) (lf 128656551526476) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13134604257418583777378) (lf 101165405372442) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3424599)) (node (node (lf 12819095703) (lf 954873077803057192) (lf 12819095703) (lf 12819095703)) (node (lf 57729259986953) (lf 5903624711100845686792) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726093) (lf 972874283515314224) (lf 15906726093) (lf 15906726093)) (lf 9060401176))) (node (node (node (lf 79791760605869320014209030) (lf 15704580202) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11879686285) (lf 125355869110316) (lf 11879686285) (lf 11879686285)) (node (lf 14295916691) (lf 8781316788803793485836) (lf 14295916691) (lf 14295916691)) (lf 210014640652350)) (node (node (lf 11879456909) (lf 125351037157400) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974287310998) (lf 8412697187890150195264) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 999920078253867162) (lf 7969876226739257507860) (lf 999920078253867162) (lf 999920078253867162)) (lf 3309867)) (node (node (lf 10671579283) (lf 954848888681562140) (lf 10671579283) (lf 10671579283)) (node (lf 1613893) (lf 126458065109076) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 101165808025632) (lf 127008828350631) (lf 127008828350631)) (lf 3539301)) (node (node (lf 105563922071696) (lf 1117009263874179112) (lf 105563922071696) (lf 105563922071696)) (node (lf 58829979623499) (lf 7969669054559328321544) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911055) (lf 130854232637544) (lf 16040911055) (lf 16040911055)) (lf 100059182333963))))) (node (node (node (node (node (lf 286725) (lf 327687) (lf 286725) (lf 286725)) (node (lf 1859747) (lf 14630469672) (lf 1859747) (lf 1859747)) (node (lf 129206509478091) (lf 6493974564656153624584) (lf 129206509478091) (lf 129206509478091)) (node (lf 1958125) (lf 7969885260326791331908) (lf 1958125) (lf 1958125))) (node (node (lf 1138699) (lf 1035953267681312868) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 8634103141776224976940) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 828747003226963980) (lf 48933972254741) (lf 48933972254741)) (lf 3187075)) (node (node (lf 11879587985) (lf 1035947767908483096) (lf 11879587985) (lf 11879587985)) (node (lf 136902151184567) (lf 126456722931776) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869909) (lf 909808495569223700) (lf 6241869909) (lf 6241869909)) (lf 3522861)) (node (node (lf 1286173) (lf 981870486714236956) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 9150611997831264501844) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720846534) (lf 882793494874718240) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3309929))) (node (node (node (lf 1335431) (lf 12214919222) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 7527091331768779194412) (lf 56628003282983) (lf 56628003282983)) (node (lf 100344827939107644646129676) (lf 7231916385199915925512) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2023651)) (node (node (lf 112711552868493) (lf 116553870016536) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226791) (lf 112162400469046) (lf 12819226791) (lf 12819226791)) (node (lf 972894631594852500) (lf 8191120057635816423436) (lf 972894631594852500) (lf 972894631594852500)) (lf 3293449)) (node (node (lf 46731190542357) (lf 1035913683047612444) (lf 46731190542357) (lf 46731190542357)) (node (lf 11732417495893667069982) (lf 1026930672914841672) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6376054863) (lf 7305658333195195957270) (lf 6376054863) (lf 6376054863)) (lf 3473729)) (node (node (lf 88521223348365) (lf 864785690750451752) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377182341) (lf 128657491050586) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282196222757367775272) (lf 999900283486847014) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3408249))) (node (node (node (lf 9463472261) (lf 13691347020) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 7822320301741961707564) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989319) (lf 7969876220142187741192) (lf 6375989319) (lf 6375989319)) (lf 7986667575)) (node (node (lf 647199) (lf 1026920777309929496) (lf 647199) (lf 647199)) (node (lf 12953460909) (lf 8634058111277509328950) (lf 12953460909) (lf 12953460909)) (node (lf 66526426882073) (lf 8781541968785162420236) (lf 66526426882073) (lf 66526426882073)) (lf 3277079)) (node (node (lf 100615985488019) (lf 7822239228152575868956) (lf 100615985488019) (lf 100615985488019)) (node (lf 1441187618913386528) (lf 13690912844) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15369789635) (lf 882787997316579350) (lf 15369789635) (lf 15369789635)) (lf 3342667)) (node (node (lf 6375596059) (lf 1053942375476805672) (lf 6375596059) (lf 6375596059)) (node (lf 927851487757353094) (lf 999917872384557144) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1062978719843958954) (lf 891806191687614506) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3383707))) (node (node (node (lf 1237127) (lf 14630838362) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 8412670155297269645356) (lf 1417261) (lf 1417261)) (node (lf 1679561) (lf 6124985642184786214924) (lf 1679561) (lf 1679561)) (lf 140754200232120)) (node (node (lf 1695919) (lf 981896874993221656) (lf 1695919) (lf 1695919)) (node (lf 105015777091751) (lf 8412634137495366893632) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955625001034) (lf 720657311219318804) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3162407)) (node (node (lf 10330573015638421438472) (lf 900805693153017884) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 5033730115) (lf 8634112166567665778764) (lf 5033730115) (lf 5033730115)) (node (lf 15906676933) (lf 828753601639006240) (lf 15906676933) (lf 15906676933)) (lf 3440987)) (node (node (lf 35736342749209) (lf 1117002666804314152) (lf 35736342749209) (lf 35736342749209)) (node (lf 13490512069) (lf 7305577260705321746440) (lf 13490512069) (lf 13490512069)) (node (lf 15906676941) (lf 104465953521726) (lf 15906676941) (lf 15906676941)) (lf 85764591550475)))) (node (node (node (node (lf 286731) (lf 125351036780555) (lf 286731) (lf 286731)) (node (lf 1417379) (lf 1117012562409111592) (lf 1417379) (lf 1417379)) (node (lf 129207314800843) (lf 7305631303900850290696) (lf 129207314800843) (lf 129207314800843)) (node (lf 2105521) (lf 972885278631592004) (lf 2105521) (lf 2105521))) (node (node (lf 614411) (lf 819740897712504856) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 7379562420672666271798) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400518164) (lf 7305631306099873546252) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3252619)) (node (node (lf 1543675923) (lf 15704342552) (lf 1543675923) (lf 1543675923)) (node (lf 1556650) (lf 8634103152771341254720) (lf 1556650) (lf 1556650)) (node (lf 6241820701) (lf 1071938082557460500) (lf 6241820701) (lf 6241820701)) (lf 3309873)) (node (node (lf 18143888187405) (lf 8412697168098940895260) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571876035) (lf 14630469718) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720617126) (lf 972865487422292000) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3441003))) (node (node (node (lf 1597579) (lf 1053942377691824182) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 8633895976193365557292) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13758980237) (lf 855785093397463048) (lf 13758980237) (lf 13758980237)) (lf 991349)) (node (node (lf 112711552966797) (lf 128649974317080) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 8043735279319965663286) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 7453277316283856453644) (lf 52232775720983) (lf 52232775720983)) (lf 3244301)) (node (node (lf 10537312389) (lf 7379472334386467536924) (lf 10537312389) (lf 10537312389)) (node (lf 106115691372719) (lf 126457259802696) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967062686) (lf 828759098526138390) (lf 14967062686) (lf 14967062686)) (lf 3178821)) (node (node (lf 720662262378037388) (lf 981879282806915112) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8412670170696942895236) (lf 9150612001129799385178) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13355938164705535475786) (lf 855775195645329446) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3506553))) (node (node (node (lf 10000375941) (lf 14228185172) (lf 10000375941) (lf 10000375941)) (node (lf 10994466657705893576714) (lf 8412616112101741101100) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695943) (lf 8191246156226359771144) (lf 1695943) (lf 1695943)) (lf 136356019617974)) (node (node (lf 1187975) (lf 105558888153112) (lf 1187975) (lf 1187975)) (node (lf 3691405347) (lf 136351656640566) (lf 3691405347) (lf 3691405347)) (node (lf 66526426767385) (lf 5903633724897170210836) (lf 66526426767385) (lf 66526426767385)) (lf 3490073)) (node (node (lf 100066162565254) (lf 8633895967397272535068) (lf 100066162565254) (lf 100066162565254)) (node (lf 106115691323553) (lf 1117004865827684428) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 972859989864153110) (lf 15504007331) (lf 15504007331)) (lf 3375445)) (node (node (lf 10805829787) (lf 981890277923356712) (lf 10805829787) (lf 10805829787)) (node (lf 1035941177349128326) (lf 6124949611188743929864) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742797) (lf 891813893100847152) (lf 7315742797) (lf 7315742797)) (lf 3506559))) (node (node (node (lf 22541666164741) (lf 15301640199) (lf 22541666164741) (lf 22541666164741)) (node (lf 11068532865974057410602) (lf 11543429164) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 113263389507728) (lf 7010429357724455305228) (lf 113263389507728) (lf 113263389507728)) (lf 1711431637323710524)) (node (node (lf 2214731789) (lf 981901273039798296) (lf 2214731789) (lf 2214731789)) (node (lf 135802102669479) (lf 954868679890862144) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287405265141786) (lf 765693307493105684) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3309863)) (node (node (lf 10404368998033136959498) (lf 8486403079600620503068) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161584323) (lf 1053958868151484500) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 7305676353091263610912) (lf 61029942616103) (lf 61029942616103)) (lf 3318163)) (node (node (lf 10625473221738958618640) (lf 1026932871938015272) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 119310502125705) (lf 5903633718300100444168) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449960527) (lf 972886383511928902) (lf 7449960527) (lf 7449960527)) (lf 10470088732)))) (node (node (node (node (lf 548899) (lf 900814488306286603) (lf 548899) (lf 548899)) (node (lf 1876141) (lf 16643981352) (lf 1876141) (lf 1876141)) (node (lf 8634058124478226456714) (lf 828753600028393480) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 958515) (lf 972886378143219782) (lf 958515) (lf 958515))) (node (node (lf 1663115) (lf 954848888546885656) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 8633941017687197483062) (lf 7449600047) (lf 7449600047)) (node (lf 121510330785989) (lf 828753600296828940) (lf 121510330785989) (lf 121510330785989)) (lf 3350935)) (node (node (lf 10134659219) (lf 864776894657396764) (lf 10134659219) (lf 10134659219)) (node (lf 12752076954) (lf 8486421118188385828936) (lf 12752076954) (lf 12752076954)) (node (lf 14832853149) (lf 7010483406417541988374) (lf 14832853149) (lf 14832853149)) (lf 3424567)) (node (node (lf 85837127663780156267462668) (lf 125354795368476) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 117111747322053) (lf 15704342614) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500755017) (lf 828759099599880230) (lf 66527500755017) (lf 66527500755017)) (lf 3285391))) (node (node (node (lf 7158066364012550996100) (lf 981894678989979720) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 7822284272944942678060) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758931085) (lf 972878683709308936) (lf 13758931085) (lf 13758931085)) (lf 991351)) (node (node (lf 7527046286980976582794) (lf 954857684640038936) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055115281) (lf 9150539923744552026166) (lf 26941055115281) (lf 26941055115281)) (node (lf 103367511432038939215151126) (lf 909828289194442764) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211535)) (node (node (lf 954848892909928580) (lf 8043555121041219354652) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 864796144030826654) (lf 8634103157169387765832) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1859683) (lf 891813891356016662) (lf 1859683) (lf 1859683)) (lf 3211591)) (node (node (lf 990879889489035404) (lf 1053936877918584872) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 56630687899719) (lf 136354743648356) (lf 56630687899719) (lf 56630687899719)) (node (lf 13355938164155175485482) (lf 8191246172719034187814) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3375485))) (node (node (node (lf 13221666949) (lf 1053958868151468043) (lf 13221666949) (lf 13221666949)) (node (lf 129204361732267) (lf 7822338316140471222316) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972619) (lf 8191327221019652587528) (lf 14966972619) (lf 14966972619)) (lf 1693419988264583256)) (node (node (lf 1302667) (lf 1035933474257109016) (lf 1302667) (lf 1302667)) (node (lf 1499191) (lf 900825484362317888) (lf 1499191) (lf 1499191)) (node (lf 14564360392) (lf 7305586274501646270484) (lf 14564360392) (lf 14564360392)) (lf 3244315)) (node (node (lf 48929945346069) (lf 864776896133988380) (lf 48929945346069) (lf 48929945346069)) (node (lf 141300197630113) (lf 8634058123372137234508) (lf 141300197630113) (lf 141300197630113)) (node (lf 1876069) (lf 7969714100451206758426) (lf 1876069) (lf 1876069)) (lf 3490133)) (node (node (lf 10671579287) (lf 1053947873035026472) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 630578721601978376) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315497005) (lf 7969876242132420296752) (lf 7315497005) (lf 7315497005)) (lf 9060024344))) (node (node (node (lf 79791760533807327459983364) (lf 15436144742) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879686315) (lf 8486484153190006341676) (lf 11879686315) (lf 11879686315)) (node (lf 6107619411) (lf 7969660049559096819724) (lf 6107619411) (lf 6107619411)) (lf 17181802716)) (node (node (lf 3288604689) (lf 1053958868151468056) (lf 3288604689) (lf 3288604689)) (node (lf 135801968320663) (lf 12885606464) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245001371) (lf 972878684514615316) (lf 122610245001371) (lf 122610245001371)) (lf 3522857)) (node (node (lf 10537361555) (lf 8486421093999130017820) (lf 10537361555) (lf 10537361555)) (node (lf 15235342531) (lf 8486484175180238897236) (lf 15235342531) (lf 15235342531)) (node (lf 108203214755541699262988326) (lf 891813892027105312) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3424613)) (node (node (lf 105563922088092) (lf 14227767336) (lf 105563922088092) (lf 105563922088092)) (node (lf 14564270217) (lf 7010438362724686807048) (lf 14564270217) (lf 14564270217)) (node (lf 16040943847) (lf 999917876880851032) (lf 16040943847) (lf 16040943847)) (lf 1035913685262712860)))) (node (node (node (node (lf 1204357) (lf 11543830572) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 1117019159478976552) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 8191102041038283653128) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 972888577166475338) (lf 811091) (lf 811091))) (node (node (lf 81000833945388945089052676) (lf 1035913683047514136) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 109963377180726) (lf 16040468655) (lf 16040468655)) (node (lf 119311307415701) (lf 747674510937079820) (lf 119311307415701) (lf 119311307415701)) (lf 3178761)) (node (node (lf 14161207443) (lf 85767678656540) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 8486457146985404858440) (lf 1564735) (lf 1564735)) (node (lf 995415378645057692) (lf 720658410730946582) (lf 995415378645057692) (lf 995415378645057692)) (lf 3350935)) (node (node (lf 121506840682651) (lf 8486529180390187106332) (lf 121506840682651) (lf 121506840682651)) (node (lf 125907571875973) (lf 1053968763756265558) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500738601) (lf 882806693175001126) (lf 66527500738601) (lf 66527500738601)) (lf 3391859))) (node (node (node (lf 4630585349) (lf 112155958018059) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 8412580083304722071596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 7969849198544423469064) (lf 1695823) (lf 1695823)) (lf 974951)) (node (node (lf 647185) (lf 1053936877918584856) (lf 647185) (lf 647185)) (node (lf 11215908654132681342992) (lf 1116992771199778870) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426882133) (lf 7305793435686459179020) (lf 66526426882133) (lf 66526426882133)) (lf 3326223)) (node (node (lf 84022336846697872777953286) (lf 8633850931400998748188) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738221944865) (lf 116561923440716) (lf 35738221944865) (lf 35738221944865)) (node (lf 6913024067) (lf 7969849206241004863510) (lf 6913024067) (lf 6913024067)) (lf 3342663)) (node (node (lf 4228128799) (lf 100061329932328) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768226848774) (lf 8634112179761805312100) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 129207851638955) (lf 999890383721447462) (lf 129207851638955) (lf 129207851638955)) (lf 3473789))) (node (node (node (lf 188423) (lf 125353386082390) (lf 188423) (lf 188423)) (node (lf 11745452195) (lf 8633995055385167888428) (lf 11745452195) (lf 11745452195)) (node (lf 16040845519) (lf 1071931485487693832) (lf 16040845519) (lf 16040845519)) (lf 141303956054201)) (node (node (lf 1433735) (lf 13422362648) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578662) (lf 8633977051981774651456) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354006204616) (lf 6493974571253223391252) (lf 136354006204616) (lf 136354006204616)) (lf 3490077)) (node (node (lf 18143619751945) (lf 8486367050803601473564) (lf 18143619751945) (lf 18143619751945)) (node (lf 1153027620231053472) (lf 136353133035596) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 13134604255219359170628) (lf 7305793443383040573466) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3490135)) (node (node (lf 14966579351) (lf 109956934729768) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745221) (lf 6124985639985762959368) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726061) (lf 8781623053369664536624) (lf 15906726061) (lf 15906726061)) (lf 119852807421963))) (node (node (node (lf 79174032212100) (lf 15704342539) (lf 79174032212100) (lf 79174032212100)) (node (lf 130304007577741) (lf 126455380754476) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569923) (lf 7305586270103599759372) (lf 14698569923) (lf 14698569923)) (lf 210014640521278)) (node (node (lf 1187981) (lf 126450683002904) (lf 1187981) (lf 1187981)) (node (lf 1107986675685179542) (lf 8486484164185122619456) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 999920078253801626) (lf 882786897804951572) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326251)) (node (node (lf 120407194820755) (lf 116558702215196) (lf 120407194820755) (lf 120407194820755)) (node (lf 46734143692867) (lf 128657088397396) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805726941383) (lf 7305766425083811184672) (lf 135805726941383) (lf 135805726941383)) (lf 3359079)) (node (node (lf 1335331) (lf 119852807929896) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 8191029983444245594120) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 891817186803892286) (lf 16040911023) (lf 16040911023)) (lf 112155286634507))))))
set_option maxRecDepth 524288 in
private def p31864 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dee101821c9ef30a9430246bb80ca012c04140cb8d76032a03fc04700ca01fa735c04b1cd53dde0258e989eeb042c22780e89eab042c362c45101d11ae602e80cb00ba1ae43d186c51eaa04fa7b9c68b0d3d3dc634887369d23017474846b781961d0c35b440386d2100a71cc62f1c711b9e37380ca9dd30a347744f6f82163db23a1c7b50e853db604a829901d1105e04b84168d6b017406586b50f661a7c03c80071e9d3dae16480e89e07032c78181408e73032c35a86b90f661e8c34f873900ee00241dc441b812e106a7b4c069053603a27b3c7c90cf53d9616d8ef69ec7155c10e4f61807602827afc6a30df53d4e07a84411ea53a461208e911dd13d7607a84470ae23d4a7adc0cb0d721a8c03c46bf8d7e032a7acc49f09bd3d5e02e81590281100e2d684029eab0b5c11b4f53848e0f74347c05d0d1d3d4635a80ca9e9f3bac1164e919d220b023cfc133095118963dd879f0c493d36351870c9e9705640798241050e3bda7a4c05d007e0f8c03b4f47867a0b0277bc05d1e161dbc377822b0026001c77b4f0b80ba1a9c3648f0a8dcf1b9c117471b8f2e1c6a7a2c26705993d0e78286d682db0064065816d0d111bf63b786fc9e83019c0ef814a8e7f1c7c39f4f3f8ede1b6a79ec6b701953cee1c78e4e9e731b8c0f64ef384063bca79bc05d01da027403b8f358d461aba799c113027d3b7e0348ede849f023412742499e4e092437a87ac9e4f18bc7934efd86320ad41a34ed780ca012476b46b38dfa1dbc35940fd812203f413e8efc9e631ea43924f2f853608da796c6551e5719bc3d387bb0f711bd63ce86f49e53034406e8f088caf18bc23a84cd0a0e195a34dc69b0ead3b7e14d8ede9e4f18dc32a4f258f921d963dd87648f531eac3d446bd8d7a032a3afc75f0ee21f3a3a8c7bb0ea13c8e2c88e449dc703ec7714f2188a603a278fc45f0a613bb603381dd1dd93c76100857304611bae3d186ea8dc71b8c351c7a30d453c3e03082411e1d01fe07c807e9e370ce41604f1980be032c78181449e2f04240fd4f0f807a01d2356c7b50d593b9e77382bc9e031f1433f4e478c5e3b3c3e2c66f1c8e1f1277ec05101611be63da86f88dcf3c04375469780c23c3a349c73f01961a5c35f46878dce1bbc34386930d3e1cf477e4f158d72032a347c0cb0d6a1ae4343868f0d3e1ce477ecefd00f13c4e3d187389e231bbc3b7873c9e1f08041164f0d86d212cc1e04f0b80ea001409f4f09809201fa783c097089a03a277fceff01953c163d186c49e071b14780c7a30d713bfe35d8e87027d0afe07a80cb0d7a0afc387c6930e1d3bf600483ba9dc702440d38ee28d831ecc3604ee580ea032c772869e9de70a9c03482e7046d1b663cb86d88e8b3bcc3734735838604fa36ac7b30dcd1a463da86d48d171ecc39a416d8f6a1ada005c16d0daa1b6434586910d6e1d14065800b07fd3bee06882cc9df3045c0a446c78d8e1e5c3764ef7827e01d477ac6c11de71ecc34f4e7b812e39ea778c6930ddd3bbe3e4878d8f761e32776c2e902913bae37780cb0d261af2774c20104553b9e06587091dcb1ecc35a4ee3809e02c2770c069054e3b7e1018236810b01940424edd8612198a76dc3050cc53b6603482a7040608e272bc04d1cad3b5e080807e9c7318dc71c4ed5872e3b4e28c84a28417082c3164ed189a6198232bc48b0eae195c34dc69b0f5d1a763d2869d0f8a3b3e31b867e9d9b04240fc4ecb8d021982764ce7f006d3b1e102805104393b16321867e8e431c84389c7c70e253b0e31786569d83178c75fc5150ced3af628e8ebb8bc619da75cc30505a91e863d086248ea71eac3a946cf8d361b3a75bc05504391d3e3a787638f8e1d8a75ac10705991a6634c871705c13ace3a7875b8f8e1d6a758c35f05970b2c16280e89d5f00c401985549d5b083415282649d5704f425b4ea985420992753c5690cea128a752c64306420b7a751c633097a11cc2444ea1803e00cc1d54e9f840a0c5274ec311062a3a6e04a82050546099274cc065020601fa74bc67303ee07d40e9835a9cc30dcc7304e95812e11541b9841a8003001c0008287045a3a4e15e8e918dce1ecc3844e8f81a203542984e8d83be14b2745c0d501ca07d21e3c06b078d3a2639d8e878f2e1b1a742c09506293a0e31885631d0319bc3bb87ab0f7939fe103862c9cfb01ac22a83c69cf7115c20d4e7980d6198432483ce8103019408483f7010139de0e881f29ceb117c0744e738236120a738c6830ccd39be32486649cdb04040e881f49cd70404734c06500fd07f608b813683ef07f406881f69ccf17a433b4e6581c607e2731c0650206020a730c09708aa104a72fc1d503e9395604b836d1ca914be227806b07ce0dac1e4452b8a5e03942954e5d83aa396e22885309cb3019422783ed0791395e032810507e6020272ac42b089a104a729c44f07da0f1a728c66f06821ee43dd87229c9f086c10980369c9b147433b4e4b8a120ff42e784e71c9319bc3b18e478f8e1eda722c62f0caa1574721c7a70eeb1eec3ba4e418cde1c143ce87be9c7f18a40eb81d905f938f628483fd09d938ee2c18e289c73195471bc67d1c6b1e94719c7c70f8938c609081849c5f18ac314858d0b0e0aa411b4e2d8c5e18f432b4e2b88f611f401b4e2984120a8411f4e2784520922329c62f0ca5) (ReplayFast.packedGroup 6 0x148c277505f8bc219da82ec4790951416e1a58310a0b305ec0da50558a2a18dc2a2840d09f641542e05057873612aa82ac5eb0a4219ea829c7bd0f2216d2828c62b0ad201641b783aaa09f097418a504d8a8a1702825c31f209305ec18850478a2a103427d504587363a9a821c7570f5e3b0a820c753091540fe33f903d863e0c4281dc6371d8540e628b817b09f940de3428676a06b04c425450338a92151c01b503188f213ea7b5c2c31ed5406e283901aa05f3cc41a1502d863e0d0a815c25d0b853cae7958652a0530974187502789a63b2a812c20504c9408e047808d203940863d4878ea03f1ea4761501d8a7616d280dc47509d94066030873d1e263bc478a800f0459405e04784450e81405628a8500a0270dac1f483c6a023014c059500f848e0da41ee900d87763dcc03c500b83aa0424362500980be12cc3dd8e890289401e144833d064d401601f80f5048e0f8c03c50038a961702800c289067a1af438e83269fff03c420f804301413ff601f83d707763fee7b980769ff317a421e44f589ea38c27fbc1c905b604fa7afc0f504820a341008f5e9f730dac7dc4f0d851a080416d8f0c9feb074c0fd4ff387ee1aea7f6c3eb029a3fb47d94f8983c214ca2bfc5531f1115e62bc857f0c593fc604881b49fdf146c33b4fed85e23b8e1bb83750c5909fe77181a7009e09fc7f647458e8a08b2799c2db1e661b1c1154fed835a0d5c0fb4feb9ea60eaa1abc3570ced3fa61f583cc9fcf0a74083834f05993f9623a84e69fc7062c0f64fe180ee3f7e79a809e9fbb17742e34fbd8bb23ef27edceed1fb3007c7344fd78a8a15a27bec0671ef93f56307860d0ced3f4e073846e9fa313840b74fcf8a3219da7e6c1c502d53f2e19680e89f930a740f08f549ceb078473a4fc786ca0ee27e2c5f901d13f0e2fa871f0de13f067a983ae9f7f0a1c2b785f49ceb0aac73a4fbd8a8a171a7ddc5d90b8d3ee622d83c69f6f044c0b54fb58a3212927d9c44f078d3ec6227846e9f5f1a7c78741ad81fe06b421c80b29f5b00d41d64fab9cfe0872749c2870ade3a4c1164fa9896605127afc26900763d7a7d3c56b079d3e9622e836b07913e8e0258e689f4315c41b283ba9f3f113c1e74f9d8e5619ba7cdc2ab1f3311740744f9787da1aea7cace810ac13e4e2f38e4c9f0b1b0439a4f61822606ec7b086aa9eeb03fc21b80b49ec31b4c0b54f5f84a23d7c03a4f5d821207d27abc66f0e560d0a7a9c37106de18b27a8c0751dea1cd27a7c2ab066d3d2e34086669e8f01247344f37821211ba78ec70f05813c460ac87349e1b3ba437486f904a53c2678883ba8d7301a435c4525839a1492005c08f00153a5e0308f4e8dcf01843734e91811e3d4a742c2871eb91f1e1438e908d0f018c34347c385123d1a201c08f08051f060318f1c8f77110c78647b981123cda3dac51d1d2d1ece0498e848f5706f47c247a380d63dd23d0c1bd1ead1e760de8f4a8f3702247b0407980ba01e203ac05d00e901ee02e807a80ef017403b407d80ba01f22afc6310abd1586318856082d7022c0b5422b80c208aa050c08901410946046825082df022c0b743bd80c60ef21ddc06307750276044809c8803023c20043b980c60ee21e0c06307810efe03183be84630184118422d80c208b2117c061045d051602f81448283017c0a0414380be050a09fc05f027d0ffe04783fe813f022404f40a38112028a247c633091d1236319848c891718cc2454253811a094a32ac62f0ca919663178658891318cc24445638c62158a2adc6310ab51576318855c8f33019c78447978f561e823c1c7ab0f051d763d5875c8e2f1eac38b46f38f561bca366c7ab0d991dde3d587768ee31eec3dc47498f761d22380c7bb0e011a363d1868c8e831ecc7a8472d8f661d02395c72d0e551c1e39687068def1cb437b46e18e5a1b82368c72d0da11dae3b8876a8eaf1dc43ab474d8ee21d3236fc7710dbd1e463ce87908f0b1e743c2474b8f3a1d2a3bcc79d0ef11e2e3e3878a8eff1f1c3bf471f8e3e1e6a3c4c71f0f111cce38f87328edf1dbc3cc47878ede1e1a372c7970dc91a263da86888e631ed4398466f8f8619ba3dfc7c10cdd1ee63dc866e8f6f1edc33747bd8f7e19ba34ac7bd0cdd006634a80188d1b1a3400c46898d1200627c8c1c5051e0c9a79cc05d037603d40af8241007a062479c4ee980c23ba239ac11300be1cd27c5c1bb1f153cbe0348f2e9da319247684ead812a3ab2754c0951d51394e0358e528827025c20940b9812202e205ac091016938ee0348e3a846f01a411b4415812e105220cc097083108fe034823e847701a411d423980d208e211ec0690479099604a8264879301ac1e4414f80ce053a0a8c06702a102ce04880b28163024405840b7812202da0a6c0670299052e033814a810701940414e31812638c20c2c09303090f2e03583ca879b01ac1e64f8f8c923b2a73ec3731cf9398e0258e629c5301a47144f8d82ca07ba79ccf3900e93be60338ef89f17022c088818902d53e262a880368e0b1e743824f0f81ea3c3a0a4c06703a20522799c1c500c20b6c79945258a46149478c43cf80d60f3a7c3cf050e313cfe2ef82808e3b1dbc38e46ef9e7e1bba3a3c71f0e8d1b4e3d986d29f0b043c0a9813e9f070ff45a34f818126076c7aa4f7f823200da7bec1d101d1)) (q (ReplayFast.packedGroup 6 0x167444351bf8a3246f6012801b1c9a04da8ddd0170d3d46e63a186e8a36f14e42ad51b585263d928d9c3db1ad638828d8c0e101ba01ac2998e14a2ff18248bf51af88de20b40fd8433206d460681b91ac8b1f016c8c081bd1dc9162e2c786270b1546b606e8ded819e07ea67accf51aab0f7467c4c8999120f8c1eb8df0991337a41ee8dec8c3b01ac0348da1048a37c20c6c61d1aaa0634647461d831e062464444b58c46187425a51ab80d6019c68d815519c546a62f591a78c6e19ea8d2c40d0b81468e27b8530a34311e4296519b87a2466a8cfc0290036178c2f083aca33b0da41ff519b8ff6137a8ccc5130ced403600b80072019465e2f0856887170e2c39886a0a23b17542b1511980ce019488e43078c960c1c88c519588e612228b9c64b060a45ca7fec3651ff93d367a682bca3270c7c18051918fc2216c2628838989f209c43b822910112ffe035806700ca315c5ff84b1189d463e2998c38a31b30dc0ad8bf4a23b338488e8be300ce01948c4c15317e944760338ce100ca3022670cce102b2057c66a4ce199c2055468a4e2584621b1c0a24e1b9c9a1fda6b5c0e101ba14ca695c309211d310624e8676982705646bd482d81c2033c2f1846e8ff71f844168309060a037407085331a56037c19b882718261fec4044c1380ce01945ff82db18811fee69580670ff609146a8482d8fc2037407085331a5646248c5882d101208a4413482d81ba03842998067105a447443147fb81ba033c0ac830903f6304c18287fa9a570374067806900ce019460f8d2b02b2369c6b58dc1861207ea6dbce1b1b7e36dc2b68dc09c37389470c856f1c3538962b885731c49462e324908ea31301a4033864b05fd461e1908ec5230b0d0439587d0a307145c0bd81b0a30301ac034806702b2057c6688cd70ae2336a8bfc4330ced45f633b851b0a3a0eaa8bdcc050486301a6b2c245048e3592609c06900ca35ac60982451b2545e613b82cca2ef145c33b517599e22f841228ce88ff71f5c401813d0ff545ce034806705fd45c6035806922df150c2c64dcf80d6019461982411b9d45b62de85bf0b0d401e0df9006a2d70a1c80c5169850e3a5a343c6870459459e0eb814aa2cb0d941e983b8a2c70a5411642b7808e0ada8b0c023005200bc01a8e2b094d35ce6b982411ad9457e07280d503f54576300854b0b0d456e06a80d30c0945661b68412a2af0a2c0788f14a2ab082c11b51538162393405a515189ca05ba359c2850d65453e0e181130289453602f81cb0d79452e1bd862ca29313dc7304fc3851a08c237fc1c902890ade07c808284a3023c2d6820104a23f0c1164251856e094437f871f0be90ade15b910da21a17d28a3d02f0cb145163a98724a28711642dc837b082945063c88768a27f052c180513d9f3e0fe289dc04901093b562698ed4a27314ec2ad513783a642d2214c31d085144d633a81b30362013c05a5133881a10f2898c5430ad141c62b4805920e110a62eb809b0f7a1d2c214512f8bd202bc140512d871e0e7c01b512b8baa0c6415a8274a2530c84863512780a602e2892c5ed0ae9448e1148da8a243192488c47458e8a01e2697cd2f1b2e0b6c6e650ff8a1e049c87f511f812e024c28b84fea23b04f469d511b8a4621aa88cc6830cc5445e2f5867ca22b17dc30851138ee21e9c32c50f78122025416390f6a22319d4140510f8122024c28d8133036944363b786bca217407c34a510981b6035c04b80930a6613fa883c53b0ab9441634a87a92075440e1fe84e6a20311d424550fb812e024c28990faa1ff11cc260848aa1fb0ff42da50fb88f2140287cc03b00e943de2f282808f8b1f1433e46998d321f2a87ac03b00ee3cd43cd5041a0821a52837d06f09113cae3178f2aa1e7063464950f18542082411c50ef9e9243b677a813ea1d70a6c87150e980a602d24f4c9f913d20e0c4ee50e78ba217b43b887c921a90836106862ca1cb023414286bca1c7080c11c50e1820e0d4c16650df888a0da42b983c0a1bb023c2218740a1b7091c6d450d98526073478a4bcd81e203dc5e650d782ba050a86ac63f0cf9434e08390d183a603a2867c10703aa03a2866c45d07993d8e1338f62a197165c7118dbd0ae6385a864ce430ca9431e18c8342a18b14ec2b050c380b23f027fdcffb0771430663b815d18c142fe79284e885cb17242ee841280331d1c00c42dd85ba187417250bd89ca0ffa359c269013a1acc12750bb8b0608fa7dbc1c31f6d42e614e82cca16f0a7419b50b5812a0a8c07450b39d2a3984858c5dd0b8542be72a8c74a15b043c0898c62a15710ec2f280b4a1531a243504f0380be3c0a7a1c1c302d63d0c0a050a780b200da852c54d2147193431650a1814e0a0284fc4490ada0eea84ec1d7023a054283dc45520f5426e2d8831f21330934187509786520c3a84ac5390ab9424e3bf8772a1231a0c33b508f8d02198a846c2c706c1422e25190898c5615a2843c31f06b9421623c8ed4a1070a8c19b508188f2128a83fc68120fb176433b507b86e60f2283cc5e50ced0ece837848e87530ea401183b2a0ef178483ac6810ced41ce07f80b4a0e30db41d5506f8eae1efa836c5e10ad2189c330506b8e96109a834c51308f21292811c5cd2045419e12e906582f60c52831c7510eea156c30f8488a0c314341c3842689df) (ReplayFast.packedGroup 6 0x6343f486af013a099c03580671a3601a46b480df019e0b3418183490fb20b6c6bf47e980d6323c07680691ad204948d5803d0fd106360358c8f00ce346c08780691ad204948d5803d01be033c0c68bfb1afe072414982db1fee1b2438e832706720b34133827717ce35ba5fdc0df019e01ac1a4830d1ade3d145f3c06900d635a4100828d01da093c37d87e98d4601d41228d888d630e0c30e837f00d604940348d6904821ac23e9c3e3086e360a358d1ab0fad0dfe1bf81bd0c3a0e0c033806b00d2349c0af80f3007a0f4407080cf08de10746a483e3048a350c03a84370d4231fc3568be686ff18741c1803d07a2038406e80cf00d60094237882d083a1ac45fd8c190a32147428a8433030a06343e987e918360f8c1bf8c270d5e2f9c6624c2782be03cc01e806b00ce016c35180751a921a36782810f0f56088c3464c1b80d6019c65f8d431abe3d845f34c19883a057c079803d00d6016c33b8fd50c1230641f1824500ea1a7c35086ad17ce32b46638cbf050e10ac80b8cc09833057c01e8cc51bb22f9c79a8f0e97f7038406783d1105a11bc21b842f0872057c079803d00d6016c33b8fd50c122fec14a8c1907c6091470291bb00e9306614a815f01e601ac02d8e131bb2405c7d746b181c2033c1e8846f0c3a01ac1c180690d62326421b8db107c636e2358c0e1019e11bc20e815f01e600f40c78be70d621b940f74bfb9c160f8c70e4be7831e2f9a5fcc08d04021a225f3c0ef013d2f961aa91ac90c7107c04f48138ad218ac254461d80ca01ac1c18c3300ca01ac0338bfb07a203740679191189a13741ff8dc1181d0ffe0a987e087070f4407080cf00d601941c18c4507fe1874237882d10262f9c032806b18a201a460d8c410c12314c2b7806b00d2162c43b481387a220b4035806900ce01942238c4b17ca30645fc8c491026072c2598571181a3154613860b0b16218a62ac57104860a1c07b90190782004400b916898970f4407080cf08de20b4034806507aa2fb46108c4b0c123102625c06b00d201942c58c4b0ae621da601c06b00ca2ffc6194be997f20f54600461d98aa2fa41f1861d00d6300c68288131b11300e5f483e30c3a01ac0338c031a91310662091bc99af0b6c3ce4c5587a220b25f4c06b07fe187467d80691b62019c6a183d1105a382412287d702b2204c6c14bdb8bc244c230ec3dd07ae0ffc30e82d319fd204e62a91808c3b01ac64443ff87fe163e1e880e1019e11ba1ffc61d05a60194409838300ce0ffc2598bd907ba336a1ffc38310260f441ff83dd07fe1074223806900ce33b466d919f086610ac21b81cb1a0e31ec0478369007603b45ed83c121be343c3058cf104820a1c2c7918119cd2f6e076808f00d233b406f805b004e1cdc78987430d5a3c54200879b051a16a4133826519dd0ffe032841d088e0374034806700b600945ec8bdf233e10cc215843717d20da45f685710f761cdc3a183ff09c213945ed8185230206da409c3d1233e187462280e1019e11bc219881300d6019c66b806517ce46046718c0382b21f825e6c65f09bd204e7ac865f236118761e8806b00d2019469b919f179a30cc30e86770d0218246f888130b16470a5e6c3d119ea34dc03283831aaa2f8c032802900360eac2158c35086e107461d836900ca019c5fa81cb00d2305c22380dd00b600942b887bb0e6e1d0c1ff84e109ca300c0c28fd5033630945e6824322d535561e88029003633d41d58c451aaa46c434084de99eb0194622806b093e33d45f14d3787a200a400d8c45093610cc1d54c31986230cc1f08de898630f6c1e98c309a0318ec7614c45988a0f4407080cf08de10cc69b919100d601945f58d0107ae33f269bcc450cea0f4407080cf08de19cc8df4c5581ba033c0d481f4988b0e0c7ea8c451a6e31526e7c0f504820a1c3a08f030d3e001403a4d379c0e01a40338dcf07ba37746de8d371a9d373e703806b05a6340262acc4500d63f541c1806900ce31546f78d391b4a374469bc4b30482200a62ac06b070601a403383db1a6e36846e784af100531167ea838307a246441e880e1019e11bc035806900ce019402d8c29189a2ff460e8447039631641ea85710486311c215843718aa2f543dd80f122d50f7e1ec83df1889381e1e891909a07340c70383e51c11340e1f08d02a3930f5c1ee83db1c1d471e1008e968d2f0a3434b51c58d3a3c9a8e1c597102146ce62883d3189146c624f91bd093e4682880c50722014686014801b075e179c1d5438387061fec8e14bff98760f5461843838706385c07080dd10b614cc5ff519b988e0f5462c4e1787ba46ca1c1c7fb110201ac03291b10706213c264919b189a381c681c3e31c2d0e0e8e48d03234212748d8806b00ca31143f091c710e20e0c42185e32389471e3f0849d00d601942f091c5a30240dc607883103d204cc3f751a1a3620f4407080dd019e01ac8e38e1508de14648d084a2a3631fec4408d0307a2471442784c91eb246c28e2cd030ff622048e2806b093e0e84438859d1c2e471e3fd91c6a38b4714261885aa38b0f44014801b0756127c03582d31bdd340e8e2806b1ad6340a8e2d1c507ba35ac68651c98fc201cc40451c58ff601948e283d917d9471e3f084cf110147160328beb23870f4426e4c4b98be0f5462551c18a7617342ae48878b2e))) (q (q (ReplayFast.packedGroup 6 0x455e2268414a2a3164432a513386e6115420a5123830a0c5288cc335061d43ce18781d90309437e29d85cd21b33a042ae50d38a3210ac22684a308f611e420d4a198b46165c50c50c583d2242a85dc0971c56128c252836d025600da855c52309cd423632085231e014156226841aa09b133c485503581ca0cda80ec523172d3dfe04b84a3094a0db47bf500f8a320e8c81a500989862e5a41dc01b10753fee1908e069f8711a40744faf863e19fa7c6c5cd20393d8632183210cf9315631e86548c2b1d5c3bd461398aa184c30a85b5228213b262ac7b720a61d8c62a4e499c92406a7acc37b06da15a2702ce050f953d162648b309e870e648984f3385fa3c3e0eb811d03093bb63d386549d9b150c756c6490b0d3aa629191868e9f11d480d874f09113a4e39583409c37148c5ca4e1781c607ea709c69d1d85382e29e85ed0b6d38263c887cd0cf9381e8178e2c9c0b1ea47934de9839e03a26e2c7710f4e3c9a6e0c8cf076e235a6d8c53b1aff18dc7224d778f4e194a41ac01b106935ae3188d6a9ae70a943084d7187d6162a6b7c229049107e60e781f89ad7173429d9052885314442144d698882403a6b2c5dd20a9357e08086ba8d6703c43594d579aca35ca6aac08922ad351e2cc91229a87018486c4d3781e63e3269ac1cb2011343e1498f329a0f090c74947c781ea1f1a5fcc5cd17f1340e8e48d029a0b071c8a84cff8a2a44ca67dc0ff215533d614e90d299df07542994ce382263d0a277c47709dd331e147824e8f8703dc3e144038882100a3e0c2910f811eee03187ba8f7300ec3dc4c538a2e314a3fbc1db0fed10060ed8400998b1a148464cc183a2052a65fc5cd218932b608e916699330aa485d4c8f86423b12646c1d51d991e6e076879a9913176c82644f583b613d20d6c04f0359320e2dd8eac98ff15cc3434c558c3e13b2629c17b09fd312e22d901298930c341af4c45840608da620c6410cf530d62ca85d5212930ce14d823c8e731ce400180111ff5309e101823a85cb0b942e14c2382b246d260dc0f50d0d30661a58ff4980b0d4c3ee4c0386ca0ef205bc0ff016d1a1e806868697ff08047e14bfb9bea37f42d68dc497f30e1c8624be9967a175c5314225844a43cc6ab4be791de142c44b4bd38c9a150c2c34bcd870e0e144ed488b840a0872443c47909f9217e3168f5310ab153c01b482d86d63eca401c2091d511fde22b91a28fdf047477647e98bba154420585c08fbb041c0fd42f78b16161c17b81508f57077419b461d853608e22c7c4c1098e2e021ffc5d30ab50e0e4278221897e216a0c6c5d31c8901062b991628037019c032801b031a0f4402082210c3a2fba110c3d107ba019c30e8d1e8083006c0c68383024a0f440f1804107ae0f742c7822107fe1eac033806b00d220b433b8609190634b46a9858b031e15cc3fb47ab80ce10cc6a3422187a20f5c1ee80670442351a020c3d101c2033c23783830036019c03280411796063c0f181250fde0ffe28e81b68083006c0c6806500ce0f441108be880370e0c00d81550081088e28c84a880370e0c0c6801b0082054c1e880650c3a2f4c1ea8c0c8083088c0c683d10f561372014c50708ea122200dc3d1044601040c6838301c2033c034806507fe1f840aa8bd300361fa40148803180a15c444587dd110d200e24d83d1233e4602014c3d100d601a42c58609233e05541e8801b093619da00dc02900360ebc1d591a1179a200c8b8865d09b5200e034806517a6200c2b8861d1809200e42a81271c351fa61e887fb09661fa442f8bd30b42200a5e9c0650c3a30523f4c0e1019e1f761d0846e8f571f743fd43ff87fe0e0a3a1c67b1c6a3b0a346c4e10a591a262fb858a880313dc0c2437f86920cda1aac751091108960c781891919088e0c682251c2e088a112c4b310b5088e1c1822302ae1f82111c7e100ca06348cd80650706054c608804107a203740678029003607d40fd835522fa0f448cf40a18c520c02020c383024a010488c8065031a0f44033822317ea0f5c0508d3484470e0c0208155180601041c183d1024a4464050c0e101ba033c8d74071863e4712020c18d00ca01040388bfe80830e0c032806700e22fd4087818d07a208845e980410b1e10742158c3508820da405086c30446072c6b58c38814301a40328c1701be016c01387430d5a2fe42008c230b5209941338277014203c4612422380e201941c1806717ea063408780e101ba0504259918e84430384067843708dd01c611080710fad08860358c8907a206341ee80e1019e08846fa842b08dd08860c683dd0fd20e0c0348da91e1e37540338d3d021e00f403a83d100b6023c220836904421b0c7fb8de7044635f43d581bd0d1a089478a422381c2033c1a7846f06fe3f52110c0671a7a01a46d480df019e016c3448bf9044608846e28eff04ee06f40e482cd1afa0d3c6f347e9831a0f741c1803d07a2038406f80cf00d601a4033805b004e1a7c350872d0d5a32246d48d3d021e11bc20e842b086e37d465c844106d210040508bf90b52099c1328dc48fbb12cc3ee47d983961f4e2598140831b0f4430e818c8d63431c15e461d81c20374067882d03ea11bc28e918086ff0374067851d03f1063630e838300d60dfc6bb86b11ae206342c7806b0fa636220c6c06b024a46ac01e8c8f01da) (ReplayFast.packedGroup 6 0x41ac3b4517da5062c9426088dea2c745142474f4581aa14ca79dc5d12391207e40f8ea382f63a7271bce371d852f96072846e8e0f0ad43378e510e0e2c4e18f909904dd219e3918efc903f207c2338ea3103e2f945898e9d109e210c433887d02d218dc93487670706407a751c81f1d46219c5894ea3903e3a8c4408b129d47207c58987fb0a46216a589d247043648fc74e8b13232d2e4622b8416962705dc79d481f96262e9c5c88b13103e2f9450a8b3116fe168c26486590f4e1d4401483811e8a2d725c8cb1317222ef2589c81f1626458c5f28a0716562dcc2d184c90cb21e9c3a88f4516e6470c5a883811d462e3a8b1cb1317222ea2725c44d082d2c4e5c8881f1c963d1410d8be523862c4c58d89f70b46137c478808500e6133c62c4b138c6e11d458984c9203e1d9c74e816924d2439e2748f938a462d1a589c63716263a740b492690ece458c46f4e4b903e392c7a2c6851f25392e5c88be516be2ccc5c083fd07023a740b492450e9d207e5f28e4b2396392c40f887d1e89207e5c88e4b103e439c595481fa4ba18dc7a285070c6620c440f8839063217448be525d91023d128e5c8351e89439e00d8f458bce3a740bb821b248e48fc2b483931c9d392e5c88be52386497c7258b8114ca2dfc5b98af3167e18bc18c83fd0f6e1d8c74e816909de2daa725d25f17ca470c5c890e71c962ef45848b5d16622a047a2838124b9439e3198b2b14e62bec8e58ba89c972f945c891c31c9618cc92f8e9d02d2439c5af8ae514b6472e31b84c92395439e1fe8381249a1d3a725c63324be2b645898a4d06321edc74e876302d249a25c8cb910a3a41da5c8cb9125022f948e1925f167e296c5a88ae50c6611d418c8e9d168e1edc0b48523178f1d8c2744b91a5022f9474e81690a56135c5c88b6b14ca2dfc5b98af311e22c6c2918477098a0c645e38e4a9723107492f8be52386439c5958a73174e2bec1c0928306322e42873c633083a497c23a90e707024a0c3a7875907fa2c2418c8a80a50712f426588faa1cf2cc456c8b25149a148c18c8e4a972318cc92387b70eb21e2c23884730436006c91f862d0c922e448738a6ca5032f94341830924ff135c333527d80a606d293dc2e7061d44d684180d103a644d2841c31521060c42919cab1246611d456052798c52140293bcb7f0a1a2d7293ac2b5230d49ce101858c9ecf1dc47b3527188ae1052932c2052469439e87385ed0a7a426a8e1d1c324c93ac60b9819f1d6149be1c091cca4db2d7c92a8ba91c7a2ef2935c1b1036a03ec05a526988ea38f2933c021006a0eaa932cb3f0a122dca931c5432145497e92f85cf24c3174452d525f96ba175c540525ba4b6165c2cc89dca47f15242a3923ea4bb0c648e6525b963e168c4fd52598a0e2ea292bc2b5068149565d484751701494e55884c9153d49462838afaa49f115c299474f8a0e1d3a926d24d24964912926cb6b1702130c58d524b897e13245925249878e162a923c093005a483a922cb33097a2e6291cd19f065205cc0a582f897cb1e7c1d383950742146c09982d51fe2159c109867724722f9491f510b8c5e442a921d2370622074c0d8479f8a3617842b4862b0f3d49060498095062548fe01b923d82ee483a91dd23b098e133c592523b91be130c47d52399fe206dc0d890e902ee033c01b4ff181263fc291bc1b1036a03ec0fd5055a0aa10f291ac29904c9320e1878c830c5948ce5609227154e1edc3b18e3ca4630db420a522f8a7a17b484d90d4a30b461433e4c418a463102916c58d0b1248ae22e83c6a45307841884f438bce3d0a913cac10a122a9a89fc16909d942ae23b90aa8e07192c1878311100605cc0bb913e81331c0c3928341068e0c7c0f1830f036e093404c8270a44b0dec2b452238eba1d9a910c2b51429487e2f58610934326842ea893ea43b1a042ff858b24370a6c3085219975214245af52178c9a153c31652158a462e62909cba90a162672908c803061d3c061908f00a41f0c5418882a304c948362f18519206d482e5ac8509174548262ce89caa40f148c5c9520586fa12a2901ce430ca5480602b83aca3ff18bc88251fd856a28428fdc5cd0ba224ea8fcc333061d47de4ce851116bd47d6572851112b547ce2888922a3e32d64288899690bf193442f51ef8a2611e48f6c05900aa12a28f5cecf02d240f28f4c3211ca1479e15a8e50a3cb0c8487351e396ee14245a151e18c9618b28d5cb730a1625fa864c5cd219244e2777d1ab1dde473a8efc5d50ee1475628791d4a3bb12cc78151db8ede1cf28ecc507174d475e1c38758a3ab141c4c651d380b20eba8e8c24d0629473e2f6863f0cf5473623a8758a0c70e1c83151cb8632442a8e4c3190f7d470e283850d16a146fe1268f8c8eff1dfc3d2502d83c640b2791c5390c723c8a8dec64d05fd41be39286cd02cd1d66319906e8da31d643688166a3770c7c18751518c7245428d8c5cf0c661a543bb8bf8a2970de48a551af897e2e4a52ec5cd14b946ae29e85ed0b5d468608582cca33f0ca41884b6396c617542e98a5e96c72a1c2eb8b6294bb17442e78a5ca3373904139474d81361efc3a68426a32346444bf8511167d4646286850f12e5463e02880b2a3030c841a1517d8992442a8b8c5cf0b9a2d628b5c5cf0b9a2d928b3c481030613f28b1c4cd203d)) (q (ReplayFast.packedGroup 6 0x13aa7c6c3b50e0604cc2e6853b0c6e39142cf859d1d3a05ec28d86311f1a1e9c76184bb09560df465f89d1136227843bc8319072e4a743de4f8d876a1c0c09985cd0a7618dc722859f0b3a3a740bd81690a361dd43b28cbf06fa12a423889e1140e38f423389ec8e070ed431b870316fe3e3448784cd1d861e9c3a88ea3174e00a41c3922716b93e363818a810baa2dfc1da86311f1a13344874f8d95022c2418c8b7f220a3a8c8ec4703876a18dc7c687029f5f299426688ba9f1b475c3cbc9f70e9f13344554703876a1e5c3818637239627dc3a7922713d91e5e38183b50f2e173431b86312396441c2ce8f8d13ee141c882831913613e365798ad908ce4a6a381c3b50f2e18dc3814bf98a4629ba3e7c52323d51e5e31b817b0a2e0c4418a831f049a3e32381d1cb140d158602c83ad096b00d410e43b5841a2fe40998e9d02f62ea428d8bbd0a76220491c92471732485432083b5097612ac252837d00b215847158773040a38cc7d7830e876b083474e817b175205a43819219244e2c2c5fc81331d3a05ec106816917522ef491c8703243219b45cc864108ee485428d853b150618c440f8a170f9e0ad4314862b08f602642f187770eba1e5c65f8c35096a0df45dd83b520aa16340558f7a9e77190409e8c8f0ebf1d7c25b470397f2146c099820d177a14ec54192390c622e6490a84770c821c0c7778f3b09d22c2c3b392330f2e0b6456751eb8f4e1e943b28e3323d613a28e5c5cd2395475e29d85cd23ad384e31b8e129f1b3b0c3d387a50f1a38cc7c68ecf07f6148427f526d88f24a1a934c31924e9352e2e691068f9f12a41be8059197e08743b982051cfe38cc18786351f5d13ae321853b0c620ff492e84eb06fa1d9c3b584a90f9e11c423d867f0f2e106416c8d4aa4bb32fc1fe87730ec613aa79dc63106323cec34a876b0eee13a465f84712409475e2cf8e449e4b0cdc15582a70b152fe640f820d176e475c1068bbd1e4a3a8c74e8169244e2d7c936925d17f13c961068bbd150648e48eb863116160c6493492591e4a1ef43bc8cbf070a119c5995269841a2a0c5858319247205ec1888315063e093450b82b525060d0291ec7010e4548ce7549232a47317542e68a8ca467425c18188032471489e3428ebca3af08345c0508da11a19628e6c5910b3e284a8e5c59f220d44d62ea85cd14d5441e329908d9c86441a792cbbd15062c2c7928b5ea10f133425f88fa9d270c2c16a476d8a4611dc09e8703a50213a2106c81f041a1c0c3b68b7b02660c2416a476d9d46083440f8ba30a0e083440f8ba30e061a0c1848e9d17260b540b4819b210e3bba381c81f041a1db438191b116f51c0e106881f0eda3a8c5d18a7d160a0c64381476d841a207c9468b5914fa2ed4564913516f642345d1850907fa2c1418c85d1253205a45c9861308ee093471e8a11061e1db415a831f1d254236106881f159244d48468b7aa26b083440f8a7d160a2ed47518ba323fa44d28d8c30525211c0e2838633041a207c5da8a7d0ba21c0c5c9513586321744319850723d1439e1908340a11b05ec94c47038e060c7c846420d841a439c34183091d3a2e5c16a816902f604cc0cd8ba716fe0d748ec831f1ddd439e106890f150217543188b0906324a345ae8ea3174e14243db876321ce2dfc94c8b9702d211dc29184e8a1cf18c418c85d50a121a543a987710e4611d41c391cd091a04940b082d522520c145664f25863246c2106c20d0d060c2474e82d50346066c7ea83609ddf190423b8523217e19fa756c3fd21553aa6018923c841b3a8c2e68631251a3aa433a86730a0a146c94f926906323cec8eb876b041a192c18291cb05a9083618c923302d2420c10680e301a203943248605059a1842754d28d1d4644d494c813302d205dc0b982d502960c147568ea914e6296c5158a6f07fa148c2778f25191d3aa618c8eef21ce489c94e8509056a3aa45a350e7863217343188f3b0f7a1dac3bc8cbf06fa12a42388e3d21cd3bbe18c85cd0c622d449528a07056a026472883410eee1c8c65f8701084a44aa756c52b0b9a2bec57b8ae511a62a4c29183fd027a3bbc6a58b07082e3a5420c837b08b23ab289ad28d1d46207c934928f226949a65398a5b2542299289acea3251a4a7c8e185cd0c623cec18c876b20ea475c9198169226a0c42919d1c30f6e38cc91992a324d23e4c64752a3a5462daa8ebd1c3171e2dcc4818b5108e613048eb529fa53e2bca947c64b0e060c1419a820d05aa05dc02a928ea54b0c8456052a38a46323a950ca6f117613043a7529f95ee4a6c26088d2a53b27b42848a06a5372bec3a78ae4a533146c0999242a52f0ad44fb5295863228aa949c2b504dd4a4609982d49f3b0c647ce9128a51f052c7bd82fe9db71a043258edaa51b1474944528b86fa1582704ce090b614a262f190748b6314ec2d852878a2e05ec81c85012452493a740ce8122714a161148574a5071c8c380826ea503488c25b51bf95fa0c6453a4fc388b2452c20d446188c23f0a8a0d1410b5d3e660358f988d9b1b343924b6382f6490a3a7c3fd070e00a43a7875502d21e448df831494bb29745b148f3956623cc09e8b6c841b483c18a8031041949763b18772a47f3b8c1e751cb8252068c9078315041b00d4241820ca1bf18c486f51c9870e00a430a8562a0d7) (q (ReplayFast.packedGroup 6 0x40060df90009e1315cc7848040a3bf18c48ef52df8c621dc296ec5090d294b6e0848f20a05f40bc32a50cf853e433a96cccf7186e055469c469d8d3a196296bc091012e10f2959c093012e1402623cd03188e4acc62c4e159c4238541ee8c56a5ab0bac31652d38c52048a968c0f901694b3e2a383950ad14b360af815317e52e8631b8ba08b03160431652cb8c9a1632929d253159d014e10b8052a487146c92180369c2f034c70b5189a42a2ea26f6c1d3035d338601b8177062104e618881d32105014e029924d027120d6178862c8fb73384604918917c504e641a80538fb604e40298133036a06dc0e78ded0272014c099926f1fe24b1c727526f872a11ec2544aeb8bee170a41dc5d70ba22baa41ac099106a20ec93752bd849a4af2937c7b300a61f6c09c821b258e17842a28e4f0ad20e4c1d5836d06de441c9378b0aa5932e042868b5e906b20d404c4cd9812e336241ac13900a6178481d87a70ea219dc96388350c12322241ac5450ad20df404b907106da103441a8e4ea58f05dc09481b4906f11442994835906a006c0148836a50704a40bc81b4a34f18a49164eb19cfa162a6ebc179234d0b3607382cc9b0b0a6414f85c2827304e428e86730bc236140848de09b0b04e43ed81071df607ea026c04d01092f960688be48edb456c6f041399bae1f6c28e851b0a0a19cc3b691150272086c16a8085034604a426f8311062a43c46c282d7066a49340a592ae9b0b178485f8de0827319cc6eb85050eda44546c2851d0a36145c02985e125060b5c10d84df010a0b4c75881af061e05a40b9817721e214c4926814b17d618442f5929902714a0e3ed830aa22b178488a525ba4b6132479ccb2f0b32278277dc0e31df5375e3ed8dd7053a4682758c5450a3a145c16982eb035e18b418692c69baf1f6c1878299234136ce02c8568859b035416647db8d0a17847f786850bc219dc3ed819f0352416c16a4d858bf211346444d1d97d64a623edc217249a14143b685450a3a014c2f084df0436021468e8fbd191217dc2fc87db0346467c82892828fb7025434281af05aa05cc0bb830d06063ac400d815117d61f6a68ec5450a3a17848384cd986da00da5f5cd1d19ca2fac0ac8cd89ac327dc1148b7c9a3b30445fe815f1a3930460a98155182133f66c28db3188e375c67e8f391ac14b1e31585e10b863ef42fc92c586f2104a961c2ff05f607740a5526f95060c64937405380a64b062f08569042e151404c526fa3862d7c5998b811752175c93752bf8bd638e292bc31924ad4af62f585c2974319045d052bb854e08e2927d24f0a014ae61558604a56f363c62c8ddd1a9e1e746de52b583a207ea7ebc62f222538062f08fd69bb73634700833d1bb54ace1ea8c4ca56349c4280417582ea13f2921c12b02ee490a029c21700a54abe69c8c371ba236943ce8d789bc3378430852ad9c9e04a416a524585fe047c3164f75825200da029c0531ee922de45b9244a433388c70186791c413786229846e9b7f11442374d9b980212cc6284c2b9a6212cc6ec41399b7e307c3a18a0f140a486409c4c1f9856366c1238c1e9857090c1228c2a9b7f31746a88d931bc21e746df52ab855208e271bc6371c6d094614a82508e8718dc3a14dcf80c2373a954c61b09114a9e6d38c391ba634ec3ce8d7aa48b49145c052a3891200a42398b8e9bab30ec6ea82411b5105c60b881aea543146c71580370256129294fc5211c094a765858af309922b6294dcb6b0a462dca94cc903251f148c47d473980c61ce2941c64f0c593f2e08d862c841b18dc1064c259f96365c1228c249ff314747fc528183f606ba93ac8090b3221da752c2291d49491e50b82291775469e24084fc9f97090c1238c169c0b38148d348cd86563f2a25ec8cd248e132c25e88ce919b2bbc56a84c5119948ce91984bf2466133446752479196130456b523395de131c46648b7916e132426688b2916f291c26788b6a4470e147405221a04a0c3a8c9c64708ee0ff42848523096e488c273510782f61402882c62909452e8631f8ba0a17f034c06883369d570dac1e54ea38a7616ba5e3c265061d2bd60998e92896f148c25b481f8c6e472a33dc13d1a7116ae23a847315e912de23b8eaa85b32f1c3db420d8c82190c55f41398c82148c23b90bf0cf5026640f820d01322edc7c68099103e3a8c5d1820d176e3a740b486371d861e9c3d28b931c662ed453e85d10f1a48bc5d9875b0eca18dc31784770a4613bc25b867f234e16ac18f8625061e0b6440181391591402628d84a48edb1db404c881f041a2edc7c6c90b098e2e4a741d1af16f5215618c82b523d11db640f8099041a2edc31b8ea317462ed453e85d10c5e3a74882816906322c149198ac912161db45c947039562141c56044eb8d0a0b2c1b043b58a9a215209cc64d027102661da86370e06146c2758a810266175474e817b174e02645849233159a243c50a859f1c8a3c9c30f87a70f4a1dd43ad911d06fa12ac25d8b970a463aaa04cc1330baa146c18c8099097612ac804837d16620e5c50a8b5d0b3e14247414099863204cc28d8ec30f52488404c4ea9a42e00da09cc75b1c6611dc29184b70cfe04e48c944eb8a761734381851b076a18dc75481331d3a39140b4817302f6167c7c6923302a2270c503920d253a27b42958a010a46) (ReplayFast.packedGroup 6 0x22d29a4c4cd16f5228671b88a09a2b35e4604815d1a2949c629c9270999f05740b18165199d05d628b8174a6070d9484f43b180b20ec287ac0ed21e945ee14a82450d693ea60c083109bab1924659c5f71f51325600a83b897af30cc91b8aea97a30c540ec830e979f2f5c64a8bd104862f3a64ac245048e32525ebccb326062f5a612cc251ba9355e6ab917b182933a667488aaa2eb1a049a593490cc116ee31685bb062933a64e881e9124514c6298910901d12f7e8ba8bdf17da09046764bdf99d2090c5ef497da6a625f42658966a6a713142608964a6a3175c139534f95d2026c4af534d8bb236142fd8610a69718a4228852b0a662f940ed923ea25748a42994191832244aa9a4c5d90d0214ac8cc84d6925f0c6418d892ea68f41c41d4534588e612fc24553438bce4d0a66ec475024e122a112c22519b91fce3f9850f10a14d0e28c83a125ad21ae423850910d54d0604880951e7d45061fe85cf2282139a674c245048e33a299fc30922414cf609e8d16a67717a47264d339aea056469953398122024c0d780d7019a07ea99bc47709d13dc604b80951f751eee3dd8f711a094a2e238861f25164c3a99ac5e70ad14cce2f29074a407173c2888770a273480c89c533192b6142c57d532f806e060c1884c4998920a027dec545006609748158fbd062a11640c18412a65b025404b8fbca657266c2858ba6a6530b5402a92849e6b3ddc1b0479b9e6a1e6a721ce430abd1d863458760a3b7476c1df4f739ee6304a993c69f00e94c967b9807aa02310dc8084e818b9a3a02991c63d205d4c862648b7aa63f1334486531d8bfe4b6a1e9c5ff0c21011602283d2a50b0974131821c8c8b1914942531ba35a30cc308531984b20c527d6c0211f594c5e28c83a10945433e22f90ce98a71034629522983b648a2968c51d0a2e2d423afc6410ebe19fa023c04725a141ce0289072a62b015c2514aeb8a962baa989c42f009e41ca988c119023613f2987c51b09514c362fb9002a617025415292daa6130a4c1174c7f889231fa1c5c03f06ce107c1c5930781da01e23aec44f079912e628c84aa85c31c5c3ae82e10c4612e2982c6330a1e1dc2672c0230105337663b8cdd03163392981c241193d4c061698360a5ff091c03e518da31a05940ac8d38a5fb00bc1d652fb8076027292ec50924b94be60898140a5ef13840c242bb84d20a1415d482d87ce20b297ac36908820eea979c03b00ed4bc625888dca59b11349184be1803e4bc242dc85b259a2f82978c03307593c366378c6118ce3c3463452b582a631b27f9c1051fe5040608092b49cb7077c72d523784120a8411b41b1a46e07440d852ef829e0534068801f01054bb622a8373079d4bae7bd92e58606015416a5275a0320eec008c011002e3a5a8edd1db0be9213e2ed884ea4e316442bb523f881a40528e7c117029946b6154823ca30307740a75173899a444e287910a9a0303d47a680788d371a6c68050a98c5613f4280837b24e11b4628b9074891f1b442474fe1863646027dcc13320d13ea62a585889eb71e143e6431386260d7c0e792da9ddb0c0c16a4edd842e218270ec2c70d0a0d7a6cdc62f0a220c6c8894d5380b233626a0c5e5206d34de25f805b80b640ea694c5730ade37c260dc28718351a6632186991d892da65e185d316d1349e1308255013134960d081849a2301747ad4cd3879e48fc01a82ef04753346082806503c21b12627c3731d2a42cc2a583ce9857025415080e8982711041b483b896c70f9c7dc488787c2107c7f04881838234da43ec1c302810d461a8867690ef072c7d443d386ca0f4c243838890e303fc226842f0166008c209485b82be0564669484f8a8a170a421c513110d20e62a5902a906334ec6098c38904f145c5b148098b7a10523fdc31f1c251f8683c80988fab17ac3a143838736465a15fc15502a63052013d0a900f1006e4048027110245cc013888110b61a0406e806b00ce0194413801b10620afc33191ad0fc204f41c18c4f1e4a0c846a0824517ed0e0e034806700ca2fc4688815f05a6334215fc01b1062209c013888110b61fec06f80dd00d601a40338649066e313c1908dad0966349200dc827004e220400d883910b61a043fd806b00d2019c3f0813d07063b448138c4f057e12b46934383804e220442d88270fc204f4340884f09823b7415fc027110201a40338649189e348c32e8d2881c317343ba9094804f009c43b863924ea038477642218bca1a14163861081c3009c93a88770c7219543d28e330ea2006c41c80e101be01ac033885b057e21c4110854510fa18142f691cf1aa612cc70e42bf804e21dc29c801b107218e493a8467031a210a110c85b232e119c1be839b1086213c1c1850d2329009e00d80271072167c9728871109e150c8cb84670442216c1be88432076143402dc7a70ea24652013c7d501be01ac034806700ca016c013858b0bd617dc7028e39063e0734974882706420c94418830f10b609942938d9b04ce0b1c15f8c2aa5d301a4033864d06014b9e18f9028a057177c81552e58b3e21c4971c5e125c30e6c89852838b064aaa8eac51725052bae2ec8aea9ff302bc7fc4ea38b9a3a8a883c517220d16c62e685b0a35747548d551398b9a44e267fc5dd19fd375e28b8dd6a103144c8404cc1822e330277fc05f1dfd))))) (q (q (q (ReplayFast.packedGroup 6 0xb6c63781d303c2319463c87a1088612bc63a8e7d07d631da39ac1b901ca075c0ef8c6318f2110c63a83730b7a3f4420d46cb817e001463381b90e6a31bc3658c7903be075463087399846319239ac1e118f21b2e22186c3a5da31d21dfc0f701ea31947358bc8841306e40ee81d903c2318485687d318f1050e14582c0822701ec1f183dd18e214bc63940dd83a2073c630873518c5001608986c30e720012004c78918dd00160a18c7d18c200240dc8bc9215e0374079800518ee0efc86b8e870d4a01f41f28c7a8287318406880e3040608dc0a1928305ae31cc7d18bc902b231940e781d5215a31e443b86cb0e7e080c11c92830ad631cc63d844707ba3c2a06ecc6503a631bc0ea8c7901ba050c72c40dd98ca074c0e78209062d00165e48159000a31f41018142800b2f240ac80f303724e4c39c8f510006001477f828b264e03727a8c15900121ce407981b91ea201d400690ec9ea342bc02e8009037203cc39c8f511dca318c14b81d918dd0efe5e48c77272a12bc63c939718f500260048c610227038c63682ed18890026071811305ae1b0c5e48009215e05640398c7d18ca073c0ea820321c642b463c92830ad631cc43b84b3088e1b2c39f83be8d8703447d1400998f62f240dc80e3272e091c63c8c6d18d6311487182ed05ce0b5c1778c6118de002463281cf21c2318c85682770e6a2bac36186911a0a05bc33c8c7509c23f0c63e414381c608e463d928318e608dc16b856b037203447d18bc907ba4e5c63c84471e3631842598f0b1d12050a9cbc1df03c20754630800918c94e5663b90c102ca074463250afa15e056463081dd18de077c9ac5393889211146398c7521df0fac73e50af98ca074c63781d526b13c2e25983be8e730b5c089c0e31889037663d8009979203cc63781b901c6037406b811318fa3c2c6368203188a43ac9c982ef05ae15ac2bd8c730c5a0f7439c8c7903b6318c8568f1121de1b2c7438c710e7e1a948538077090200241dd8441215d3c762d482529e172f240798c6f0372038c6358289067a091c62282d71e3a3c2a089cbc901e631bc0898c6303b64d629c9c0e30b06438a39cc0f303720f7425984470e720a5c1448c7d2723182c6354113a7222f240898c730892080c9c941138406044c9c88bc92726111463a8373037203940718bc9188a0b5c8778c7107ce0f1a9c9c113011606e407186b8a7230a5c1458c6f264f4c9c635535f85ae08da993c3351dbd3efe02e82950ade3a5c3a08007264d3e6e03587b301d242d414182a7053a31a46338c6b04023e6c11686f10e3e3efc2d6935f18e94e3e7348bc8a71711741e74f098f664e2c637938d1e1231a29c5c289052e4e2a9c6c28505224e2e6358c7d0216114c7b44f7d820e3df29c4c0690c5a3d4c08f8e2b09054e1e9ac8c7c9cb319e463e4ce587da339472c4c0385b63ba4378873f0962300a9c2cf7718d54e0e1e883e307920dac6384f9b8f6615c42b78c731f3631f29c0c2a918fa039c071867926f93896006800f1c49453e11886c7229d09462228250a6ff06f40df82f398c20bcc637537d8a6631e29bdc15902a231829bcc3d101d6042408283eb18ca2f2463b8c7b02ca4bfa9bbcc6726eb3bcc63653738ade31ea9b8c1050d75040e032810301d14dbe0df82890e814db6046828f1e293dbe143828d18d63dbc634536b88a614ca9b4c3731ca5429e7a990a6a6cf31b41768c60a59b15c463d4cd1888e334463c51c783a61f7278dc2ed18d93c2691b878985ce31b2294ce7d18e50c8e04691c683ff04140ff83d10d7507fe0ff80f71cd631920ffcc7b052a11242b990c71e361e542fa85a90e1a041403282af24ea0b040dc832318de14a40ff8c791e1211441b490b50f1231d2863c24318f53c6e2b984491e261bac1dd801700811e266358c69051a1e245e480f518fe0f5c6388d5f88564b323c4c44d18d631a414682010ae608b4375870d0de217ac10f809700ca04140258c7b0f1231bc15687c30cf203a463281d518f11e2639f857308921e2463c8d5f18ca020463b84ad07b20efa6afc0f703824d92683c7b31ce933462208c75012e33423c4c1e1106d169e27b8e948a530a1c121856f0b4e16a40ff822d0de21cfc2259365038214a463283bf18e60fb46af41ff8ade090c3d9828703fe003c003820118d20a8c1328267061a0af4631870d0d4601e45e4878918f2112c0e38ee68f130a8c66845a7863e15bc12187b3050e3efc224844b088a31cc63c8c7500d607842d38007040231a4151900b19a231945e4936700f208bc35382d70e1e3c6c19b45a786e615bc12182871a0e08b42d38e531791169e37887890b4e3b3c3e8872b0dd61c3416090c726cf1bc436a87890d3e169c97f81651c254d962b782431dce4d8e046808b18d24d861868c629dcf0a1c0308e970d7a3b9c0ff82010ede099c63485f5061a16a4907517b8ade1d148bd535f88aa01ac2b78243050e42d463486970de21b5438f869f0bea16a4899842b18e240147cb8bc8a6bb07340e28c7909ee318a3f7c7ef18d91d16001800f0e894d6e03587b30bfe402a7b2cc6121823d928a1c14918d930662248c7d1cea11ac8a14149a6b631940a4811d18c60714637834b217e30629adc1bb213a318a9acc67918f14d5e16a935580aa04da9a9c8bd2697175c47548b58ba6) (ReplayFast.packedGroup 6 0x31a41008009003e034c14f8c6b038a4b3411641c584824e3a08ec149057a31f41548c6700c2047463182a518d2080414f8c6b077e0714073808b0012043401986e90dd61be43488f1504a605bc22085a90b490c5e0a482bd18fa0aa463382a518d2080414f8c6b077e0aac63780e7023a318c08f80090ad615e46398c7b04863c74377822c857b052415e8c6b023a0a7414c83168b4b138420d8c74857b0524073811f00660af463385a518e61ad62c283ce8b4b0af463383bf0b4a2f2435a8c6d023a318c08f800900620bb4744823a8d6b091c63d45a58292034c7ec42bda18e0efc0e28149023a318c0458009057a31e422586b517924dcc7358c6500c20efc35e870f064631a415187c318dd0bd63e98c7a857b0efc0048033003e00c417a8449088a1b0c6398c750ad63ecc5b1936907a231c45e48c7b200a1a9c3878787057a3d8c2d242f580c20efc0e2811d18c6022c00486bd0e1e0bd463786b5179239ac3e18c648d6b071408e8c63011600240a480e70066001435a8c730ae61b9c16b814e8d6b0f3c1e3856b0b770f4435a42f5877e4d9463d41c58292039c069811d18c6047c0048025005602f406381c70376071463c8c6518de39d47358cf5054e31f45e48c6b18ce09041608c7318fe0f441eb8c711b7e10ac80a8e8c858300147cd8c7a82930b04639802b004a00140a480e9006611b47d942c1858231f47f6802b004a00140a480e901d63e846378f1b18ce047463180090ae6112485642c1823a047c86b85bb0292001408e8fa118de435c8708c751fda00ac01280e901d6318c004810d05ea0cdc19c82cb18d60b0438586911a0a3efa870c5bd0629435e0158025000a05240748fa118de047c01992b90ad615e463990d718ea11ac20a50d79fda00ac0128005029203a40758fa118de3c6c633811d18c6002422090ada15a06ec857c10918c942b604586e705ae46027f6c02b02923c6c6338fdba07a31ea2dcc5b91fd905260a480d51f4231bc78d8c67023a047c7e88451089a140c7ed8c63089a31d42288c7909ca113c63e858b18ce113c639857314153f6e1048bc91fb631b20a4cfa118de42b463682e9029142b6226811d18c6022c004843f1e36319c03080cb0db2043463a8d0508a231e278ec1c500120434019820106461a5c0b784410dd2138463a86f91e3a106a81ec00504860914635810317913fb620d84150a2a13f27e8c025005600140758f208d87112422286c318e53e8608e903c9e373c6c7e845858afa16143164e898b0231f4224856b011631ec1ee91430d1d002614180311f42002411b428d8212042c0828c6518d62f240ac83dd25fd00267f68c7d001231cc7448fa1021a00ac00282d7215a15ac3008581023e1204630853518f234d463a85bd051a31a2856cfa10506404e01882389fdb3e841418031046e0a5c8098c6e80133e847f680091f4200cc14b8c7d0b064e2a809c7891f413fb67d082831fa300c411b4e899f420a0c0188e89046d3f0e6828c749d133e847e18c7d052e00220a2ce8902893f0e2298fc29d133a246094fc385063e840188fc3047216062bd85809f8700cc7d08283021a001408f84810242318420d8c6318ea18142b5858318e61eec29a8c789f7f3e2463c4fa198ce00947b7c29518fa00142298f6e851b4e341468c669ea343ac63347ef8396071c0e68c6118c61fbc6374e63800a052a687c14b18c1308e14a84b30ae6453a43ec449088a31cc63a80970f4520d608f88348e731174002829f0f66040a39ac2ab0de300141bf46cb853e3c821fac0f302ca01da1dec15b18ed08261228c7a8227081413b826481bb0f441fa8c7b1f4231c2009ce63179100160028c6b00263ddc5e4400598f6004c5e48e6b18ca001463381b904860a1c07b80dd07a20fdc1f683f318ee31cc638857106ca49d436584470de231e439f81df077a12c463040dd80262f2406886ba802731ec0028c67048a004c0798c6503a2073c0e98c6118c631bc16d820901ba343c3648e87000e3bc435281130ad64c22104c01301ea31ac857860b18f9004e009800518ce09140dc873518e615c41ee9275052631bc43e82091dea01f239ac00518ce091400981b90e6a31d40478f510e7242bc9ca8c7d10fa31bc6118c61245600cc7f68c6c98470a4c16d86e70ad6433243ec1d303ba31940ac8c608e731cd463a808f000a319c122873918f2004c0dc80e51f7e31f443e8c7718463d248098c7098470014633806103721a7c61190dc90fb001463382450e7231e41f2887c9ea31cd463a808f000a319c122873918f2004c1e883eb18ee4e5443ec07d0d3e1a8c3608d4318de07740ec8c6118c612bc856887c8e6b00146338245002606e473e83d107d60f9c638803f0fa631f439a8c23850e4e4239ad395000a319c03081b91dca022c63181d703b21cd23e9c245052a45ea064c54b0b7a1622009c00518ce091405f873918f2110c63a801307a20f8c3e94013819231f405f873918f2111c63980130d3e110c63a807d00f24e5401f83eb0fa731c42158be48e73001463381b903be07840ea8c610e7231ba064c0bf0192001463381b908964e4c63c81df03c21cd67b28c6e8d9703240028c670ae2111c1178c7903be078463082db18dd004e36a86d30d8203240028c670d9615ac34b822d045e31a4009873518c2)) (q (ReplayFast.packedGroup 6 0x10fc22080e918ea43848ad413b98d601040658c67017a31cc08e8c61004a00ac002810318de04ec21f8cd101d204245e4879d18c904ee63583bf002631f408e8c610386022c05e8c73001204340028f1909664dac63c410380820efc0658c670276047463080250056001421f80e9020a04245e48cd718c901061df801318fa032c633811d18c2070c05e8c730012043400282ab054a31bc63482db0292040c0b7844709c23c7c63c40138196319c08e8c61038602f463980090ae61124020823118d60efc0ff801317920b6c35a8c6e8463010407380bd18e6032c633811d18c2070c086800505320a746348c6f04020b6c61187c118f21ba4348868d02dd010605e8c730196319c2b9811d18c20434012802b000a010407580e908a2113463c87bb18e9010605e8c730892032c6338573023a31840e1808b00be002435e86bf1de21cfc009823118d6431c0ff80411792005c00383c1027a3b92118c11d18c2032c633801318da0b6c63782510de1004e05e8c730892047463081c30012022c02f86bf0e7e1af477880cb18ce15cc0868eff0dce08c4863801718d60eec1e880730025094605e8c730892032c6338573023a31840e1808b00120434012802b000a0b5c0b58f190dce12cc8638c791eaa31aa0b5c0bd18e60474630810d004a00ac00280eb01d211442268c791a6a31d2065c031019605ac1df861d18d505ae0b480cb02d600c412882a1054e0a6c6348c6f18d61b5c08142518196404a0b5c0bd18e60474012802b000a10fc224844718fa31e415480e90246120474740cb819631ea09dc11d18c2022c0e1810d0012017c35e871d1e7a1a44800832702d6319419c818703ed040e08e8c610116070c086800900be1af438e8f3d0d223f347c8818720020ce40fb8c64819705a405e8c73023a3184012802b000a040c1548fd1019610fc0748109051a0414632869f17921b0478882d71889032e08e80bd02d2040c1548fd10af631840e1808b18e6017c004810d006200140658e8704a621dc63c845f0a6a1204851823682074b4c2c3862b024502f62d38bc90b4a15ac128811d18c2002401980250056040c63382db18de160c05e81cb037a070c09d8c7918ca318c22d830d19ea31a46358201048208b436a869f0bdd160e08e8c6104a2040c6338c6d05b631bc2d38bc90b0616942b582d70012001435a85bb0d870dfc63545bb8b4a1b0c22e8009077e160c2b585a7179209041918c69023a318412882db18de00cc1868c63078e022c2dd46c380120efc2c185a50ad6169c5e48241064631a408e8c6104a20b6c6378c7d1dce022c9b046b5853a0a8c6358c69077e0904191410384a20b5c0188f2f246e08dc6358c69054e0efc0818c6e8b07160c5e485a78066394a2c1c43f04a20b5c08e8c61004a00ac01880050b06169c86081592726319463e8c9918ce0b6c63782ab021203a22c1c43f04a20b5c0158031000a160c0698c7b048e09146358f6918cd160e11b85828b4f169c05f843f006617be03e83d1078d169e019843f021a031c08e8c610d3e1b040a083c7000a0fac63b84af26f9161608e8c61004a00ac00285848b4b00cc7cf45859f92042c6378f6905b6319a2c1c20918cd149e1868c68862f05646324251889e00cc1e3811d07a20c5c74386a507da2f241288c6b0a4e43041f485a518e1149e1df92ff18f514961f583e7218231ec7a48c70862f04746308317039631e41f7c0050a650c5e08e8c61021a04fc18b8bc907d643021dec2450e8a1b9a18bce6b07de0ef46324251823a3184086803304a20a7c14d829d053231f46338c6f18d20f1c1f58c7b0ade2ffc77883ed0d922f248608ff6857b1b1c5ff42518056093e00287a28207023408e8c61001204340158031000a07241278c6b04a2319c14d85251ed2040c0838bc918ca056415e8eff10fa31f42c18238857b0a6c129c03126bd0946292811d18c20b6c100824f18d60724046805f001200cc012802b000a0af437d8f1504a617bc63e829f0e7203a45e4810718ca31ec0ac903d1ded093e08e8c610392023402f800900660944631824f18ea0c5c63382db0a4a0af438c8f15064e401c221833918ca31e464681791cb90c5e18b852588b611749c3431784a2318c09085850db1093e1288c63024200cc22a824f0d6a319a127c45504a2318c08e8c610392023402f8009021a00cc10082db057a1bec38c8f1504a6093c19385a9056a169c7748c790dda149c74386fe857b1bac7d38bfe84a3047463081c9063e093408682bd02de1384361831718ce094463a8e950b52431c7864251821a047463081c9057a05bc004808d09c21b0c18b8c6705b6149463c805f00660f3c2b5825117fe31f4376935b0e36401c63246c388b6115463c84e518e90c5e004811d18c2072402f824d062e43943b780330d8631f436c856b0afa42cc63a85ad0be91b6601983ce8daf0b5c11d4317806610fc18b86c38b060f3a18bc43f18fa11146278c74857b047463081c9011a017c00486d70db21a8c065814918ce0c5c15e45a5a00a31ea18bc2a918fa4e4c21f811d006631ec72983c717920f4486092fe857b10fc0198025005600140749379078d052636d871d0dfa1b5c375820105b6331c11582b51f21047601982bd18fa0c5c08e938b18e504760a482bd18fa0aa4633811d054a) (ReplayFast.packedGroup 6 0x2148538c71019631cc7fe8103023b301463240cb98de31f422d935880f305bc63e87b300ca2f240028079023a319c2c58295038a3db40748c6901960a74046869718de1bac36a869f041601f405e8c612182072416d93930779082e0328bc907c60f946388c7718964e4c6a18c78823b1ecc0028f69087e082c639844d08a23c2463a8c791dbe01945e4808f07ba0474042868e84170a6c3d9824e80f301e47a841ff841608e203cc16f18fa01945e48005052a07147b68c6901961a5c36a869f00f231cc22481ca80f301945e4938300ca2f2403e8079007e02f463890c106d60fa41e441c5852a1ecc0328bc9000a039c21f81c503961e8c63941cb87ba1a1a0e2c065019505be3d981ca8293301418b413b8406429a032d385020a05bc2b5814918e604ec63e8c7b0f660194004800508a6395c0748c7105520a9415583d518ce31a46378ff3048631dc6018d0e82df04140e2813b18fa1ecc032800502de004c635416f98ce04ec63e87b300ca00147908c7b048605246398571027631f47358c65054a0aac6348c6f02de1a5a0e5c0050025071609d8c7d0552438a0a4c105027631f439c8c6b08ba31ec3d98e6b18ca019400280e905060aa415282ab18ce31a46378243040205242b5822d02df1bac38687c2827731ec09d856b0ada31cc0a4c10519c904ee09d8c730292319c0ff9384829305bc43c9371027631cc2248c7b1cae31c41ea836507761cfc08280630f6639ac632800521e231a41488c2726fe1afc1df814918d505be09d8c73089231ec72b8c7107aa0d941dd8f1300c617ac3d98e6b18ca019400480050b16012c10180370a9a161c17b864d18c23b7c91b8ee1037a31ac6348c6f077e4db20b5c28b1e2905262328f68827704147cb411d83960734179410382b24d9a06ecc6103923d92065c085179102f60048e62810b03cc63283bf18d600146028c6c804b070486e401787c6228a009c10b0d95004621f83ee801302f4639801318c60024223844118f21fdc63a40098196319c0088c79017a31cc0028009077e021463580e70b0a0a7c14c852d18fa31a42b98bff23720372004c11d18c2004463c8025005600240de8c652016039c67740098196319c05e8c73020631bc004829d05460aac6358c6918fa02341008573218e45a2004c0cb18ce005c63682d7020631bc05e8c73000a4b3400490c70d8500260658c670026318c00483230a4d005e05e8c730196319c008801718f1040e05e8c73023a31840658c67002231e416d8017820604ec63e801708be4b3400480cb18ce00ac7ed86e68277040c0658c67002231e40098c63017a31cc00480250ae604ec37390c71f0231aa09dc01118f2004c6318025005600140478c7508ae13dc74780e88207004463c801318c600140738103011e468c63a4103820631ac06980cb18ce0474630805f0012007c78a86eb027631f41528c69038a3ba209dc0bd18e600242b990c7045d040e0658c67017a31cc08e8c6100be002414f829918fa31a42b9808d1dd62ffa065c01118f2032c1508c69055231f40468009053631ac1df811d18c2017c1538c6f03921afc3a380dd01ce001429a40dd8026318c05e8c7309c213dc2018c748197004463c80850026318c08e8c6100120434012802b00620014805845118ca03a40de81051792056429684f718ea023c35c4085804a00ac00280eb0d890046018801118ce0214153935f0022319c04282a7023a31840e580bd18e612cc0098c63001204340658f19011a149a065c03101b902160088c67006231bc04280cb077e31ac14d80dd82d615ac11c40cb98de02f4639810d023a318404281cb0966002478c80171cb102160088c6705ae00c49c0823680230474630801105b603746374011802231ac05e8c73010a31f42b980cb023a31840e584b3001204340b58e251e3103760088c6b017a31cc0428c7d0ae6032c00282d706fe31b2065c0bd18e60474630810d05320a746348c6f05b60af443b4085802231ac08e8c61039602f463984b30026318c004810d000a0a7c7e880171e32021416d8c6518de0d3c083817703e5005e0098c63006602340478c69002e31d2042c01118d60a7c7e8811d18c2072c05e8c73096600240868f031e324ad416b82db0e6a31ba008c11d18c2072c05e8c730966017c004810d003e0efc0088bc91cd631940658f030d7e056c39f8c7701ba0212065c08d18d2004c63180bd18e60474630810d061a31bc16d887700833e1c8034011877e047463081cb017a31cc259800904824b34008401788b216f40c1841a8023406400883c0802702f4639811d18c2017c004808b0386032c633801318d604ec1df856b008231e425984470d7e1cfc78583c107a2005c1b28e9718e209040268bc88083040c637802b0026009409d80cb023a05a496980bd18e601042208c7518321632020c02b002631ac0208025000a0efc0a480e9023a31840e1808b00be00240868f3d0d2205bc2708e8e8207004c63580cb18ce047463082db0205004e0098c7d004a00ac002829f0292042c07441498026114c63e413b802631f42298169062a04746308005002631f463580410276032c63382db18de3e2463c802b004a03a41df81c30012022c02f81491e7a1a44086915b0b7a3f0a0a4cc6b0082004c63e8169017a31cc012802b000a))) (q (q (ReplayFast.packedGroup 6 0x144472082748d27145c0bd926a8d23151402983998732465a347d17d163623c42628b6a83ff0bf417f82a703fd1a1e28292888c3b359c6918159182d17be91b830f062a0a9c0ec83368b7714e415e45a78e420b7a2d2c7830c89161629b8619222e170a191c0630645160e2bf8fba8a6b1a1483e452d8b9a488a294c545019233fc028827900cd12e618e831b14790ece31983b288b7116c25c89ee8a4f3b8c1e34525804200c409b44d181a6399225cc9e908b60e044f1445d825e04a41da445b979a27a2222c447095a0ee43b084d0887f113420943e187c2220437183f48837110c85e440380aa01440da43ff9ef20fbe95c830e879b429475443c18bca46621dfc11903090ef608c81cf03090eee07d80b3809e02ca1bfcee307950dee240847f1c9d0d362eb85d314e90c9e2ee91a486474c0c2248692862f00c400f821c85ef0dec20c42f58a324a22179c5d30b9a2d5a16dc5d9261a2bac730916c858317ec7e242bd870e0ffa156c1e906861cac288866e853f07a48a3429b8a1e049c820428d8b1e0a342668b6a852b4c7c5be42918ce20d6a146c58f17310946128891084a74b641298cd502c62fd2129c15d02ae2f8a128d08711e1093e95585c28463038c11c422f858e0d6a09dc069027508ae8c68d1484170c742eb874c84130c742eb809b0a22466a0e5c397097107261cd84a70c56465a0e2c4770f9d05be6de82db1a9d05ae2cf8a0082a30c8492b41498c5204cc987814386fa158a08ec25d15d5041e28d84a507e24c3a081c473070e143424440df8632477a06ec01f025249aa067c5df04ba171a065c2eb069a0cda064c40d1fb9031e4ce850f170102f601b8e2b07224c3a03ec5dd0bd2026203cd259170101ae3398671087a019e07f80b080cb189c17d404185564342008c1191a49002607b816a800f07646f64005880e1774801400380060b5c033800518cd000e05e8c6100ca2f240048c6502b2000c00880eb008231ac1428289000e31a46378c7318f60f7497f830d0d3e3e146314067800600440678f6e801300440838c6b00060a24637828726ed001e001828918de0a14634828b18fa0a1c63387891c75000e0018011000e31d408e8c7308da39f2003c44301bd000e0038c6726ea000a003c0bd18c200440328bc900ce000c05e8c6100224d8c00381bd215d001e0208c6b001202f4630801101d603540328bc900ba1d0478a8ee51b9e1a7c375800700fa08b41e883b70ad60f34639404182160042004c01101aa034c0668fda800702f4630801101d601945e48c6f0392000c635810718ca0564004806b18cd000e05e8c6118de000c0048c6705b6031a004c041000b00440698c448007010463780bd18c20044069808d0006003c63482050012001434f86d500f23114633407985b608aa004c01101a601945e48241046e319a002c01101d601945e48009000a01d40848078808331bc0088041021631aa020c0c9001a0b5c05e8c61039200440328bc9021231940ac8041027d032616b80c7802203ac0328bc900ba04240858c65200231aa035c2092369019e0ac90ae802300440638c7300d6019c0658c67050e01945e48241077e0174002844f019231ec3d980e9054a31a404680dd1e2a0c8c351856b200a14bc63840dd8192031c639806b089e00143d980e905560372064cc7b019231d40478c7d018e31cc227801100ce032c633828700ca2f2412083bf00ba00142b78f9b18de037480b86e706421c240a140dd98de113c00281cd26f903260638c7325da032c00280c718e601ac7838067055e31f408182ad18de0044633828700ca2f2412083bf001205241e88d7101ba054417a864d26ba032474a4149818e14a2081c0c718e6113c00880651792019c0658c6704820b02008c0c718e601ac03380cb18ce0a1c0328bc904820efc002843f017a004406e90c118de42d46348103029231f42978c71007e01d434f8c7b0daa15bc34b4149800a031c639806b020631f42228c75087e019c0658c67050e0efc0328bc9048202f400880dd18de42d4634856b0d2e39f436a869f0a49040e0818c7900ce032c6338287077e01945e48241017a004406e8c6f018e31cc0358d068207019c0658c67050e0efc0328bc9048202f400880dd18de031c639806b000a112c2218c7d18ea0aac7834011818e31cc0358005272631f40088c79088631d41f58f070bfe41ea063c149018e040a0a4c0651792019c1df80cb18ce0a1c12092cd039631ea081c0670196319c1438065179209041df81030ad631ec0e5811d888e037a081c0670196319c0328bc9048231ec2b883dd10f2306c74280df802231e2065c0cb054e0a8418740cb80d200147838c7501be032c63940df80d2001422780de819701a400280cb18f2114406fc7b301d1032e0348c7b00ce01945e480050f6603a42298c7d0ada0a2c3f78e9080cf31ac0338c7a810b0a648bc4079a6f63192033c0670ad63d4403387b3000a15bc2b88c7d18e60a7c7cc406780ca2f2403c806918ce09144088065179201e40348c67048a019c042864d05fe019c6308065179200140a487d6810b31b403c808501be1bc2042c065179201a4633824500ce02146308009000a31bc97481c9236a4dec08e8c6c80f31ecc0328bc9001200140b78079048a319c6368f691dbe080c1778ef3087e) (ReplayFast.packedGroup 6 0x3e9e65683009f4308cc9654f9f825600da7cdc3b518e93e6624083cc9f2f045c1124f91822e0bfa7c3d24525853e1628789969f030c6c9824f7f823204da7bac40b00d5161618f85849edf10440674d818cf236027b6c215209e05dc74a4f6b82f6412472081e121053a3610a803696573a3458d49db93be040c4ed4b259656148c5924f69815e14740d94e85a46e3ac269fc51d1d091156300915d08aa400a61fcd3f187e05646c04f65893a0b527abc6e91ead3d8e02c8e2a9eaf146c6b44f558dee3a7259ac59916693d4671584a49e9b12a423e847b1e630854797c20f006d3cb6616833d18293c865f08f1c9e3f07440a740bd8a3602bc0da81771fe2085410780bc99bb32b40d846f7862e0612146cc35056a1df437b8cdc8037006c1464c8b8036322a63dc01b18f531d600d8c748903006c240470980361c22377c01b0ddd1b2600d86c88b07006c2c1437b80360dea1dac01b0769117600d845c879b006c1e642c180360b02783c01b1e0d3c7600d90a69aa7006c6a940138036004a020c01b008102f600d80bc9e37006c9974f19803640ca788c01b26393c3600d930a9e17006c96d4f098036433a189c01b0625338600d8ce09e07006c9214cd98036336277fc01b2559233600d88cc9def006c950446180361182275c01b09d5217e00d885e9deb006c7bf472180361c82778c01b22593bae00d91369dd3006c7b64ee780363daa766c01b201539d600d8e749d93006c7c042cb80360b2a727c01b1c9d03a600d80e8806f006c01b4e2b803638aa717c01b1c5d3b1e3c086449d530c6c0f483469d2f32b417e42ad86360ab274ac57f205528ce31d84bf203d24be4978951063a28ca748c5d30b9a2c62746c50f12d50ba617491809d1307a47ab47598eb2186c8854d778dae35da742c0af1ff206d41fd913e949717542e68a5292d3292c99d89689d0318f46334e7b8b3e16444f24e65803615142068fdd04c614c424083a51c0114c600d923f0302411c20685150bb211ac29882c104c21712731c01b247e411c20685d9061a17142358e749cb3098c1874bc18a2e006c0bd8e59207204bc5e04e5982f6314c201904f24d5394e316857f803615fa720c2151c81185615e86150205390600d90652072096424041f3839e066c0f94e3f87223b4a71dc34f238d38d600d812f1ee9389600d85df18d209742e28bd1002538260858f689bfb045c0a54ded86ca0e22038c52100e137a61208d2c9b9f1a1482f4dc583ea0d7a6dfcd9d185e09146f34d69a0fa02626a1c5e3206d34d61698bea9a670c247a54d298b2a46da692c5ed0e89346e289905c9a2b1cac92b4bcf9aae063c5e740b5816a06ba687cbef02ae2f72683c13319a933d677a86fe8d3712fc34d850f19e934165f783d71a3533fe193862b208d33d625f91949783120459dc26306292ce602b927c943f11e471845938b26287c5e085a11675287e2cd85951671164e4f38a1d0b26287a298c46308d614c2409c5e7074214644094ce58736134c33086710ce6422a66ec5951c4d335628d84aa99a3189c31484d32089331e2878127268932664c68c8d8a462622645c0931bd131fe700928498fb02240478c8a98f7024c71f8c75077d2e1e3188633170d31e63288250851b38ac2544251851a094263bc47715e131d63168481890211fc01b4c7386f24292638c04b020a39a2637c32106363d5a0a2c1c309620512636c0cf08b240aa635c5df0aa6096c2e14c6984ba3cfa633c62f1e59202622c8808850f060c240812280030a1c07a80011a012d0e58b8b43070a2d82632c0f5048e3d348024c639c5a38d47b04c619bfa34a46d44c4f88f2120409b4075807a03cc0af807498470f5c6114c4b811a0a1478a4c2ba4762cca611cfc7007e4c925b2c25d109d29865308b650bae2a22530c5d50ba629825e1d239151217445e14c1b8baa174c52d45a78b4e0d0a60cc6311d0130464b5850b1655007600e92fc980b18e42cc8654980711642094bff82b62f625fac34317c73cc47934adb97c6167c2d18ada97c748244e94bcd81da43e25e4ce3321a92d8e67382bf1a3d2866579850f12b527a673483f885272dec2e68b7e851f0a4c1478d9485532c244cd81e9121d08fe714823f0552213a43ec5191d751b5e2e986d68d93042436448778a0e337235ac63f0d690f8601f83e0902307849b542bb86124ce2078c0f105751fbe31c92708faf03d497f47d383aa07ea39cc62b0e711f3e12090da8f8711048ce470d87d61c323e0c2791d8d1eee0e88f168f3b03b4979478980764c1a034c06918551e1e28990308777069c1dd476187ee44ea1dec19b07791d362ec930c8e8f03fc80847458b9a382239cc47f234d12de32084b68e6b174c8e447218a3642ea38ec0f51ad11c6e0ab8c108e33167450c470d889e3cda385c3e71f611c2602a8ec88dff070c97c46fd84d24bea37dc4f71cf51be615285bd20491bc61ea93028ddf04c409583b4854f0a9c11e46ed8a2e1f82374c5e51fdd1b9e314902685bf1c5c16f46e38c923b348b786db8552311236cc5e323311b5e2869062853718cc14d46d58c5e3712365c72b21cd1b2622980408cf7131c33d46c7863a1a52362c3a117b51b0e2cd82291b711af623c91ef1f5508be342822e8d7334cc61746b58a7a449234ec1c1037e1a7234bc31d0136)) (q (ReplayFast.packedGroup 6 0x7dc83184d90c6e38041be829508ce1d3c1f98beb1d861e9c3a888ab0b3223d48ca88fe849f0b4c17385e106aa418c2a28213049e0be40c487b308ca1242127d0f1049d3e5e6568f96a0c70b9c10b809905ce06241aa82170522119c14a874f20c612e449190878b322662831d25f23fd0c063d99062852317843d992e506063bb410982910602418e7788f190ad10c063d9811706020be2822c5f922b11d3e822857b0a1a16645ad423984724aac90d4295852a16643a79044a0bb43c418740658a9208e4032504596fa16644fb43558ca20b9c0c484670f66178489892e30c9a150c1be839f042631d48e1825124c611c482085eb06a941062f0913107ce2f4a81cc64d0bfe08d42c44355a0761d0c3d38355253540ce4cc81e9121925de49e85d712ed407e249862c831306243fd8f38a03b463c140501384ca0a640698de09fe33a2c79b4fdb8d0a0c7c1a4921f1c6d247e69b891e99ef30dc67b815f1af13f1e1d09089262d3e9e4b285a3123936362a48fcc9ac733143d982210d9208ba148d2bb255643ac1484d0988d6118c07447fb8b46165e2cb8a1283130b9c2f087b30c9a2f6c2a180591f8e0b9c2f0818920a2498a0c4c65105ce3e9c5ed80590a86193402987b307420e4c26a924d245a08cc6388c75006e14ac7e59263271204840fb87fb1b1a34246b18ce90312168c4b54fa797b601642a1864d0bc21ecc7d38fc7a59e48b41198ada9f4f3e9c5ed80590bc21ecc8288ea107993e9e5ed80590a8619343d98393245a08cc01b8fcb1dd924ee18c831b12753d1663883f89e23174c2e68b669deb3f6c8244df78902140a173c2e71bee0b9c8e64e7ba39a37da586cb0d0b32274a739c03500460872709c68508a6182c2368c8b06bd37de42f8a10989f481c5d14b358a1a2dea593ccc105f1217e2cc8bb28e330a542cc8591269222b2292c7191cf61c6459a89e285231a14148861088ab2ca44ef91cb164d0b9e6fb82e70c9a0ca48cf885f189e149404c817308a9313e3d982211c3a384c788485f85ce467c194920d189e2f940e78e1d10bd313e1738df70d0a3d5c8cf87b3077e144c6274e1386623826181822e8a4b1494972821c9bef3bb41734a1f8d0a1ecc16583d301d1115634287b30bb211542fb82cb0c21217e84b919f06521934232846d1f4e01a4401818105b51ce6165835e8af714344f6432f81a23d12180c331065e27a2173c7b305ce1194180849188da16e222ece9d0132287a180c7390c9a11743048607060215ec248457d88f218b2248c62d092219da2bdc45d0c9a15ec7df43018c9a0c041198fbe86031ce432682e708ba17dc3d985ff13d20c043168e2b042a2f1a180c64d0c56153c2a6857b1f9a0c042538147073a217a22ec2e708da1ce432687b31a3a08cc22e83eb07e2161c315854d1f9a37dc254445d8f660b9c32687391a3a08cc236857d0b0e11746fbd0011bb70214187457d8f66193468e823513d208cc1e183e70afa3f3456d84ab042a3bec8004d1d8f6616242c5862b0a9e15347e68d1c9b0340745d346ef8c561bbc0834d1d9ae20f9c2534adb9c56428a4f4c46508da03a20b5c16b13ee167c5bd416ba35e12fc0b5473985ce1194173864d08ce11b439c8aeb19660b6c2c080688e730b9c236865109b21ecc39c8adb046a03a432687b30b7218b41888fa90242120c01183c306de27a256dc2e708da19343d987d48ff739cc68e47d58b723efa39cc7b305ce11b432685b9061e0c447df880300d205f410a83b48b730ccc809458183020cd418844f1995a0c42173c2e70ca2137491d85810a421f54326902d08a213c22c0d23b0ca2137417385810bd61d0c819847910861e1c289921720223bd22c0d23b0ca21374173864d0f6640b411984f122be113c2c3903908ba407c28990331b1913c6119864d0f66382422e85270b0d1176315854d1f9a1292173c2e70c9a17f429385eb200e1d0c71b852120660c7c22e85810b7213c418845b985ce17f43268527200e17ac3a18521206638dc18f845d0bee0c7c304904088bb193496587391f8e0c0465685b90a050b9e173845122560b9e56d90070c9a41146c0845d1fe2457c32884d5200e1ecc04c8e41206637dc7098d8d0ff60b9c13b8dda88bb401c8228d81046619343d985270b0e152c2a6845d05aa0b9c04c821519c14116326902ca08341e49084fcd826a3f3281ec5331d23076c2804b15962a3a4459b50398a3618ac37784a49c131ecc28c900117ca38223fdc7fb061d40ce59290318b4616745084e979d2e0c42803d0072062167c59384bf163940c64ef84bf13b940b62c585890a9a3eca6c8ce3505a9360632884df03ee407c6bc8d911b1a0b9c6c0501f99d2167c2d18b2ca0330c5c9ab50179c6a06da809c33501d12c5674885cf1629404698a84a4a0172cb42cf89e0a00f168c2ce84c913f1400633a86730c21377e46a859d1195376e0f1833d1bb619e46ef4af98e1212a246ec8dd0b3a23f21e2c5fd078a162a56bcaf90b3a2b5a7fcc44f0a4d3fde23391329fe3176422a4fed83c203a27edd02d23053f6631d910b0ab234da799c3291e66467a34bc5d70d2d3f4628581c49f9b04b401b4e6788e60a6a627c64d25ca3bb462783cd0c5a0c5c08c854b1cce42a27e4c32906b93f1e39c90a49f8b18ac2c44fc38a1e141c4c74fbf8622) (q (ReplayFast.packedGroup 6 0x4ac78c49299c362e923a1cef1232d1b1e23a9102839302640e44549966a2d62275d1331abe0fe2264c2cb06b50a5630292b901c613aa0f0c93b0e8625720e4c1e10d8e08dc14a84bb039239ea173cb0d0b22167c4ea41c98f6617841c192cf1b1a072214ac1e1031208dc32887b3052a17841c192cf0a920b9c7e68e9285cf0a5411b81e107061524313862b0bc24b3c3d98fcd05aa3f6c342830f19060b9c81242958d8e39ea0f0c29503c1093e2648917063224520f0c1e10d8e18dc51f91911d86093c3d387a50cd61e3471987390b3248bc26489288e731ce449e831912bd1ce618d831d148107860f086850d8e08dc38c85e120be119c28f821b04263a740c183008a07060c90741e18d8e28fc34282370f6639ec2f0846d20be147c0f08fdb1f521194275424fa3fe140c2cc8739049e27cc2eb89b68e73246c2e78928852b1b1c14a450392ee25a41278b6689d71a140fa873883c311b42f087b30436084c180803305aa046408d90370a3e1a1423291570a06397c27581e106b92a2e2c59133151505c61098e4f1c6a05c2545c4fb0c523f1250fc685143e3f6c527c1f106bd1b1e04c86c69493252c2888aa6940747cc4f646c783121b1c501823717b60e7c2f082130602194474e81191d251b2e36587b0948f291c51685cd145d291e2e885d515a11b1e50181890ca20c2c80c8a03046e062416a8e9d026a222c7bd830f0d8e0f140ec8f890dee3fdc3c349a1a3f62682501c189046e291c3428455149240945014a4b86922f1a524c0d306563712523c2c50f663b7c81283c514360b2a51fc467046d28ce9398e2e94370cb41874a03861e1ecc4f7c32d13b70cac4f449a9a26a299c2e88b848eb33e145bd43138eb227da11bc313046e3ce23c5c7c90f1648ba4d3c99f0a222d824b6c511133125a62eb85cf15151fee18e8926862708dc3fd424f8c5e3b0c12787a6846f0c4c11b82172015259e28d8d4081f703ec14049658a3604cc93784a508fa393a189c313031219443d989650bc24b3c1098fcd1d260c4c4b287b3042617849678fcd046e1b14328868505aa404c6158fdb061d259611b900a92a317a47e743d987b230f211bc237042e40c2497cfb30b1516766f783dd186d10a608c908287a703fc8c743c78a22142c552423787a6167418985e1259e150c47a8189042608dc1e384290d8e17fc8124429878e49244018be51e4a0c3a11bc0e70bfa08dc227858a87a716745ed837d0626150c47a865100a6168c31783d3099e22ec474842912451b665f592991c290f4e2ce83130bc24b3c2a188f50ca21ecc029818904263f3416a8ff11fb61a145ed85e106be182c1e9459d83120c4c36c859d123f194457a459d8db21674826859d132e247c2ce81891592265c58290c51ff5247e49d8743863a28fa36cc09906261a142ce85a313662a8450d8925115a174431e831d099e442c285851114121b644f7436b8c6e19f2189c313042e1944926831306d61d0c32880531f4e18dc76187b10e56247c49785a30991247e0c489f70b462b5454e8a4711bb0ad487347438ca24934189836b17b60df432880530e8619b449785a30992247a3a1c3130c6e2f6c1be865100a61d0c76185a30f4e2cac8318751232a29242e88b288e870c4c3288bdb06fa014c3ac863720861d0a3acc50f12451d0e3ac9195135a174450146c7861e3a740ec8f2489930c7418d89a687a7184476f83aa86d70c4c32880530bc20dac26483d31642291c4b285d1063a40dc282924d23fd132610b831287a71a141898bdb0bc2062410983d3075617ac2ff9025061e0c7c9258e36875720b42c5436b86d6168c4fb436b8626085c18985e1206e2f6c328805306d60eaa22ac0e3065a48821d5c4330a3d0dae264818906261ecc5ed80590426178434283d31d7e0eac809836b061e162c30586c91fb60d821e9cedf07a608da189d00706262cb418985a314210c4e2cf859d13ba1ecc0c484550b3a167c18989bb0c6e3b0c3d28e330d8e3dac5928c8f15b11b1e2ce8ec30f4e1d44363874312d60c6c2878fd88e87167446e8b2912ce173418d91728d8f2b5c4a88cc71bbd0c4e2ce84550bca18dc3d982c70442358c34285eb0bfe3b0c3d3878d0d8e0c4c59046c78c6e3b0c3d38751044217ac342859f0b3a179413387431146277c4ed8523198e3afc4b444558c6e11543638b1d149e2cdc2e889a9013225b24d4c31d22251b1e2d18a1108ab16742cf8a4b013218dc31789a913ba115448c850f14661b1a831cb2b22150c4e7ed85b1049a0c4a550c189138a168c55043b5876a162280fc565203d3e5e532850714e50e4e1c993349d4f3f2c09b4af980a201540db48f587424cd23eac54708f63a9a3a7c48109f512465ad850d16f907fe2488dd080cb189c31581ff022e052c07181dd00c912461238c36874f150c1d38ada8523007c1d3829086ab142c2888b5485cf0a643084291a59e1ecc2b4862b0c4e2be2127c77124064982095c12b261d062617385e106aa062412783830a920e6c31587b3259e3f3425486730472189c232846d0fa9093e17381890f66418c700838f049e084c10d846508da16e4670424f8ca20b9c0c483550522418c3d9854509b2084c7008ef1042e086c14a846703ee02e4127811f1f2e18b41788d79210e33a2127c24f05ce06241aa86510522) (ReplayFast.packedGroup 6 0x4328830b0172028c4e38a97119219643d387b10ea21cac0f38a2f056a495c754831f129e4a4455a82d5209204948808ac683cf000405c86510616079c00080b9014619643d38751105e194418582d52522049455a91011ed62b1a051c0b90ca20c2c000863d0ca61ec439580a311b222bc12588bf056a495c18f8a3f24420c3c1888299213a34ba125c0010ca20c2c05c80a304961f94000863d0ca61e9c3a8929111ee0b5410b820f024a364448991010dae2424476851702f611fc20485008caf015444540a381720004051865104970c2c0f3c2a903ee35f2051c099042e02e4133824b030e000431e86530f621cac3d28e330ca20c2c32b86b5176a174c5ae851d015e285443f887b0642323c63190e71ff6112c15782b30572078c0f38f3d225e06cc356830d014632d235ac91f0cae02e412580010c7a194c3d28e330d6a323c79585210b26476235ac0b916fd195e328830b0172000431e86530f4e1dd4335866d123e1ecc16a812516fe3dac35a86570aba2eb235ac7a70ea202e430f848b16fd092e58480b98172231400086b50cb21ec439580b911e6270c12582b51d52252a125c0010172092c47986b50ca20c2c46e89c30cb21ebc36787a71b1a18bc49681e92406289c52088150a320e8410d821300363f34092854702ce0e0c0398a2491bb000432c87b10e56291c46e8a2b056a23ac754894c922b00d401985470e8523ce125809891d7174484648dda11a271235ac0b91525092e10b80010172092c2e68ac88497423456440b9817223ac6fb82170002092c31e865306361ec439586b511e6237445d48f38c7a194c3d8872b18791ad631e86530f621cac6748fe0849737dc05c88eb042e000431e86530f621cac70c80010c7a194c3d8872b19d244a448a40b9800223ac6fb80b9042e092a33dc2290d69092e328830b11e619ec469863d0ca627443d686f5147a174418e8ad900e6092c8fa8fd684970e845ed824b04522c1a33dc651061619ec44840b991d637dc10b800101721944185863d0ca61ec439587a703ee35f46748e111c3207a445d88f10ba23e0270cc15112713846674865106164b8c6138d47206502e64758651061637dc10b800103ee35f467480b914830b5474e821b1efd02e697184670436309c05c8d4719724d3c520467b8ca2137433d89889bef23ac6a5c21701310a7e18d829e91d700046a588eb1a7128fe7708a3e9a73194418581f71a7e35f2475cd4b0002247c328830b11d6119c479c4df1bf123ae328830b0c7a194c3d3875105aa04a4092865109b2053469c88f311d64d145c94d4b800218f46a54ddf8f4e1dd48e04dd18b9e28d26e2c31b063224ca67bcd0b18b2057c6c7467b99ee4bbc33d40b5829e42748e780d103a202d267bc67b029e473c0e88cf69b1b0c6c18c892c9a7f265c8628b04910f03b4443417d805605f268ec7b31ed902f609980bc9783447c5e04593a23e3902292c5250b251bf607686fc92cb443c4b24cc78a2e41623e9c1090fa50e4e2a3839298fb022c63e4b878c5e2e1a323c05d1dc9009e02e80268417144410542e18c8e0b82443c043110d320e07b936e98ef14248a04a6ba4823c6a51cc31d14d5288e63b88cf098e255e448831d1161250e4a1831d1445233e51c831d12ad133e26788ce98ef0c6418d888d098e24d251bca37063a25524a9cc7712a60c7451a4c7786320c6c4984c5d98ba290c18e896098bb0c6418d893e987b07a47f04bc79c2238641eb8c5c970b09446fc48eb91e614345548b49027a23aa467c4c3119d2cde0aa8d4e966b0b4c9028562965338c48414aaf8a16319a4a3c9470a1e141c4a44947955e142c4a34aef98ee2bba2adc00106fa0e5c2ad8a4923e218f48648b21933614445ae469580021b522adc62f0d2a319c3bb86190c7618f42ad8abc963b128c255847b1f992c367358f3495af0df469f4ad5932e0c7453e457b8af627da550c03506ea38ba1aec14f230207441ae49698bce3f1a377cb7d0a1e26622c4c5891236142449045898a22142c4f5423781fe40720ecc8c706422352000c00115420722083c1d91e9d000600081c9046e1ecc2c4851b0dde04cc7a6810707ce18a423e813b0b1916260e482370002119423687b30b12088446685ff12d1162610a846508da119c2f281890ca21ecc10789771c56407491b85890c1215e483c830b05aa39a424e84a107f1162680085890c4e34722c4c58b1ae216244169104943f07a4637416b841e05aa0ffc30f17a20cda000c1c9042e39ec11b8465000105ae1858d908003072410b81ff0bca08dc2368001058e358c0b58a1e800308dc23681c9000207fa568c651061500060c487b3042a25dc1078aa500023c9484183c302ee00da000c1891dc2085c2b5826707a219440b98bd103a605ac13c81af05a63ca426c8da5184a30dc0008dd0954b0c4418781731a4e03a20ffc23708da07fa550c2171cf507fe11b846503fd28fe91b830e93e745c45da49d5830237da14ac181245213fa0ffc1c9042e072414a81890ca20c2c3d9816b09b207dc6bc8ce9042a25dc73481fe92ef3b9c13b8bd0852b07242f282370442358c0b582950bfe3f6c4b4ce13062105f6187831104aa05f407442958f660a54110493da452420a49dc17d024523f62c888fc852317843d9812b8a360e0c1cd82910c56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34cc001851b0d1e147428b83030f66125c2b08c471f661e8c55085788ac314ac34788f7164a383462b8a3f08b612861228dba892f149451988f680074dc400184a106121372001c92d00b2128416986850006125c252847b10fa417c1d64497800624b424b84a106060c2416990690a3215842b2862d072a3ecc10b88ed0a0a2f940a78f5d17d6193c4768ad70a564a6470a88148ac323b45f08561029a08842f584530e8e2f9479b818517d63874112831f11410afe15f8c00925b128416983090606000c26e9161094e18ac8cb8fb312d224b23d1d001058a2f943d14ad78bee1d347428aea958f11ec02c8aaf90fa0eb254bc31d0da905be701816f256d12869b884a092ab467c19487d5995a0be2250c95500061a1483e84a100062554342907d1c022a5c3ea82d50bee2bac09a822111152a5e7b28e70949739f48668c88948323b46fc47d589ba1f52517d2e51116425a4aac0030d0a21f46b189550ac2417c250c4a105a92556001868512aa137443e8d6321021f545ed8be51ea92556738868500060bd416a849d0cee18347f884b48fab24b410987d50f66253a476c8ed185524be76993431c5524b66998525210223dc4768a3291ef30ac592852b1c4123b691d89548f6b146421e43ab9b4a05746914353986224b2174c2e90ade15c46f942e99b4215b46d54003a6e2000c342907d05d20eac1a990010bf217ec0848c8b20b50eae3da82e980061a1483e83ab096a0d84800930106be136c92683030bee0ba4779875d0c9e2fac4768e01188e14944518c59145e36f2476c05911ed0eae0018685058e0b14476830306120d243058c4520fa0eac1888ec90c9e24bc10d88f71c0124be92684db0a4a4862476c60b058e1a14001927f11da4ca416a8fc9147e0eac327854503923802476c84f2031238e44586068f6b0b5402a813702320c441968f5c8d67089470a88990a46226a278c2e909e1181e2e185c5012e15fa25ac3090d060d821c0cd8f18b205646a74201858a292a0e4c0571d4d044e02b83ae80074dc4001811308aa3d72089c0030d0a0b1c83c81091eba3a2c23781cf20b61ed2001ca9714821ecc18484db249a044c342835f1de60ba45f5838100061d741008c4700b2072425a4201965620520e4c6850bc2184415584530c09000e342811306be2a5c52087b30612136c9268ef305d22fac1c08e9b0c0e400422988cd01fe000c0e489108007342c6e58d8f18b2332c6de8ddd0402063c00186b28c0f1a1433b905f0c0e39cc49743818d0a0d7c10b82210556114c2f2868506720cb44668d0901fe0e02089ca4106920b14089830e902b238c0e488148757182c2c588ed07563ecc31391971ce5238613c8314870331241d48380902b238444988b311c60c7440a4a9785a6290666289139482406247bc4331fd523b6305902c885b10b48ab473591ee244c484873511d912d625a83ae948f3b7c770835a94671d7462345ad8b5a388a517c2411bb922560198023026d0e061128cfd1126225c1c088949447034c07181f4938f09dc9324003807a00ec00149819a0646ca4b4c62b0c5228ca4aac911098a2e624a7cfcd05a924b64968dea928704f4567452d8c6214b249ac05503f922be1cd821b25c219d416988ae925b30dc1eb8dee8eff1dfc32a491d8a1214444c648f3a6860e8428c85e724de4154028801b0422019a475c9210a0e2472473c9550a162bc21b6cfc316ea142c4c040b988f202e41b6850091cb142c284897291bb26642858ba491b7248c2858a06919336344a148b196fe143c4cd48af8426006a43dc183062921ae25f8d76905f4404014812515ad133e28784ce902b17447eb47e586360c646e284bf12691ebe5bd850717451b3e87d886a8d6b495c53e45ab8a1a296a267c50712b10e4e2d58aee85530e8468d424b862a2f441df41e78726393a05cc4792562210a051c0b9159a02e448780a30172079c31e80010caa1ec439582a91fc2266a0f3c0b91611028e05184cd0172247c5bf40b98172231405180b9098e2aea05cc0a3000218f405c81e70d6a133c12586d71f5e174463388f10a1e227235ac1e70172028c00084cf049618f432a87b10e561334532897f03d23bf44fb44cf81720262125c0a32466079e05c80a303ce1b3c3f284cf0c7a000432a87a70dae12ec31787af0496480c4b486b48f5f18f400086550f4e1ea436b84bb0c5e0e6c84088bb0ba23a0428284a320ae046c23d87af2686393a267c7e50d9e079c05c863d01460004458889112ae174425d84cf11960e6c8408aaf11a11f9636780a30976259236bc31b06322232367c0a303ce1b3c48f80010c7a1b5a3d7c7af2406142c47347af91364b7444a46cf8fca079e05c80a3098e079c367863d09760004537923b063217441cd809918ce42042adc9890a162e3a0f3c65101462bd431e80010d9e19543d384c70172028c25d8a6f24763e344c48a230ba2037c285855b21022e3a05cc2170f5e02e40f380a30002227474185cd11a60c6c740850f11e11f9646a853b0b9a18f40008e448f5f085c05c81e70c7a028c00088d30daf12ec7c685cd21920df4840889d0636319c28589028173028c2638001042e18f405c8b928d9f028c2638af68d6b239426188da84972264261889283cf18f4000865101462bd410b8e830173173429d8e448147) (ReplayFast.packedGroup 6 0x280c2e989c30c7a1944697445588aa12fc51380a2897f12fc22a85d31e46028c79387b10e5628d467e873915d6222c8f78dea946b14448fa8a031656495c49c44bf88aa028c25f8a278c6e063432a89858f4a38cc2c244bf8ba611548c88cfd146e18dc25f8d768b0b177c814825d0b09115622a8979130927be7098a32930b43dc2f280030ba618dc791818d0a762ee46b182210bfe34144f48fdb0622073c70e49838bee08824bcd0f7000611764f7902888ab25e473980030ba6194431b8f27031a1e9c29b853b0eea2c842b186d5070e261451f84551d3a117437b862d1c460f1432749798a6a14142ec86850ba618dc79386d51e4606343d3861f0eea158c1c38979233237ac49491eb174925e63d9800309e6260a498c9530baa28d4513893106424c8c0f488b4924f18dc4bc8e45063a14ec52f42e785ce0c6c49347c5814627448f987c4947309748278e7d17a200cc0c2498594722612662c2d52652092a5e4d09517921dca435c3fb049a171a33ec5cb0cd61e943d88e330e5619f466283408c7718ec435448d870e12324bcc63712f2475c48d4e4783121b52403c51119f91f162d489c3124607ae403880b0c5e31bc1908e5103ca07ac3e28e470516112c8864c818136320271fc8cd1c3933969968e64925f0e844974ac78aa22b1a668c47b1c7d05c66688ce481af035c0b84e818f663daa733c4c11ccd0c8e1ea832292ef1ecc4bb49d581ae275273ec0cf18da104a038c59300e2412267eccfd18cd39ee2868387255235da738cad709e7152c342874d1bd64d3483e89e909e628ca734c6850bb246646f54e41a37647124dac3870ac526ce4d98591136938be56a86d497072d642eb8a7c9417024c04b84fe93f340ec3d3875113f216442cf8a0b005227ea4fcc9f90b322e0c0148baa9797295c26688b5a6a62f2c45a4dd188f2428a3a7ccd90e9d290e78c857c8173144c0c180b8907720ec6e88a429c3315142ed85c7208a213a401d097233e43c470c47d58652425c40187d49c4714cc20a87869c333c3c17c47c58c5e18dc3e24e1183be210a706c39f071e3382701c4531ef11e6e3cd8bcc9bef43c493d4a278ba617545134df38ba617544d54d2f98ce442c7c6859f1a5d37be633871923fd37ae2fb8aeb0e9a48dc730858a9b3309146cc40cd81ae024c7768091019a4a0245dc8bb150534be6978a169b8b101c074426f863209bc91e92569b77009471047c3a5da1f0a4fcc9f9005228226d6d20f188e38c23e1d38b0b890da618a8bd10ded00661b480190f8505e6201926a81bb145c0bc80dc9b23443c0998f4d073a0e347974d8d96fa35dc5ad4b69a2d62da221cc5e501a60b0c151901d08720a02070c5950a76038476348f3a302053c0e88e1c913b23cc44e4d438c5617024a7c20f129d23ce263898885530aa44794b498baa175c5a4474384261d0a45dc8bb098e29ba697ca01098e22aa475c8eb0a16143c4fa4d198f2e285a3a1cf190e851b0e1db86c291c70c5c4714d178a2a350a511ca2306bd344e70080009a0b2e5c263890e99bf09741254cbd8c623e52658c3fd0c25326e0a98d8e99271d741ef47a397d6333c5ee871b0f4530665468c191511301e2e185c50aa2104a42dc85b19be301c0aa8d1297ab324c6588bd51936320466b8cbc872b0e547e647d58faa0c425c2c4d91709336e16085c2919f336c7b847e5806e10442c144bf8ca228dc3f284bf119d340e8f185070a1a2d5267ec61912ad24ce499850f0a16298a66dc62b25652db623a8b6c926724cc283893695e31ecc09a8fcd0bba2bc2662c2af243d32d62e9866e98c74a9457d4b47968e26725b1c34d16a528d62e985d5146925065b1894114890efe9078c47077d25065b18940988f038c1328bd0978314842f58cfe927b05ec49e8bc0987b427484181dd83ba0c42605c4c10636399a5fbd02503fd2fb65f6816502b62fda5f6cc0b02ba345a089c49f0225205683d8fa50b810afe40a82bf17d92cae59591f4986305fc0914113912a044a27ec17f09f92f9e6828d1897b305ec28b847f082214025c6c0e720692e2e5c685ed17152d062b7856d1b590b7e321867d05be1f2a3f2c7e50632250618d894094cf0c8494e4a5794ce174c2ea8a5694cf299c2eb8b4091cf133c4734bcf8baa2dea51bcdc5146d2f2e2ea934a96c70c7418c8962968f07a45854b378c563dc47154b2b86422922593c64909b9255e31890d88daf1b5c4ab4aef97ca2bba578c3911eea3f3a577c1852105226e5f3850f0a0e226a1accb2706b12b1e2058fdc88af115c2e24a69a49e13f21e1c3c31ea63d124c1c983063a29a2519c32d062126062638b46925b0aac92448f79a162cdc62c48a18d0a3d5a2d6ce1f0b5a372a40acb6302be056466d43df988e340c1ef89808fc32f3c5ef47a397de2f640c78bca8d9300cc1d74003a6e2000a24bc579075200747d681331ec61292032c54300c9000e0018685092e1374184929124fd125e69984968af3146c28e83a8892f125c34280030af2014c3648133158e1292364c00300a6125c3428ebb075115e624b80030a3614742b0c05307510d86342900106c21b241ad449780061a1424b907d0fc1125e001851b09ae000c24b8d3300a5125e2bc8d631a66000c28d868f0a3a145c24b83171ce6120c7d98c470ac21ecc97283cc8af3)) (q (ReplayFast.packedGroup 6 0x1a3c4138b250a5638842508c5685eb000c185868100ce12f432e889105ea0f0435e42f580060bd44478be521062ca40c286f71cfe18b40198555087e3892448c4d70979223e3e0918f01a607fa25ec2d300060c2c03384bd05ea41a44478be115dd223e16984bd20d2000c18582f5094e2f9459444bd80ce000c18584bd075222362199288897b13c41699371000607dc25e8c9311bd196e8af8f368af3277445189bb13be116c09e84c11a8912ae4f189191376272c674863118dd125e02c820f092e197c32e933b1e41125e2bc849709564cec32d8fc08f6b146c7a647a3848630a23cfc8f702ae058c60046c9803e1b2236cd14b08251b0e187829d03fd13164e1813d1401019e001830b00ce013475585e1098a1b44946821720ea14ac28d84d724ce3a84347814d1aa6026464485f91e6e233c94c8e150db11316001830b00ce131432e901f09ad1316001830b0d02178498d80671d561984313821b0426085c16990750f6a45d49a684c5269a178498d8003187a10cc02681f7097a1a3c7559127268e147c4ea833711be46845ea8bc10fc21b0c44744c5842e013400183a120d2449c61e91a109891b6645188b3118249a446544c583ee1e7c4468ce90db222ac26287a3131122360fb87e110b622344478891253249a23cfc1f70f3d1ed62f09075042e000c2198cd08f3f10b448c88a319d21e8a216c7e110b6224a033c0670f3e135c4be4067842e000c185897d1c02086c2f09075232e151c033842d09ae1ed4668cbf718a7034c7e9497d80060c2c340906c913f38ac25344bd97d612f4667897d03d2343a361c89f0d8622625e0cbc11245216e42d82bf17be355c123824302a62fc24b5c96b03d22b625e0c9b1013627b24d9c62913652e866d084471b4d2dbe0c48e3896730ad434b4b2ba1e24aec18740fb81f64072091c30d02452c8e7599100956b2ad451089fd13ce173429d838519792b6e1be8cbc91f323e40398b22955b15445564ab593b20c6c4954aad9ede337a48dc64d123529a61fd8582937b0ca4401c8030c9a3cca453c233137908c645382d5041e08c251ec9f70a0e281a51aca650a1e24e2453c31705fb4b0c76c90e305fa038c0a542fb85aa04bc0948f7b258508c611892bb1f224b0a118c2fd05f608c46fe48a5914a0e1c4534a278062007c56d84d69407452c20c49fb89ba23b471049f9974219fa098c51b02622ce498749f182620e7498749cd995a29a24dec64b136718ac7c34931995a384449849ab8c82148c2838f66930b403c78144ab99a23bdc1d181310955260e02880668b5716ac53249318a2624c248ec0670f69239648e88e4926311e453449278a3a14d2472c8e516a1246e8de81172585238e20385b89143494457947ef8bb2336a3f4c09501220a023adc0e301ca18122eec50d15e505ae08a85dd0a3a1174051865126763f5430493410fd205aa38ccad70a49177608a845d0146155c32885dd1d7a182418582d5025e238a376c1770629194e1f88df8864f1fbc315832688bb04542ab845d0b22167c000868520fa145c28d851d1bd61c644fd89f1070e27e222ec115114231e408a88a10d0a000c08a92270dda41f428b8deb0c6e194c3d387750eb6306c87b845c8eb742546c647358ba62d72376c115244e1a1431b86530f4e1e943ba87510eb6470437685570e6a246c73d8aad169a12dc5ab491b956a2dbc25b8b78919f34d41154839872e341a3fdce2b1ca51fbe20691068deb177485885c11a4e3712193c51d081a0c9c629829526d517ee72c8ce0897f17544ab41158dea045425f80a30aae47342fd80a30a9617dc32883270fdd1bd625f80a3022a1bd42fdc5dd205209743228b8d12ee17ec634842f0b891bd637a84bf014619442ab87ef86d20c2c99447c59bfe15cc6d746f5897e028c08a8515119e115425f80a3022a18dc3e287ef0f8a12fc05181150c6e19543d28e330dea12fc51e47ef881a1d3432a87a70eea17543f790950caa1ec4395832124ae284a3f7c9d1186a2c1a3e2c4bf01460454206874d145618dc32a87a70eea270c61a8aca8deb3d845e08c8e8c8b09740ff45f388ce000a25fc00308ce045222ac40d019e40a43158e6285cf29cc285893883d711e419390470bd64a7a08ac55705ce04542cf89ec822b07ac22a80a30c6e3c9c3d28e33022a0ae62c28e44822b115405181eb25ce38e42f588390cd63c9c3d287130f5a1e1437a855705ce115405181eb25ce38e48e2844b108a27b44b98aa716b62b9471382290be64c8c75282b90fde0b740f281e9022a477222ac4bf08aa19ac2ab82e70c6e391429d8b5c897f07ac22a866b0c6e3c9c4c28e4488ab115467e85050a6a1f1222ac55705ce17345ae81eb1306155c17381eb1e4e27b43d687850b960b1c3428aa716b614e490f864483d7155c17384550b22167c60d800114b626f448d8a0313e216a418e84f303d6273222ac55705ce11543fd84bf12a6249c67e8b2b23ea3c9c3d88d1514b5249e2ab82e712611fee2ab8a5d0f8a249c67e47c59b622c8225fc557097e13ce3d98e70897f0b9c60d8f2316b5115648d8a03135637cc54b42e78ba611542c8859f097e13cc00087c505ce180e12e88390c0607fa279c24f0f8912fe22a84bf0002260c8e644bf800611542cf859100021ecc25f84f30ff626ca25fc4550b3e) (ReplayFast.packedGroup 6 0x1e2193c07104b614a42bd91c3018e19a429e826f049a419217ec64b060a0b5402a85e705f9096e193825b0ca214143428dcf0a9211740c487f30f4e1dd483e91c124ed0c9e91380c684b7096c1938505018e096c848807104ce02640bd83090bb64ca418a432780e2099c06385dd2591096e8e185e30d0a031c72691c280e301c42f980710b56141499992c904b6470c06385050cd2442410b92e51dda152410781291e463e64248425b88ba1d62038c0c704b61a1c19386ef259201c48e147f39e4e4b22377c25b0d0e1fcc458816b0ddd22c606388a78f66118c23585b915491fce10b8327160a2edc06382170f5e19b40bd90491ed20c7c0f18bf4864f0c9c10b8bb7018e0c9c96480af00f21ecc3f991d5142e16545dd864d042a083c7cd47f3864e1bbe03c8e81018d0c9e0c483272386085c0b587ae864f0c9c3778759842e1522377c3270b3e15ea193c001064e031a343c0c71f2e17742d5467f831247122f3c305079a229c7cc45dd864e026229ed04b018d14a62ee8ae48627077c41b425b8a0a1a0499980c71d7a16aa063c25b0a521d6408a8313018d14a629485052322179c81b452984b646448d58313018e339405143138d0e464212dd1910a0a4a24063863703123c9c3d28e330a52148433f831f0f4e1c0412d8a350bc619a4336830f049a40dc1899293143114a68d591910a0a4a2406386370a5222c48b391910a0a4a2406387f30626475c0f387588a5346ac8c88505074b178c67f86090ced096e8d591910fe6115412d8759116214ec8c885052512031c33484fc84b746ac8c885052512031c0c487f31e4e1e94719825b116214f43778bdb0a8608441d284812145096e29485450192096c6b283a5090114f68c885052512031c0c48f270f4e1e34334853d0bda426c5b7401980c6023c00c48e18a3604cc7a648cb8d22386470048c182ee238496348b384aa0a023f2c1830fc904ae09580529147060c0f3489380720c521acc7810652425c776830321e2271c1ac48918c8a40a41558d1c911f00e45754231860a192c8908230892711447f643af89260eba413cf192669200e270852a8fbb02643c0d09704c61f7459587808fbb193419483031d2d1f36194830310051ed626e838309b11e0618189548e37000c05146f7a3621bd615d92908cc71e043c2878d0f9a48ba32dc5ed0b9a2f222dfc305057515e66fb8fbe82ff192476d817e89fb00046bf423f8c9205fe34082bb0cc5051e476838304a101a62f0865b1c0211348ac8579012e1bd4034817f0c9a084c6a98147022e4c4433982d304720be20a3c6290a8a11b42f085bf028e30c20bfc0970a8a05fa034c097089a178432d85451c024564034817f86f618b2034c6f508da178432d85451c0211348ac85790c5201a410983e70d1211348ac80971aa60c440bf89e9269a1a0432740699dbe080c11f8d53222a2bac33984fd00d11bd610985e10cb61514700844d22b24d1c2bc88430306354a32fc0030615196e8ab8d5f244916fe4f4826119b515e62268e0122b213dc1884547a32e151c2a291568ac340cc58343cb8632479a17ac3cb05ea00021e5c2f508b6193417a80990266443c10787b5042a38ac1be9009097618b429b83ca89431ecc1e6445b88ba028a1e5ce430cb10bd6575825d00710b6e0c48cfc83e30b6c3268dea807300e423380d781ae222c02a80510072349c1e5809505ea07c44f443cb879600e48af846d012a3bac55243cb9a4e035c445805500a200e404a82f5835e05cc4f440d78072081404a80991c020e3c839846d08ca349c70689e91dd6035a0aec15b02ba305201cc0390131089e60d8b8280cf0f2c1ef40398072019c235851d0bc6081404a8053111639cc3e0805900aa41f480b843d036a18242df81cf0de900e601c867300ce014c4458af90d0a196a01cc067030e02647ab85611c0231fc73987c100720154663843f26e2137c9268e0100061f043a6852521e2332c7078c591c3e36f422d805d01da090420f8ddd013e2d0c0428efb0fba1aac1138e8f1b76363a033c68105ea178475e80991fde151482891e120e21d34033927e87ab12841ea83e3181d0bd617a8003010a1a0404c8ebd0bb2378217ac88b00aa3ae491b80d3204a4ca46ea82f4884b15141cc42758c62175c3ba87010ee2447421282748aab165429c85768a9b152c99485c2897b1a0493f44ab8d821a2c2598447192a1f6224bcbeb199e125c38d816117dd125e6678bff17b910b6462832111a50f065f68c3e8577000c18582f50576150c2bc42bb85a6000c18583c105ea155415d8649085a016424b821d1ef6081c25e442da61e18ac2bc43c180060c2c17a86490782197c2bc862b0a8615342aa842d00b20eb44a88faa885b000c18582f50c923fe4169800306160bd42bc862b0a86155425486750446346c2a5800303ee4dc417a830b243a31142c585fd085a2f94305814f095633a445584c517cd12ae295885b2532307c5e3442d988a239400181f726e22c542788bf7111e12ac4bb842c8af3192431684bd12d2311407385268aab135c1e0426f856a09ba25ec62d154248b2250cd8307ba30321e0c00306163e3c17a43a9877a04e217ac7b300060c2c34082f51eae135c001830b05ea4a3403383a926e2324c278800306160bd4946806707520b4c9b88c270af2))) (q (q (ReplayFast.packedGroup 6 0xee01f800b07a20fac03b8da10d421cc46f640178ce2146420e84850016005c1e883971b3e4b5c6608d2300760fdc1f58c171b52368401f8ded0e5e1ccc34584ab0d521bc46d387d71b563c246cb403b8016421472e8027a532369a00bc5190016005c2158da3004e126427d8da7077a35642728902804f1a143e94017a276305c0058d9f1faa36a46128016801703c46b38027182e03fc0058c97004e305c076805d011203c46b38025007607d472f81b903a607446d38d9d1a4601041e883eb07e236845d08d9f09660d941dc8f131e2a0a5c1448dab008f182c6cb404181e2359c082803b804e305c6d4803b07c60f746cf882d1b4100ee020818701e2359c0058c97004e305c01d80ed008e0204386841d0a3a027c35786a301a23f546cb40819b5636a43d9802701e2359c2c582e913ca309471d8d9d0cf2369c3e982c51d99011e0058c97004e305c01d80ed01e2359c30584531b2e3cdc068841d1fbd01060058c97004e305c01d80f11ace00941e883eb07e21ecc2338465008e182c0208d97184a36741448d0104ce09a406b8d94808f119c6cf8da11b520f440c3800b192e009c60b803b01da03c46b38dab05d2112437887370e7a1cfc356876f0d52027c04e80d1083e099c6cb8da31fce00e42a38d9d051e39cc2fa85a922ad009e7f980f11ace009c76b8cea804f369472b8d9f01e2359c0928157090e348c0e88e6d02023354013851d0a2e067c6ac80471b46025c22682cb06c1011e0058c97083e2cf427280458a56369a013c12501e2359c6d281571a4639b4080800b036a255484e400b81e2359c0c781a7033a06ac6758027083a02ac217843b086e368c6cf83670016305c15b808107a20fb46d281cb1b42055c22080451a461cbc0d8868b2122163c1dc400b804e10bc6d1843b083a03c46b3818f033a35640d38ceb022206ac0c381551a461eec0b0815306a20d5c6d38d9d1b2e110c272828901ea002a013c0f11ace063c0d38ceb035600940238c1702c600f46d2870d1b42009c237844d08a63f546d18dab1b52365c2b6871c804f03c46b3818f0356069c6758047182e055469187bb02a6369c0e88091004e004c1a780c71b55009e0788d67031e069c6758047182e058c6d2870d1b420fc46cf83651b520f440d581551a46054c5d0819d1ab205840e8803d011604440488d97184a03d40138d11201a0a0c78582e8808f03c46b3818f033a069c67581ab056e011c1fb8da502ae348c6b181b0831f03c46b3802503ea01fc60b805d0e8e367c0788d670372073c0ea81d303a235646d38d9d1a46022c0aa8ceb04fe0eec6cb841d085e03d41448da306ce110c35b841a82a707440a9416181e2359c0e881c71b4e054e7a0811f139a14aa082c00303ed03fe6d283ab02c6330467540f1804a03c460b80ff1a46054c7a38cea81ff03c460b80ff19d605846d283f7004a1aea07fc0f1182e00943cc40f180da078c30e80f103ba01b40f1832681e301b40f18cad0c3903ae6778d6681a31f3c3c440c78cf23672012c10b01fe04146cb8c97182e124401287cf179900960828c17004a034441680c681a30cbc60b40c79b3e01d61f18da8804b04246b3825b0d4a1b9435086ad0d3e1b4c2488105182e04246b380ff192e042c6cb80eb004a33ac0c781ed0dfa0cf46ca8d9d061a3e2c6ac4025804a124403a8dab020a305c07f8c970212359c0858d9701d6034407881bf083a031c35086ad0d46305c02e83f909d639542de8d9518961bf45d0818b09ee35620dfd0f504ce09a437c8d9481e3041408580f1184a2782078c3730d4e1c3c35086ad00ea36ac0828c170212359c07f8c970216365c2348c251012365437e80f1030e0ce467440d18d421ab40828c1701fe325c0858d971b4603446d080c707ce30946cf8fff0716099c13485570cae3652068c0251b4a1a7c34580d1182612b441b8da6818f041460b810b1b2e1f3c4f04025837e368c01280c6837f03ac07f8c970212359c03a8dab092206fc0e08ceb21de1482012c1091ace01d46d581bf01d6042c6cb80ff192e041460b8491038233ac29083eb0d4a1b9435086ad0d3e01740128289050a36746ca81ef03da062c1868d5883df042c6cb8ceb097612440828c170212359c07f8c97067e0acc158879b1ffe10842118d9f0766127c58d41c18d4a1b940c781ee837f07040df8da710223672290cda10d4a1b9424880751b56041460b805d0212359c07f8c970216365c07580d10a4211045d085291b4514f63fb8d588a5320443fb8d9d1ab20cf47f145218d3e02246418d9d1022369c2558dfd1a4512460828c170212359c06883278c3a057c193432f9b420f746d44075818e01d46cf810b1b2e041460b805d01fe325c0848d67089607046aa86a3200a36a212dc1bb037a35646568d2280eb20b46d084490216365c1458105182e017407f8c97007602240848d6701d6034412d8d550d461f3c32380750c3a0c9e6fe8cea84b704246b381c1018f0cbc6d340799d0241242c9831f0a4219fa038c0c700e2099c04c832704b60b5c0388267018e14142ee84910f5e05ac94480788923031c193928d0d21096e12d80c7064e01c413385dd0e05096e12d80c7064e01c413385dc84b73b6c51e849100f23c9c3d8872b0f4e1c0412d88a100e219a433682b51626495a248c1891db6) (ReplayFast.packedGroup 6 0x1eb43c2867b16fe000c51f854508da0e648cb8b3f21d209242eb8c9f04d6319a027c04f15620c6419c805d1702028c31e89f7056a01b42ea85d716f62cfc2a283991636168c365865480db27dc15a805d170218bc0278ab1063201c48f4405d80ba17844fb8681009e2ac419c82670c86011c2f5861100bf3bec166810b1dd21b0a02ec9f7056a013c558831900e22dec31885d523d1013e76d805d009e2dfc2ea8b7b0a8a175c59f83991702062418c80531e4e25fc3d8872b252e0d1c0f488f080bb2e040c4831900e21b52027c31900e216a42e88edb0d2a2e02023c319056a0c848c2404593ee189c3248d61008e2f3c022404787322cfc2eb89f71ac201165e280710086215457940438612002a020c8f116d62ac409e83211a5a46046d7403fa146455201dc0d901b64cb43024027983a1e8c62c4025a07a14aa00bc01f209e02c2005c00b05a900562708e548017002c012804107a201746cf8017004e061c00a841d085e325c021803f182e1d841f687991b4a368469184b10076027c35786ab1e0a12ac37f853d1b4d00ee020800b07a2009c0c38015083a005c2178c9700ba367c021803f182e0fb46d087611b4a00943cc8d23096202fc07791651ace1cec0cd8e87007500fe3ce80ed1fbd005600b802700ba367c00a800b007e359c0d480451dae3d2c6d28fd5184a3462022cfd50ec2151c612805e807f36a400b803f192e009c0c3805d1b3e01041e8800b008a36841b280471b4a1d8460b879d0f721a7c133868b213e36ac3058d9704d200e46ca404789763d2c00a8250808b078c0c383eb07da39846d28c170a2e0f846d39149036500fe013801700ba367c020804f035a4c4c0d381a119f6099c6b386771faa35640dd8da90c12365c0458dab01ee0a2c63283230089009e00b8025004e10bc0594027804a009c64b803f008e0104005805d1b3e005c00a84670a8e017e45288ac808f01041e8800b0f3a1a7c0198da90d1601b400b844d00ba367c61284670a8e182c30684151b56153437892ed1b4100fe00a9354802f005400b811726aa01746cf8025002e1e6460b803f1b4601041e8800b030e011c64b879d01da107c7ef4047802e011c6d281171e82369c6d1804107d636842208da9004a1e6460b805d1b3e002c0d681a70342359c6ac84ff01e613947fe88a905d2182c612404780ba367c01280170f32305c01f804107a2011c64b805f07ea01ec0d38d6680bf011c64b8025002e1e6460b805d1b3e368c1b3869f0d4a1cb4372805f03be07440eb8da71ace3564440841b030e1074059405f808e325c00a801700be009400b879900ba12ec02083f9089e011c64b8c171b3e061c0d38d6707c214cc6d3405f809e07f2023c025002a005c3cc805d182e367c6d1800b110e061c49a40179a46368c00b8da500aa01da00bc05d1b3e01041e8800b0ec20fac60b8da10882011c00b8c131846325c39d8c251d0e01d407e404780820fac6d084410ec2305c6d4805f011e01746cf84b31b4e1144023818701d611443d9805f0016009407981bd1e921a7c3698741050603a40ed8fb71ab1011e02083eb1b42110402e8d9f0ec2305c01f8da9011e0f44012807b0d3e1a2c97a82e91022367472f8d671906011a03bcd230082005403b84af0962369c6d0845107da020425d889504a239bc1e74081982e12ec6d1805d1b3e00540058187110e325c0d681a104a214ac93c866480ef348c6d1805d1b3e01041e8800b00ee0fb46d08c130e6e1cec3568e870dfe35640408187033606846b38c97008603bc4314081801601041e883ed1b42304c39d8e870dfe356400a8f7e80ef348c6d1805d1b3e01041e880150016305c01f807700f61a7c36086ff1efe356203dcc17001601ec3ce8c2501fa325a03bc05d1b3e00fc02083d10016061c4438c97034e06846b38d5919ea0fd202ec041002a0fc402e4075834200ea02ecda51e960942020c015097a010400a84de809307e409c40419b4a005434740279e8e305a00ac041002a420401340459b420fb460b4015802a125424e802700921e1a00ac041002a002c0128097089a11bc02e8da507d6134c2a38da91b4201d421f91570d12011402a8495004a24c469184b31b4e3e2417c864f0e1205f47d5407580ba36940058015004a11342378da909a601d4000891080eb1044013c00b0a56009a02ec015004a11342378041090a12ec8408413258a392c73080350066008c1b184a31b421c8402e84b1095a348c7a08da680bb06b464b8da109760f44226800b1b520fe402e8ed71ace11146d3840103be3564691818b19c5010600a800b004a127c3858da51b42010447d405d8b521ecc6d0802501d20b041418dab05d211248ed4041896212b40208d2280933a4441b40418626369a01dc6ff1ab1005e7b9879c802b21f43388519083a005c6b3803b1b4a005472b83970856305c0208da10a5e3e3c3a68fd51b5230941f2800113cd01061ed8681185500566d285190016367c96b8ed3210218a4315811b136605346918041002a305c02483ed104e36a43328da10b1a12c4022c8ff11fa240200ac3d11b4a1074242803f07ea1a7c35086c10e620e2400a87a1095e0112020cda5001644ec7fc8da106a64bc201dc4850ec2127c60b8d9f00ea03cc01d803f001601dc35087311bda0e246d083631f65)) (q (ReplayFast.packedGroup 6 0x4cac4728071000219448e08c4f055203f409a821309ba24ba127c0011932093c18e8fd70ba23602127cbf914e508fe99489c6833704640cd93548433134c2df4211860a409c15d420b976a16545dc41fda21e23820c8c3190baa1c040c892de82af1a140ab8098820b3b6c08241f98ba61dd44da41f5831219520efc45d0606077a0f7c7750ac5010e5ed8043047d07b60fb8ce902030f5408041e78a121b1a059d32d0165011e321804683c70dbc1d741df8f021f520eec50d0919076e28d8d9083af3dc43f741d58a0e3f920e8c54f1f4100163008004839f1b3c03841cb94161d3a0e3c21b0e8507061d58c16837f1db480041bd83123c9a0ddd333112240a421c8644837309dc7018610835b491c56741a9854e002a0d3c2af18d106762dc9028810b1d443b28084831f173c87e418b8b2a30d4849867a82571784095417d841221ac1054161858622ca0abc5d9007245dc46541539a6230b40aa8cf0825b04cc578411b8f663c82088cc27013d041634085d90bee37545eb8610820336246c383d7182903fe4a18b9881fb04b409a874281e314ec65e40eb9182364206dc39b1a25035e1cd8e00818f1e0422e40b1919a16e405140838bda19ec7ad8f6080d7049c0f4848e80a31d6c308404b80960f941ed8dfe80970f646214049865a0d7a012c0eb01ae009476085dd0a2a4424063804b00d6103420480f31c9e1a14041805108d60122041c0b101a62fda028c68100e21a14051894100d617bc233846b0c12183c04180511d62149406d8bb680a30b4c6128ab51439012e06380eb004a3b042ee851522121a14340802101e203fc2988c471a12119c30784d100aa014403880a3128217bc0258bb701b62ad42d087e112e1036e50b90df0fc22692063c0eb004a3b042ee85152212160406d802101e214c490780ff018e101427b80fc81ff007c0f340fd80461a0468484670c1247e415082a309be493490c92490a4903c601080eb004a177428a910906f6031c20684f9241d031e01180c681b7035c0128ec10bba01ac20680db004a3b0428a91090bba035c035840d01e6102401b80eb01fa244c103902525aa0c3a075c0d7004a177428a91090bc6346c07880eb23de160448e84091f9a03f468440f1804a145488484790a6203c2075cec10a2a442406b84790a621a0434280a31da600948f7821d1cfe2ef423380eb164e1492075c0a3176e2c2c05191ef1116285c8e0830f15061df418f8d1481af0094760851522121a1406b847907420e441d183970a6203cc07583cd0bde222c5fb830f01ce24b2075c5152212035c23c853101d6357c3c340eb81ae0e5c1d08ec10d02149428a910907460e4401284790a6203cc01b868501d648a4304860f1cae342412f91f90616028c2f78c2517f6288207ec25f23f103ce018850281e3228c74e40ef85d23182076ca6724a5036e27c8e9c81af035c06d80eb881a101420486fb1f120c4206dc515052a20da06bc0d70a2a0e9206bcec10d02035c5c38071004a177434280db000225045e187bd0ef22f0c5c3807106fa0164445830f063e03ac50e8a8907962c42075ccbf1779036e760837d004a1774342868100b2222c187831f170e01c406d80ef01d603b468c824f1fad03be7d786590f4e1dd453e91c1150103b6075807107961b54919863718ba44e40f040eb934226a42e885d50d362e7206dc9411786306458583cb142d035e28a91672212079a068cdd91b7235246c48dff19ae3142067c205017d031e2f1846723a6260c21e40bf84ca48d46b94025817e145488480cf018e118c05780ad01a213d401240d1a02a4c6424040bf81a2102406384f7012e02fa068c0c708121014018801f1f1229aa063c5151416031c28a84fb08fe282c06780ad22ce3cba067c515052a178c7ea88b31a11031e28a916708123cc205fc31504b23a32059c545019e084410c8fbd082200da055c0012191027e114800a813b0b3477d8ee8810b11d4417407b8c721dfc2ba4077810a1b0a03acaaf23a5010603d8ab100ea3584020807706120206613800a80eb01dc99f804080870fa43714041808629942f2807700823e3c3408ab115e623c403a87230f923d842f5861102160abc754897f1d7a17bc2c58d711f6101d63c6804314ca179403b804100ea2dec318868115e601c408e8b7f052614ec3b8831b12fe3af43688b3f16e60ff42da85af049a17ac361861080f73b6c03b404195e62ac44fb8c271ac22df40218a65042e2dec2ca804080ef27dc03a8b7b1702013c22e8ab115e60c8408a845b008629942cf8e390bd6347203ac043042e2992027c04314ca013c5bf8b81042e2dec149853b09f9013e5c0804f15e601d40218a650bbe0624428807104ba40a418f8f270daa2dbc3d885eb0e562d942e2834116f60abc2e98c69167e029c47140758086299418d897f1a3a40a402ec5eb063e2dba027c04314ca01161948e088087013c57989f700862dec0228b8108ba18dc8eb878116fd01160218b7b13ee013c579933f0612000c5be908f0b2a192c51f80451561010e0278af30d0a178402e830715624cfc6b0931b008501760278af3170201740c4806d86062e1202ec05d170218dc0278af304ce01c40018f43167e13cc2eb800118ce0c7404c897e80bb27dc5c08ab10c6e013c579826700e22df46b08599180a) (q (ReplayFast.packedGroup 6 0x3f2c6398036816706f48109022800f04a405988211016001c18d808b0112023415a81eb034e09c433481950dbe1ca477e41eb83d6001a0d3c7050e4e3bf2059c0b30116023c43481a70dba1d8c277885c834f02cc00388690a16069c419831b011602240ca81eb83d21f8a003c0070fe106de5c68c06833f18c465a40b3834e20cc0cf8007010e1154059884510e6174c3f8831b0a2218c4045808f01121ef4337874b0dc2109c0cb837d070e049468d8040833f04a443f8883000e023c04693330a0a1fc418d8d6b042e21ca094c1a710650046832821504b2120494340079106069c0cf8089011a001c3258eb9060a3a5c19a8129062a004465041298c960c1474b808b011e0c340948d5a835f0c3c0ff8b8d0511001e0cf8833000e2084414880b10ba21a42919268833f001c04c8087050a24f2094c64b010e022c0448eb902520c14643914b1c9e1f02003d28d033e0a8414b8283035e001c0db84170db231a432590b6836f3ae45c641af85060a5c0cf81b71cc20224150902905ee106420b837901aa11648af91e10552280c32488791c5207ac94c82d51f4619740d742a9811202346558ca70cf2328a0dbc08b011202345c887f704ba32120cfc28301120a8414b808f011a329463e830d04ba32ec0cf915f036e3244282808b011e0234419884510d221fc19d85cf0c25067e1418089011e31f40468ca5061a32ec0b9808726663b9c0cf8caf19220cf441942a185060a841588c7c85430a5c14182a105520bdc20c837923c22e3418882b183464cca154c4591a390a86044808d082e09741698ca0852f145c9994283850602bc34085e50dd21b4410b8845052e173c2e9904f11110a5e43980710116023c04488690082406c1c3906a850b3ae409482fc8507069499941eb993a33342b98cc2834f220c1838309267e309c43c8829013e202a015c02b0066253c18b4187830e3b6c5dd4187830e069c141831f03d50a0e0c38283034e2dbc2f580990072213a0f5c039061d069e0de818703d6069c50982b514fd069e3d8872b06b2061c39c81eb20660d1a0c3c6370312069c14b86550f4e1dd48e087a51c66085c0c38b4b050a2e7a14bc217030e2e6a0d3c217030e2e6c0de87b10e561e9471986370bd207ac0c487b3052e09742c29029223247e418f8b6f0bd6171472284070cd603a41a080a7034d0a5e10b8187173e0a560c48ddf03790a4e31b82858b0a06320a1c14303f90a0e53f812d1765061e0de8359030e0a0c03c8ba5017a01c40e24283830e06f40128283133e3f445d54283830e00940de87a51c6607ac328828320523314175828485070a0c2e689990636237434a428397623f444d14187837a1e9c0f5862f0f66083c10a81870506267c5b082930636480c5df828f84ba1f948274283831207ac0de87a70eea0a0c055828e85272eac4d381c4830f0d640c481bd042a083c13386510f6601e40c381331c56146c25288c103b613720c3c6511a0607145bb8b550c76061a147cf112382158c5b3837d070e366c5c481fd13450a0e0de87a51c6618dc0c48585031a2d6a0f5c359160d061e5dd8a8500f22eaa083c25d0bbe40a482781070b89016e08a805b08ba247a02dc1eb00b604540b5812d030e296a02dc59f00820e1c0c88071025a3ebc02d89ac83d705ac22d811508ba04b431b86550f4e07ac0fc804083d7224452d4191822a061e22d845d112104b61418191030e099c2ab81eb022a06f43d38275025a22744b9828f01be009446d881f26550a3e48b881f12c104b61338275025a119c4b9412d84ce09d432884dd12e61ecc28c802506d2098c58e812d07463d42144c2ab05c907ae0c8926d03d50a1649489f9063e15e20f5c5d503223c8c13382f5007224a4187831f239a47120c8c283030e064418c895b0506064418c923320761e9c3a8807104ce010457b8103038a2b942ee8afa8323099c0f5811508b6223c0c8428388ba099c2ab8a2e83d7062403885d50da9064622e81910c6e01c42ea85571bdd06462ea83191e462c1a0c3c187022a062418e85d504ce155c67e851103223bb418192e525d608741038d7f00e2045479181890a76246c46e8b5b03d62ee20c8c31d0baa04540c48cfd1e463c9c03885d50f4e1ec43ba872b0aba14dc141819126623744583419183223bf2141c07111b637445094275850604542e98189050a09d418e880684eb0a1414181150312248c4ad8319056a06f413a87a6850b0a0c49c81150ba6144425c82da850729f42eb841d23e20784317866f0ee21cac3d382830d2e47f4582428392ba24940a881bd129909fe0848f5d191628cc0fb42778656288a12fc7b304be00da135cfd50fd109a62e18c030b8d05765a38910816b0e040ae80b484cb14e42ca84be84bf08148798e9e82cb08f40738cd2816b30040b28d1e803f0534479801f0169077615e861f03b906be0d7909d092d096e1538c3306b5093e4f991710e6902ae05584bb0002194463c824f1a0a3e344b28217113a22ec2e88a96849f341405cc53b0b9a13f2055c25b049e096c25d865111da01c4840837d08f241a487d9085071a0e6c59080b923e21c2431a80aa84b701c425d8fb9247601c425d825b098e2e3c28488391301096e03889030a1220e4474424f8ab6130c608846711c904d6000824f0cb21e9c3ba855b2236) (ReplayFast.packedGroup 6 0x372c2d68c591b7a3d7c665401da18601647a983ad0a32007410784dd1ea100b602c813b1f8204ec011802d00b2074410e402d802604ec00e82d3041e046c06e830509ba3ed200ec059005a007410e85190bd209aa09dc21302761ecc1d3413b8f661594011858704263c74750856722fd004e009864d237a08cc3d9813b03ba069c3648565144e39ba0eec2330c9a0134011813b034e493426d859d1bf1069e1d3802a8027004c82e82f88027004c3258ed905fd004e02680230f660b5c76c818706660cd407780131e16137447692ae805f1ecc78e40239f6600cc017837500460f343ae41a1860a13720cac6831619063685f807682df08fc187416b8342417a0adc523157505068e08bb114f230d45064129920607a457d40dd842a38aa040c309267e0202068d0d30829032e0658241048e36f2065cd991bb9031e0848e76818b091469040c38c461d7a060c27b111502fe3d980fd0736085c68d852b2312084c10d801b113e19d433992e11776035c11c83eb08ca02fc1f78db68177147420180b595f204240b981fa816705ec449408f8a2e3502046c31904c9022e18e82648113165469481ef0f161dca043c6630cf5012e47c89fc801b02d40b780d111be012c1ed8f2d1b81001e00380870f4e06f404487fd0112021c3e487a70166001c06383390ca218f432a83211ec2323c2f5800d0ad615bc045884f1c52003e185800a801b021c3d380c7000e38b43918715016616a405d800f001a031406080c30bea1e5438f8f050dd61c4411682dd095e05040ad86b10689022e00380870f4e45444074089800e031c04387a7105218f432a85a30b3e38b40598c0510f2152c3e487231ec205442f5902b102e208c06b8fae810f022405980c70672021c448808a810f021c0ee408b800e022410b80c70672021c0598603022a0a12043c08701131c040638089011a208418c826d056a202a043c0b304ba2f4406e82152052021c107816b05aa022c28d8d1d118241e415580cb0ff5022e06e820f02d60b5404382151c5602cc8279029063e001c12e87a51c661d940ca8183034e18b42a588790252022c2c880070166021c10a820f1c5618b42a588790c7214dc0c68ecf1082148c41f408b842e022c0478edd09de21b2094c0b3010e0854715862d0a9621e429b8007042e1dd4046822302520df41cb81890abe2cb41bf8dc7076e21820d3c2eb025106560b582d5016609745e88215209e40a42ef80871d2a1fec0c282ab019646620b5c0b3010e04cc5568fcc8253031c19c8ad1000d037606e8129032a05ac10b885282d7001c328819501ba20f4027816a832b037409487650116023c80d819503d6069c43680b3018e001c043820f042a20142cf902904ba0c7c8278ac7006e05dc3ef87ed099a0a7a0f5c08f01161d9480d88410166021c0dbc20f042a0a3a0d3c0b3010e11520cac21702531d94045808f034e406c094808f01161d9480d8701018e0224046831904da0ad40ca41a78e02031c044808d10360c6413682b5100106563ff8025100904a640c8025103903763d28e3301ba0654380812910410656047808b0eca065480d80b3000e021c10b821525ce21b41b585eb1d2a097443d41958e02214c0948217103504a60638089011a0c649a840dd883a1e9471987490e02031c0038089011a174c0f580dd022a20947b085eb0252206c18c8272825302cc06383390bbe09748149067036d037600381890e9207ac2e987b10e5602cc063808701ba04a436a85110fd62f640bd8ef5062a098c71a41298166031c18c831b1036419c3f540dd800e06242e987a51c661ea405980c70c5e213496e83190526206a059c0dd000e031c19c80a3016621fa06ec87f000e031c19c80a301ba1e3c3d481bc81bb001c06383390146037443c864d0c5e022c047808d0252065442481bd0b9e1e9c2da87650a6e187c71e886d0afa214c7c0850d0fea1dc418c80791045065600380c70672028c3268001011e02240468543207206545018dc9199209e48124195800e031c19c80a3010e0dec9314129800e031c19c80a301ba21e4043808b011e02340ca85370c32187c0fa87a70eca069c362812900e217ac27690a30b6617441bd82171039069e045808f004a21b42778860832b037443c808f011a16dc2f588730253001c063833901462f6c4168bd281bb023c0468e0a818f001c063819501ba00040d3827118aa20aa06ec833018e001c094819501ba031c003827105060a1643c8c05101d0a0e56b84671bd506560ca883281bb031c41980070006069c68b80dd037a001c41980c71e4e301400084f310f10376003862f010e023440787ff042e071c3fc80dd04121f9a138c0c703bb06f400341a7818e20cc0038129837a1172063c833000e1e9c3ba87510f1a06540d38d1710e6408c063800708ba3bb409292e50312212c2e981dd0252425442b821d10f211e490b41eb811e02242e99060834f1a140d39097233e4b941818eed111608fc3e0827b077a31220d3c00708ba21ca0cac0070436084c10b80030ca2021c044808d0d0a178481b815708da071c8a981950342000405f8ca88343151406b83990a3d0656019818314d628cc63e832b1e0d04a60038189010e022c047808925ca0c0c776820f212a157443c85370c9a18b40948d5b196e068463d41298c9a))))) (q (q (q (ReplayFast.packedGroup 6 0x31e03180031db617ba054c17f00c502962df8666812319d4031859520ee2cb203dc0a5015240a42dc904f18da05dc2bf4069800600340514063801a2ccc38d80691666003403140699666003e10b800d00062b5c007406380b62cb2029c041099e0e4c244404b97be05546f48152808712743ed403d80e22e8c0428040805b00b431985e1007a4b84020403d80a6178419c8633008500b62f0803d005a01c497086c500a647da01ec217177a1744541402d805a085c541402d863219bc3958151142d00a601c88ca801f00b4339803b00a600342f0862f014618dc2a28e01184e0df401e804b00c63b0c3d387b10ea21cac00792570642252c1908b39154e23d4012804100524a92007c00d001e28ac1148a7e80c7086c109800d0f6612ec03180ed116e496c5f1925680c74b3c7e68f50809700f400680a31c02086c10985450bc21ecc06385eb109e17047ac8d5300964d1c03482611f9a2cdc3d581228097178400680a30a8a17042158e00807b27440068b07152600ec0068c270616351a016c0cb012217840258545269a01342f58e011cae003498d89d1001a2a4c31b8e010a8a178440a8b070b3230146a382291c0a38e43d282d300f609246dc8c2119da073419287130c4214fc2a08063088e00f407a82e3021e00b2065c0910bc2012c2a2934d009a17ac00680c70196011c1908e390b32168c52840cb801a2b2c01d8053001a30143d8872b1456252c15a8ea91189031e4f089c30642165c71c40918bc2012c2a2934d009a17ac006931b00762eec048803b001a285c01d8a830076011c56740919c020df42a285e10076014c0068963148a2b844ec8a990b3608a45e2817d0cee10cc576404b807600340518b0b0096121403886330076014c00680a312822eec0488a21139247944dc4091807602445188a8d14aa166c041409180760ad404887bd0f6e47a43c88e33245e2b4a048c03b0ba22ef2025c5e1001a028c01d8053008700349b881f70cbe057460487b305aa012c10992cf1f9900ee01d86810bc20c2469587b30c4e0b54021856880bf23347d4403b9db600ec10b805e8087084c16983950cce0fc493f403b8bc21a04308845300863e3c3308667007618a4313864b0ad2084c16982bb1de211b41ff82c109e224ea021c5e10d0219dc2f086810c223b6c36d8ff308a6010c0488c25018e0aea048c6810bc2184476d804308a60244063c3f11c020ffa048cedb00863fcc26b86f50eba000c4f0849b03d9010e0218f8e80eb08dc1404059a2ce072a02bcb410f89009e0658026809b4684308403f82f61a4c28b8402805f150c0178383001900be2a1864d0312194400682130436004c16984d904a2342c3d98c75078614ac01b8e21106a4a643cf8d4f1cd6326a004c56b064208a40d48de2800f001c004402d800e05b2011c0072299007600386be8027150c8cb8013073e19342a181d10ace008c18040138c9a31c41c780130f66498c0c4854307d239bc00e8e4e802700b401f8df12082004c7a183d10ad631c461d845317b60e6c1f88653246239bc6fa92f50e7e1aa4017809110ca216465c84c10f3900be01f8df107a215ac8208453005a3d0c5ed92311bea4bd439d8e870a8631c461d81d10c9a3bc401790a2805b00b401fc54307ce465a00ec11f1f96094c48840138026150c00e8df907e2465a017c2d7021a047c0908fcb1a7a357467c81c302aa04fa016c54303a219349968e011de2008e7e582d4803b150c9658c71046a37c40e88f4307a2193416b84bb01560fe4996838f073e00fc7788c75021a047c090843f1a7a35740a28df480270fac1f38df91c0202aa006c00d00263b6c9b888df000607dc4b584dd003a35f460a8d8f05a6058c67340139db64dc4009800d1db600760c48b328027003446f89e1000613744768c591bf20b4c06688f719ee0bb470b915f1efa032a006c00d0046004c9b883de80270684006802326e20d4c76d84dc801b0034011801d0c9a004c01682ed22dd00b62a1864d24c60b547a9849903921ecc77f4013803a193401181d100261ecc78e802b2185004e00e8023001a0bb42c592cb06e21824009401d803a015c0068edb005a149401781331f820bc45c2402f8046003476d802d022600bc1788a40805f000c0fb804d02263d4c90080251cb623b46c78c591c2a33a40399298805b045c02b8053026e0e845f2814a803b003400e82d505e2084c2b28835005d007600682d505e23d4c8e9800d1db6008c0018cad003a146c0d8401d995a1494026800309ba41a4063874711da396c67b86b28027016403a400d80260c1401182d3003a18a432682eb05de00b426e8525009a000c08d800d00061f4c08488ed03ee07ec47b8e1502ea4a6208dc0030216376a016c013060a007432682ef05d60b4c026802d00a61374305811a805b004c00e864d05de0134016411b8046000c0fb8497001a0624488402d860a008c001805309ba23b40fb88cf1222432c0c3401d803a1594316801d0aca016410980030f6631d40268013060a00b42b382d306fa414478e84db249a04842198437036a07dc11288cf1132244444d8d37112d00b62b2805904261ecc715862c803b01647a983ad085600b40098305218601647a983ad0a4a0b4c026801d1ef6222c7d581e3086e10d47e786090a323f544768ddd11ee) (ReplayFast.packedGroup 6 0x46c76d8948823724840408937193249a2040c08108ce010a07acedb010d02060348ba3010e02041848d628103021c76d81bb010102e62e98c6e8103021c76d863105e62bec4c68b5118c60ab448140438102018c0068003008626545078b030cbe244403981e926e230241d482d4814b0c8404640438086000c006806300d202e4052898f15862bf44828b7503d201cc265812702ce1b347f040a581ea01fc02188ef0172029444d8063000623442968909001a230c190808d037622e207ac0430172000c031807301ea25644738041070a132c0938129091d03d607a81e9131903d60318043017201cc052800326e207dc60a40b9800600340318069124228244e789f511d6270445581e9070a132c09391631fc10296001800d00c601a403f85a1131e2b0c57e890516ea0c840f484cb024e01cc83783428087018c03480a5008616842cd817f1755010e0218003001a01a449089af1412273c4e088ab0baa18c40f488db1f39029600185bf0a5607dc6be8dfb02523262021c06300d2010c48288ab0b4214ac94c85bf1bf5010e9b88003001a01a434085e5014a16fc05c867703ee010a066c00d057502e610c802b0299021e0408ba880d3020401d8ba8801f003c03440818c6e1ecc0408557022a06240de800d0f4a38cc04380b92052161419a83331c8a118407a40b9810202e409682e68173020408a81bd0f4e01fc8ef8a72810f2e9c0408295022902065d1808100d201fc10b8213077e02e40438a7908ce046a05cc06900fe021c34a85d10bae119c5ab408780e2204c472408181020034001800f000e2b0a040cba3027615142ed82170c5e465c06b839906fa38640f8824d010224844d7817d13d5020631780810b3229dc4c88aff16722d52040c8e50c5e01fc36a8be91a6e261c5368209168901fe0918121063a0c6c05c8a0915fa29d43e68081205209746628cdf209e0d241a58ee11e7e3c3c03f885b1209020605c8123141219ac5d6812106362bf43e68ac301022ebc00080871756000c18e8a750f6628fc1e2822108da17fc13f80b11c3902e605c808102420c6c581831d14f625e405c808102420c6c581831d14f6000c3d985e50d0a033412a822108da06e42fe827f1c7d02e6090831b0246045405c8cc5137a047c58040b9822a06f43d28e330312048418d831d0cd60c0c51d810f01722c02090c0810246263c4ca811502421f344ac4121863224dc04089950246263c08a81bd0f4a38cc490859f0cd6043c05c8992821f18dc15c4081931a043c04083091ac60482040c921024608c4040933f129208a44c8413f84520202091c145042e24dc0918993063204fc4ac4145842e048c18e831b14f228ec09fc00302771a140b54121863a0c6c51d8651267e04fc0904123842e048c09d8121027e00ec4ca413f863a0c6c53d89af14760c1c0408229145104ee09d831d063629ec99f8a3a827724dc4ca8319267e2562091c5a90f6619ac0348637042e000410983bf05aa19543d387a50ea21e34719922f024222bc4c6831d14c629b487f88b8824329dc18e8990823f06f43d387750b5200048e0811f131e0c6c3e68afc823f19ac0de87a51c661e9c3c685a9042e084c9178dad24c6061a08dc5a900021b542e78a59042e2d4a05cc5a90171043e18d8afa821b0c0c0069037045e10e419889e881eb089c02280ed844e08543d985d3049e40a4827831f16de17ac74a818301d9038647280e10c4e193407a8e47021e0434089c27512a5043e0de87a51c661e9c3c687750312061c84a922f17690436814825d1cfa0cd4019912281eb093c51c822681c30624070866b049e33140f885790c6e0c7c07685d31a7e40bc58240ed831219fc64c929913020a7c57240e18f6623940de87a70eea062472380e101da47042ae8c5d0a6e083c06e862c81db07dc2958189189e34fc6c940e1837a1e9c3ba8189198a07c42bc8187063e4254627867e80472d8c1a685d514b1001e16b80a30bb2008c003811515ce09d4814825d019342fc0c6901c8047009416b80a30ca2008a030c5530062098c59d80c921e5008e1858cc4800f0b5c0518115000e008c5d98a1115d60ad453e82570c89008e16b80230636439c39287a91c5a0b5c08a8f8c804704544cb401d8e3e1dbc00e802300c20b72003c2d7022a038408a863d0caa1ec439587a50e261eb43c283211c7217c48e2886f132e0c6c7f0834103d207940038f05142208a475282dd0c420b443ec857681c3166450840cd861e2f443d989db0005032e1c3925c818f02fc00640a983d243fc8a28fe0812317ac80040638152018c597408d8c6217541e54063801a2a7c04685ed00c6278401d80e1165902365988063011a000c00681ba811b018c01d89e101222cb4063808d1499031e0018ad881231414048907500c50246031867500764a242ec8b2d01523b6c4f080910196031c54d8b1903162c5a065c9e100c63b6c054803b165a18c400185cb0122032c56e88551545032e04889e100c63b6c01d8b2d0006032c0468a8e812327840318edb015217942ec85cb144a29445298091010d031e4f080c700c6143428880cd01da08a42df800a81972784031803b165a1764001828d01962b7a076c0a900c62c7c37b896e819b018c76d8a9d0dee2512065c9e100c63b6c054803b165a000c547818b15b9)) (q (ReplayFast.packedGroup 6 0x6f43d387750aba425429b90a3030d03b668d8022816702cc0278113007e03b44b38ae481db0454089803f0166011457240b381da02cc79387a70eea044c8e08b5c81db02cc089804f007e03b4814831f0cfe38e42f58c6b02563e4c011412b8f6647bc14740ed807e0ce444881148167062402d404f807e06440278113025606240de87a70eea04cc0598ae5031206f43d387750166044c4b981bd0f4e0c6c98281130aae03b2099c189037a1e9c3ba8041016647040898b5d007e08540208189037a1e9c3ba80b30eca044c4239067004640a4050904e809f1944027412f8a324b5c00d412d8f66118c0ce412b808a00fe0ef803e825313ec01140b59086008a01fc12d025200fc49c8511025500fe02d812d025201c433481bd0f5200fc317926d0046044c05a41298252174c096812b8226296a094c05b031200fc36a412394ae2f2c43b88b48227119c05240b5a5ba296a050c16902ee0c34534901a807f02d40de87a70ea21dd40c480a10cda19ac01f8a370dae13342ae861f0916049c091403f816a06f43d3877503120284335855702260c5c7398f230aba061c29b864d0c5a120c2ee803e82270b4c09780b50cd6155c10e82031e46246c0c340b58aae194422d8115061624f416a93291ce6015410e8207035d02863358557014a119c02d8189037a1e9c3ba8113252204cc0a4851b166a337435e928b0142087405a81788143008c0de87a70eca0624336802111163dec103926b014205a418f84ed01320fec95f85c88167174c4da4029816600a2021c5db1912213c207826100860132091c12d127104860128b69036e298208fcd170045046e2f482810d860034187829d0f662f4423040f780060b540cd813881d70a44052c00d001d027e185815d03ee35ea046c3031235020e2ef87b3205209740ce8e7508ad01ce3288545028d01a628a8022801f003c02d8008803b47b47d5400980d2000c05186510e320024003894d003a07a446340098006194457a800880d3000c3288009152a2bd4003401d800e3c9c3d8872b0c6e253454a831b138a028c8178efd25ce28b2004c0090006018c990903b0f4a38cc0518069118e23547b08007063217ac68e88bc8013000c03193210ca240ec3d8872b0f4a1c4c719830b014616a403488c703b223547628e371c0e0d04455871908960a2c34e80f7003a137c00485f480d32b24031932120761ec4395806900e60c8435a8a1080e7000c03193210ca20c2c4e9937100e6137c61b40698006001c44880a280b30c8402392bd04dd010e2a285db1b6619cc700912b00b1008e011803b00862bec011868304620c2499f825b010601a455c89ff013e2e52041c023267e22ac461813f120d01a656080230d06096c295813d00d2281c04f89288087010c5d1803b0045010e0118edb00862b0202ec25d0bbe0c3c0ff8b8d0556301a021ca07011a020c5d3805d05ae010c19c8890811b010c19c82d700ba22445d2808d174e008c02e933300463e3c324918b042212ec02080a5197e1dec3ab92a2814b010c020838725a10236046802281071654041405d80ba141401186811ad2010a046d18b1f1e0864038405d864229cc0468a068047046c02e80431752008c05180a504ce00a45d140a5814a2ea408d80230146224402140a580ba2ea408d80230146010c0148a7480bb2ea402d802380ba085c5d18023052a2ea202ec0a5004701740218099008603ac02e8ba9037a1e9c08d862f00e200a4539812d237e1dc4011810f88ce0032075c05d175203ac0968a7281d7010c3d9812b17450176021805d0a3603ac006405d80ba229c021405d842e2ea4021810f175a048402e8d1c821f2ea40de87a70312043c0f88b5703f22de2087cba90312085c08f81bd0f4a38cc3d38775021e061c5ab85bb16f1047e5d4811f0bd638e418f812120520bca090d0291759047e021811f1a3a2eb208fc0431a3a0bca08dc11b023e2ea422e856b037a1e9c3ba81890aae010c79180450282249c011411f9752046c22e80451752046c22e85570086047c326830305f5047e5d4811b025a29da08dc00300862e8c08d869102362e8c0218217265a24542a285db007209a208dcba3042e026402140f5858e350412e8c69034a0c52052c0430b520262043c30306b20ca43268e968103489c453889080ff0e14031406986ba34ea021c0690086021c040807f061234cc269901880ff021c021807f0c92409c503808101ea01a45d18ac115f601c4190811e80ff03d4040804300d201fc052811b141229d457e836d15862dd415a863323d2119c011411b814a046c0408a0702422bfc473808b1475048650380a501ea046c040812114522b144a3808a8243281c052811b010204842878933051a2dda090c321140e020408fc08d14e5029607a811b0102021c021806900fe047c31486351daa008c0908631014a273c4e088ab0b12287a052c07f00d2046c07a8087023e18d402186291daa0204011812102462b1457f8a7706aa0292091c07f00d2046c07a8087023e18d402186291daa02040118121016e16540918a9115c628ec114809b184e327a091c0690102008c07a811b024628a41e3808a824718c4040807f051a0c8445c82e71d1104865048afd120a2eac5618b53064207a411482ad0c2e169a08fc087204e010a08dc08712b2) (q (ReplayFast.packedGroup 6 0x3da401280f3042e000429d85cd016601d4036831b0b42255a048c46d0546025404880e513d1024618f825d005e03ec10b8001061a0254126808f0b7209e410681b301221d1207dc04904ba00bc1518095049a0c7c2338217000211b424984650b7217bc07d812b022a17ac1068744822b40045458113013d03ee31f8d2481d302cc18d8074811f074c78b8049800601244bc802e8093119c11080490b520b1c34285e508ca4ae470e808f1ef203ea047c677149e06ac78691108093085c000853b0442119c2f5804912ce023c0118113022a31dc05240498d0a11b411085ff21ee119407482c704fe0122000c001176d0486000812081ff000407f409f8002027a063c001018d00b6000802c817f000405f413b8002244209ac001035904ce000815c825700045dd412380022da208ec001128104560009254822700048c4410d80022e2a07ec00114c103d6000921481e7000490940eb800247da070c0011109036e0008b7081af000455f40cf80022e62059c001161502c60008b4e8157000457640a580022d7a051c001125501e6000897a80eb00044ce407380022ada036c001142d019e0008a8280cb0004522405f80022b3a02dc00112c501660008a7080a70004502404f800226e2021c00113b100fe000898a807300044fe402f80022ef2007cdd70045001e23c8022800300bc00780a5000e000401f85d9127a00e418781ff171a0aac2338c06807f001c01ec7b30072286c4ed830e805f003c003800101ea2242007c0010bb202940038001037a1e9c3b2802f007206f43d38765000202940038315061e05a40bb817b063e008c5b785eb0b8617140078606805f1ecc833825d00f6413c011911918d205a40bb8ee70bf231b474a85c5001f18ac4f883fb20360102003c007000217640078079005e044c00782170002001c0de87a70eca00fc82780e102d20192017c00f041e085400087b3051d003e0898007031200bc00782270085003e328800f000e06240528001265a15140e380d7170a0b4c41a8286805f003c00085d9000e06243288303206e144c5c2400f800217640898007014a003c972813b1ce6222c10e855304d1003e0898007000206f43d387510312029432881f7001e15148cb807301ae1ed4295837d1c42363c029929903d23262007c023037a1e9c3a88189007e010c13a80e1024625d2004c033038e39ca003c007001200042a2932d014a04ec342846d08ca4d3402f80e8800f002410b8007001e1ce400085450bb60294027862f232e119c06b807106fa29fc0178707007a175c555403d800e000402780590bae2d6a017c95f02fa2ba2007c00f055e013c00380010012309c109821b0a8a4cb40528651232e0e3c017400f8012085c027800f1192166431b80a508ce29246338aa70bae28aa007c5991add0026027803f001e166469c804f001e16640008009000e194487b803d0c9e0854107803f04ba40a418a87fb063e060c62791c4807b002400090f7036e177c81b85f30a3d003e003803f176500260528467007e001c027885f044e00fc8f88e2e800f016c0078009007a000401f84f3111e001c13a8aa88013003c01f803d08ce0022032c02300e2313c274933716d9016e08e8000808700fc0f080aa807b044c00780010c9a152c316874d07f611c40de87a70eca00fc021857d0046482c01e40438c9a152c31685d908e206f403880430e9a152c326862d09f22bac65983111de64ca2021c7a51c661e9c3b2803f0046313c27383fb2352400a01ecc4f09cd00be185803705aa309408c8f292105006e1228c36801f000457585f7040a003c0528f43005e07c42798042801f17dc5b240018002016c00d803d014a0c0c77680650705000601e8217007a016c0758067007a016c328800101e643ec8f7864f1485000600d803d00b6003c1cd80010436084c3d98e2b077e129c16a84a9097608043398277026a40947204067807a016c971800e80b700f410b80990036019c01e85e1001e016c81b851f0f6601d2033c01b00021944036401b807a1784051803d042e06f43d28e330f4e1e3400d86730a0a044c06780671c8e02640594067814606f441d8637237619f200dc0a508ce019c051803d0426086c10b80a5037a1e9471987a70f1a006c058866b01673174917802f0e7102c610b80a324be391a03ac0f3038d006e0e7801a80cf352c01e404580ce018a01ec0a5008a00f42338a5d00ea00fc00080aba3e21b5203ac045007a00fc56a4045807a00fc2f28875008a002405182c708ce0884236807508ca0a9405889ef01d1011601f89970002029423391f1049e1b5418d8045160901e687b810c807b0264000803f1e4e1e9c03c8025017a02ac01e4079800200fc79387a70eca2ed404c85e516b201e481b89670a2e01040118c4f03cd01e6000803f1e4e02cc03c8023038a2e4a059c07124da482a014c0290131016e233800e809f029401f805b13a2284440682170436084c4d88319016628542e8804f0a0a006e03880fd0736006a059c03f1422151406b839900e227b42eb804e80b71a14052803f0ca2284410b8467136227b482f85d70a0a013c18e81571245013e31b8c6723fe036c3cb403f80b6013c08a847908fa11ec01f821504bd016e059805b037a013c01f87a70eea06242e98142822b016c05985d30312) (ReplayFast.packedGroup 6 0x65c0b491d104e5007e01080748037012401080750006119c033809b0149004e56d80ec802301b400f80110d0a004c523800b04a21364586801b1709004e12880111dda049403880490082019c03680cf002611cc00092eb09161d543bc8c35011a04aa009c01100063bb407086850bc2084c0e38013022e08e409d84d9161a2e1400d81c0803f0104008813b0606017c067858f09b203fc02780f5100600e46a6802d244e007a027c011060604ec07f84d9019e163c024811f014a019c01084f1016e320403a403989822c8c25b402d824e01d2008c00f00ce01b401c804f0166016c03880110e0e18cc5c3802d021e01ca016c047005a043202dc04100e200e402780110c661edc3b1805b0e9a0fec07580f503a9016e033812b00e2004401c804f0c661dc439180b300b60004132806c80b71a44212806d00c23bf2027c021023900e602080210072004402780ab00ca016c04d805b004a047431987bf0dbe04cc0418198809f04743198067008700943b8872302663bf201cc021014600e40088043009e0c6404080528023004403d85d700cd01ee052807b00021754008806680f701ec01785d1042e019a03dc42509aa4934212800d000617bc56b812b149601ec09a8db480f7109407c80ce806307dc0998d7880230124007c095004a085c0008011248201ec0078079061e0c4412a80db00ea02cc020831b005e173401889e900fd01e610b800100f600bc2e680110c620254012831102d201e4092813300fa19bc370819300e901f604a80e880f300441878259001e0c4406582150162001c2548cd9022a1144895400f80f2043c007407980220c3c1268217000201ec017853b012a009404480a1063601f403c408980220c3c12680af02d2085c000807b005e173404480a481430094055807d831e1e4c3b58ead00f9003e04a80e9042e000431880af02d20254012807b005e1734008830f049a14ec829800f01ea0b62007c61b08ee138c007401784ba177c322902917a2034c85b82ab203a31a42e2840b002d01f657b831b007d00f674e8023188e4bda018c0f1005d00a66ba8c2f0d72057c77c8cf2804700c474f820517a24bda010c0950052001600280bf007a008c00085d50c6202cc18c870700d9003e08980d6800b025400780210256001410e4021812a223c04c400f807a02ea002c07d000a0104007803d012a1ecc04c8023000217543188021006200d459d82630b0617ec0b483fb014203443b383190eee30d4021400580fa003c07a8803000a119c4fd400588ce00f404a87b3013214940028aeb0e9a098c20589850c52149c8b640bf817e01c204bc09701e502fe04a809901f6073c05f403d812a1f7406e803d0cbd037604a80990a6a0b5499481a3062903462838e48817f032400381310a36032405f8b3b1f3e49aa011c09500cd003e06487b3017a025404c800f01ba008c079845f1a85003e04a8099017a02fc59d8403006e44ac00740bf817e03440794095812a03240574095812a029408d807b005d046e10b8001012a03ec008853b02361da43c89099031d046e1fe90ab019d02be00883108047032405e8022812b4cec0578681002202543d9831102e63422061c0c30d310456058812882273c0457b41078b2a01b205cc63116b626644b68561017104064df8595157903ee28480a480c7166c03140f9876e018a011c4ff004503ce280802281d7103401140dd881e008a06dc1810045034620880228197060c01140c982f6008a05fc47f004502f628b80228163144c011408d811a3bb2042c507010902b622680d0814f113c7f440958bca0582048c171017d023e31989aa811314246584083824e04ea040ce6702750096079802501d501ee008902880c3000c099405d9ee20b02022c10100c500ae89e80448023017410b8091009200440128467001a02f45e88315030a0c2c015401180ba018410b80010122023c18f804900221ecc0368215001a083c06e807b0dda076a03dc02f014a04cc07d812b0942193443d8a03004614ac0898094802301740308217000200bc04880490bca1ecc06481fd00220c541be8023022605a492e80a480c30244575812b0bca01843d9833500f631a41648ee721d6020c0eb82c10aa217143e1840f022636da03dc05d0122020403087b300f60f4a030c09100ba02040248b8d217e01848c79067020e104c575864f2295018602480910bca0182040c0490bca2b1c044812d020e020400b806182c207fa00bc061012e02b42188037025e046400b40898bca0b24850405d814e01c4048831f00921ecc18a821702d200040448011004603e402e802f1dde008c08980b10196036a07dc5950cb503e604887b317a20ccc4f4800c8113024410a831500da029c04780490bca0324044824b1e1e0b54779813b01f23a6426c849681f304ec80e828101f2216a044c2170002083c10a806d062a1ecc3f2812110f600bc05280411f320e1c044812a814f024402485e5004a1ecc5e88315042e03ec12581851c620b5477981150502029c08d813f0b720c2a09fcb8d001a4b541e28eae823702442f281150502029c5e88025009203ec3d982c110e2171208ac04904fa046a07dd12f114e1b0a048c09104ba271a04ac3fd1b15024604a804901220a8c0068be5066d0256024809100c60974017830d011e)))) (q (q (ReplayFast.packedGroup 6 0x1245ca85e50bb2026405980a700aa4cf4486400d8bd6012402b8061001a019c308804d0532027a006cbb3005e019c486802d000619dc051846717722e540068b5b0026464c05e402f80ce00bc33b40618bd6014202bc0490bd62b2c028c003007635c403e4049803e01242f58050809317b40248acc80a3176403386110216018a024c00300ae0b5c2f6800f00ba01e40288061009204f411485950076021e04b8d2c80f3019c16b85eb0bb2184423680638146027404f405780ae099c19082d70bda018c50a80670ad617ac03c406382a20ad439286f31c4e054439287171d4a185c114832105ba0a34007806308ce021c09e890a810f003c5ce8b49006214141e54057864217b404480b7063602fc00782d70ad617ac2ec8057117a22ac2ca82290175015e2ec80670ad617ac0018611263601340858091010e31c40528057029e0fac1e040b78bda000c16b856b00ce003c2f28467014619dc0178bb5172e010450a820b16ba243c29c80130c29022605c832105ae17b431f85eb00ce02242f28611055e461c1a087250e561c5c3c180a3142a08a416e8555096619dc001850508ce067c5a6408980ce0b5c2b585eb018226dc03cc5d926361844026810b012202246c280570aa202dc1f58078818318c416b856b0452165405d85cb0bc6176452f88bf055a02fe04c893e8177019c98d86111b5e042c04840b9801e17b42f5806701722a1c2ec8611009a042c0488299061d02e603382d70bd6179430882c900ed02de227907b07920ddc2e0400782ca001a059c4f1000d012e5ef804b02aa091c06240af80da0102055c0bd011900f6041803c801b003405c404d801a0132000c1050001029e0068560814b003470b40a3800200340dd4077801a01da04ec00d01390286006842c813f0034361409b801a07fa04bc00d1879025600687388123003485c408da6660002045c00d1d69022600682cc810f003477d4083801a42fa040c00d22bd01fe768800080fb3e3c000407b9d96000203cce79000101d6330800080e7192c000406d89a60002033c68100010196006895a80c30034587405f801a257a02ec00d15ed016e0068ae480b300345824055801a07da029c00d11a5014600688d8809f00345844049801a275a022c00d11ad010e0068a94807f0034549403d801a3fd201dc00d003e17ba005c0e501aa039c228800a807300042698002806341fc000402f8002001c10c8010805b00345834029801a2742011c0210002134c00886e7094900861698006803f3b6c000401da3be219a006c0010612001a005cf070035001e0008edb0006001c232800b0f6611b4466400b8002462c01d8681000e003485f833705aa07fc03b8055250a03040284007801a00a411e800b000e00740148a13000600047a5800d0ad608f4010801f01dd0086000856b001a00ec84784650c4e1814236805d26522f4200fc56b014d003600f832b0002000c071800d05aa420c0658055019204dc2698f4a803f000407380e301b2001c340802d003a22ac00f84c91c2d00766f3821f048636fc7bb8dcc801b00040718021001a008c00e933f1c2e007c947401d801a008400e81111c3500b60058c270053462c000400d801a0082011c0d31dc23e8c14e8c248043038c073868d000e3794010832b1c2d008600080071bca3b84005829d1ba6034c25a8c3d1f4630e441882411155007e0038c710051007607180e70d1a056c0038de50546370c0718ee100160a746e980d3029e007470b8339003e1f1c61c401f832a000200ecfa3254d001e000831f06220c3c16a80030232081400384d326aa068c00e93331d6d007600187b31de24b02006c5231401000e00085bf05aa44ec00085bf05aa000c006801d027204240f9401d803a008c010800319d10076000801d003e2234022401d800216fc16a8055000600346298681007605fc0ff801d265203040df9074804b4a340004023800200844559371001a000c61e86f70b7e03dc26b822a804300042df82d52276000400685bf000617bc612810b00ed007e066800105aa0154001800d0bde1ecc00f86490eb9007e771837f0a4e48ac072842907690076001800d031a05ba00bcfa31aad004e260804080230004008803b0ce6199c0668465002639cc73c4013800219cc33380cd18e2146c008803b01620fe41ce8023043900460008d330a3619cc330864b0c92199c0668465002e25dc1ff9000801f00ec00040079e9600060008021002202440638013061623b400f40058126025a000c0070026000400780fc8003004c007800500ce0074000863100260474021806c803b004c0594007800e03d4401802108ce004c006809e800f004c00884670a32001c03c800d0bde39cc00e91ed0c9e222c18781ff171a24b200fc01309ba00c200dc0070229004e04380490022000c048846701fa004c327801b004200943d9812b0002007c0168f1d01da03d40178763007205a499b805900a6022c01f40398022000c0488001002604ac23380fd005e38cc106903e805f1dcc0839094805b008c0038e7e803f39cc75b87090046001a00dc01100060244024831680270044009800308ce39a2009c011000602440248317004200f40018021009200442338091000200bc29d81230036007c03380250c62004418e87bd0f7e004c38286df024a) (ReplayFast.packedGroup 5 0x22c055815b1a1a05546a8400b803e000c15782470482002c092815f00963c7c6b64009801e007c0018015000e08a4004805d027a01642ca8086801308a40248f610642005c3e587d1048e1c5c39582dd02b20d12003c029000e002200ac01f184d0036486803300a5000e0018007897601f40088007001a13044558033121900360078007003e12ec03e8b9314022e540188aba800f00540294003801e004c01c800300ba007c0068059007e04f401a802d000200ec059805118022fc42ff82430136271c5f940038006001c057800f003a2e4c00f800f003a004c0068abb008e3d8401a8a6f0f922e543c68001172e17347518f81131202ac0428f82803b003c01c801308e600f400f800d0036007401b894b1e763d8429187c90ea20234081806912e500de0078039002600f401b801f001a006c02a8473063607a4035829b0ab2305200ec037003e010418d80a903d2007451540419296011c49c401b803e010400d80251835006e0208045017a006a022c4730a46023c79d9294808311cc055852318823cec3e48751010a040c553403d801e11cc00f800d1592011c0548f3b14fa265c90380aa8073009c0094035802615ac2ca822918be46b4610402780a6009c019c00f003e242c46280318b2a005a013c027121900ae00f800c804f003c485800f003e003400088c50142243c3218745049a0c3c04d82ab00a1004e0148009801e00dc00f88ab0022003450889c3140213141908f610152030c3e489230a46037c05589b0800f000c03e807b00e61ecc0198013000e009c297802b001211944bb4013800600cc03d807300fa11b401880350476004a018c003001e119c01883f8806701f4509800f00f601cc62c807d007222ac0068c5b235a30742b88c4d271600cc0a684c517f900e662c803b183a009c2b7860b18b5004e03b8026800b00140094037800a01c2018c005076100be0338e4c80470014559401b8062026200bc04904520c847b082df0f9618842d24015800a0104260805c80230014020400b80422f7a002c067000a01fc0014005800a4dc400b8005800601b4008806720fa0014036801100ce41e474e400580da0044011901109460e342528119012600dc0338075000a00543138f5725ee038c0058bd100ce004483c90248017098c7dd40058046019c0588005001602d400d80cb01b64bb4001806d07f20e741c680ad0afe4d344f4400b801644aa011c0670c5200e403a401780da004403383f3220a01d2006c00d00c2015c001802300922e542f285d90b9601140178083054e00f404c8091014e005c509404580920c8404c80450082017c04a8e66805f)) (q (ReplayFast.packedGroup 3 0x252c2e68c0a802711cc32080070c620014000807d09760c8409e80a91ec23cec4cd87c90f96323429d87510f1a189417081031d460b3c1688018801f0024002800b003e001c000807d0976004402e804f00a217fc04d824d0b621e3c3a9810321fe016c0128064801b01f425d8012800f00140038009804e22aa003c011001e01f425d8a1100b200f45c94005801e001c0048b95000a00445d9802d003e002c565801b01522662005c00f005500264868007800e00344554007801e007c00480070016165408080430046130401e400b80120054059800b00420afa005c003000e002c00f8055014a0204677802102a6) (q (ReplayFast.packedGroup 1 0xc55d8b971ec2011c2e687c914de1e347c085e51d4626240178f830155000e007800300120014006806f0016007c003800100fa12ec00d8013159a) (ReplayFast.packedGroup 0 0x18e2004400780050016003400f80070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31864 : (runProg 6 (evenMask 217) (s31864,get4 s31864 0) p31864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h48 h63 h64 h76 h82 h84 h90 h93 h94 h104 h107 h112 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31864 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4151 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z823 1),(R (R (R (R Z5158 u48 48) u84 84) u107 107) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,(R Z6762 u116 116),Z1894,Z1894⟩,⟨Z2863,Z7791,Z2863,Z2863⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4666 u48 48) u112 112),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1126 u94 94),(R (R Z5294 u48 48) u112 112),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2128 121),Z6913,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u71 Z365 71),(R (R Z4874 u76 76) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1393 u89 89),Z5628,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R Z2346 u125 125),Z7154,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3528⟩,⟨⟨(R u93 Z641 93),Z5015,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1723,(R (R Z5772 u48 48) u112 112),Z1723,Z1723⟩,⟨Z2657,Z7457,Z2657,Z2657⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4227 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z918,(R Z5188 u84 84),Z918,Z918⟩,⟨Z1933,(R Z6816 u116 116),Z1933,Z1933⟩,⟨(R u57 Z2946 57),(R Z7849 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z270,(R Z4749 u76 76),Z270,Z270⟩,⟨(R u71 Z1167 71),Z5448,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2180,(R Z6972 u28 28),Z2180,Z2180⟩,Z3352⟩,⟨⟨(R u65 Z431 65),(R Z4913 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1560 63),Z5668,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2401,Z7216,Z2401,Z2401⟩,Z3614⟩,⟨⟨Z683,Z5043,Z683,Z683⟩,⟨Z1755,(R Z5809 u107 107),Z1755,Z1755⟩,⟨Z2682,(R Z7590 u28 28),Z2682,Z2682⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4523,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z976,Z5242,Z976,Z976⟩,⟨(R u7 Z1990 7),Z6853,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z308 7),(R Z4801 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1207 u56 56),(R (R Z5481 u48 48) u112 112),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2246,Z7016,Z2246,Z2246⟩,Z3422⟩,⟨⟨Z515,Z4935,Z515,Z515⟩,⟨(R (R Z1628 u28 28) u64 64),Z5711,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u57 Z2522 57),(R Z7263 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3661⟩,⟨⟨(R u7 Z714 7),(R Z5094 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1791,Z5855,Z1791,Z1791⟩,⟨(R Z2766 u125 125),Z7631,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4599 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1064 93),Z5266,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u104 Z2057 104),Z6884,(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨(R u71 Z329 71),(R Z4845 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),Z5596,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,(R Z7072 u28 28),Z2295,Z2295⟩,Z3458⟩,⟨⟨Z559,Z4987,Z559,Z559⟩,⟨(R Z1658 u94 94),Z5738,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2585 u18 18),Z7373,(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3725⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5131 u48 48) u84 84) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1833,Z6737,Z1833,Z1833⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7730 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R (R (R Z4022 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4162 u48 48) u84 84) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z5166 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,(R Z6783 u28 28),Z1902,Z1902⟩,⟨(R u120 (R u104 Z2912 104) 120),(R Z7801 u116 116),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4679,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),Z5301,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2157,Z6925,Z2157,Z2157⟩,Z3319⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4879 u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u90 Z1433 90),(R (R Z5634 u48 48) u112 112),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2356 62),Z7167,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3545⟩,⟨⟨Z653,(R (R (R Z5022 u48 48) u107 107) u112 112),Z653,Z653⟩,⟨Z1734,Z5779,Z1734,Z1734⟩,⟨(R Z2661 u116 116),(R Z7472 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4343 u48 48) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z5214,Z926,Z926⟩,⟨(R Z1950 u40 40),Z6835,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u121 Z2956 121)⟩,⟨⟨Z290,(R (R Z4760 u76 76) u84 84),Z290,Z290⟩,⟨(R u71 Z1174 71),Z5458,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2187 u122 122),(R Z6980 u116 116),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3359⟩,⟨⟨(R u90 Z472 90),(R Z4917 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u93 Z1580 93),(R Z5676 u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u63 Z2420 63),Z7223,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3618⟩,⟨⟨Z691,(R Z5061 u84 84),Z691,Z691⟩,⟨Z1759,(R (R Z5821 u48 48) u112 112),Z1759,Z1759⟩,⟨Z2719,(R (R Z7595 u28 28) u116 116),Z2719,Z2719⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4531,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z992 u18 18) u28 28),(R Z5249 u107 107),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨(R u7 Z1996 7),(R Z6861 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z316 7),(R Z4809 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1224 120),(R (R Z5488 u48 48) u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2256,(R Z7025 u116 116),Z2256,Z2256⟩,Z3428⟩,⟨⟨(R Z540 u76 76),Z4958,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1637,(R Z5719 u107 107),Z1637,Z1637⟩,⟨(R u121 Z2542 121),(R Z7276 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3672⟩,⟨⟨(R u7 Z722 7),(R Z5100 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1814,Z6713,Z1814,Z1814⟩,⟨(R Z2771 u125 125),(R Z7676 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4623 u48 48) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z5272,Z1079,Z1079⟩,⟨(R u104 Z2069 104),Z6889,(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4852 u48 48) u76 76) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1373,Z5603,Z1373,Z1373⟩,⟨(R Z2318 u61 61),Z7096,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3500⟩,⟨⟨Z599,Z4994,Z599,Z599⟩,⟨(R u1 Z1672 1),Z5748,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7416,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3738⟩,⟨⟨Z770,(R Z5138 u84 84),Z770,Z770⟩,⟨Z1846,Z6742,Z1846,Z1846⟩,⟨(R u126 Z2818 126),(R Z7741 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4170 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u82 Z897 82),(R (R (R Z5172 u48 48) u84 84) u112 112),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1914,Z6789,Z1914,Z1914⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z7815 u116 116),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4738 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),Z5435,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2163,Z6940,Z2163,Z2163⟩,Z3324⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4887 u48 48) u76 76) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5641,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R u62 Z2368 62),Z7189,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3551⟩,⟨⟨Z667,Z5031,Z667,Z667⟩,⟨Z1743,(R Z5791 u107 107),Z1743,Z1743⟩,⟨Z2668,Z7485,Z2668,Z2668⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4442 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,Z5220,Z943,Z943⟩,⟨Z1957,(R Z6840 u28 28),Z1957,Z1957⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z294,(R Z4771 u76 76),Z294,Z294⟩,⟨Z1184,(R (R Z5466 u48 48) u112 112),Z1184,Z1184⟩,⟨Z2198,Z6988,Z2198,Z2198⟩,Z3376⟩,⟨⟨Z484,Z4926,Z484,Z484⟩,⟨Z1585,(R (R Z5689 u48 48) u112 112),Z1585,Z1585⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7246 u116 116),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3633⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5066 u48 48) u84 84) u112 112),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1763,Z5828,Z1763,Z1763⟩,⟨(R Z2741 u61 61),Z7605,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3864⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4564 u48 48) u112 112),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1046,Z5253,Z1046,Z1046⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6867 u116 116),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3071⟩,⟨⟨(R u71 Z320 71),(R Z4830 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1251 57),Z5495,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2264 u48 48),Z7040,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3439⟩,⟨⟨(R Z545 u107 107),Z4979,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1642,(R (R Z5725 u48 48) u112 112),Z1642,Z1642⟩,⟨(R u121 Z2550 121),(R Z7290 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3708⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5120 u48 48) u84 84) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1818,Z6720,Z1818,Z1818⟩,⟨(R u62 Z2781 62),(R Z7693 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3886⟩⟩,⟨⟨⟨Z160,(R (R Z4650 u48 48) u112 112),Z160,Z160⟩,⟨Z1100,(R Z5283 u107 107),Z1100,Z1100⟩,⟨Z2083,Z6893,Z2083,Z2083⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4861 u48 48) u76 76) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1377,Z5609,Z1377,Z1377⟩,⟨Z2328,(R Z7126 u116 116),Z2328,Z2328⟩,Z3506⟩,⟨⟨Z626,Z5000,Z626,Z626⟩,⟨(R u65 Z1695 65),(R Z5759 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2623,Z7437,Z2623,Z2623⟩,Z3763⟩,⟨⟨Z787,(R Z5143 u84 84),Z787,Z787⟩,⟨(R u104 Z1855 104),Z6751,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u63 Z2842 63),(R (R Z7752 u28 28) u116 116),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R Z4095 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4211,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z909 82),(R Z5178 u84 84),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1922,Z6810,Z1922,Z1922⟩,⟨(R u57 Z2939 57),(R Z7830 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z247,(R (R Z4742 u76 76) u107 107),Z247,Z247⟩,⟨(R u71 Z1158 71),Z5441,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2171,Z6964,Z2171,Z2171⟩,Z3333⟩,⟨⟨(R u65 Z418 65),(R Z4909 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1515 62),Z5659,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2391 126),Z7194,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3609⟩,⟨⟨Z678,(R (R Z5037 u48 48) u112 112),Z678,Z678⟩,⟨Z1750,(R (R (R Z5800 u48 48) u107 107) u112 112),Z1750,Z1750⟩,⟨Z2675,Z7584,Z2675,Z2675⟩,Z3824⟩⟩,⟨⟨⟨Z35,(R (R Z4486 u48 48) u112 112),Z35,Z35⟩,⟨(R Z966 u84 84),(R Z5238 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1965 104),(R Z6845 u28 28),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u57 Z3020 57)⟩,⟨⟨Z298,(R Z4776 u76 76),Z298,Z298⟩,⟨Z1199,(R Z5473 u107 107),Z1199,Z1199⟩,⟨Z2213,(R (R Z6999 u28 28) u116 116),Z2213,Z2213⟩,Z3385⟩,⟨⟨Z493,(R (R Z4930 u48 48) u112 112),Z493,Z493⟩,⟨Z1606,Z5696,Z1606,Z1606⟩,⟨(R u57 Z2509 57),(R Z7253 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3645⟩,⟨⟨Z705,(R Z5071 u84 84),Z705,Z705⟩,⟨Z1787,(R (R Z5843 u48 48) u112 112),Z1787,Z1787⟩,⟨Z2757,(R Z7616 u116 116),Z2757,Z2757⟩,Z3874⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4584,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u93 Z1054 93),Z5260,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2019 71),(R Z6879 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u71 Z325 71),(R Z4834 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1353,(R (R Z5591 u48 48) u112 112),Z1353,Z1353⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z7049,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3446⟩,⟨⟨Z551,Z4983,Z551,Z551⟩,⟨(R Z1653 u94 94),(R (R Z5732 u48 48) u112 112),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2572,(R Z7322 u28 28),Z2572,Z2572⟩,Z3715⟩,⟨⟨(R u71 Z745 71),(R Z5125 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1826,Z6731,Z1826,Z1826⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7716 u116 116),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨Z164,(R (R Z4655 u48 48) u112 112),Z164,Z164⟩,⟨(R u82 Z1108 82),Z5288,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u121 Z2115 121),Z6898,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z361 71),(R Z4866 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1388 u89 89),(R Z5619 u107 107),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2339,(R (R Z7135 u28 28) u116 116),Z2339,Z2339⟩,Z3519⟩,⟨⟨Z632,Z5008,Z632,Z632⟩,⟨(R u65 Z1703 65),Z5764,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,(R Z7449 u28 28),Z2651,Z2651⟩,Z3780⟩,⟨⟨(R Z808 u112 112),(R Z5151 u84 84),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R Z1868 u116 116),Z6756,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u120 Z2854 120),(R (R Z7764 u28 28) u116 116),(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R Z4123 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4154 u84 84) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 (R u65 Z840 65) 82),(R (R Z5161 u84 84) u107 107),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1897,(R Z6769 u28 28),Z1897,Z1897⟩,⟨Z2864,(R Z7792 u116 116),Z2864,Z2864⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4667 u48 48) u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1129,(R (R Z5296 u48 48) u112 112),Z1129,Z1129⟩,⟨(R Z2131 u107 107),(R Z6915 u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4876 u48 48) u76 76) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1421 90),Z5630,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2347 u125 125),Z7155,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3530⟩,⟨⟨(R u93 Z644 93),Z5016,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1724,Z5774,Z1724,Z1724⟩,⟨Z2658,Z7461,Z2658,Z2658⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4231,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z919,Z5209,Z919,Z919⟩,⟨Z1934,(R Z6819 u28 28),Z1934,Z1934⟩,⟨(R u57 Z2947 57),(R Z7851 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z271,(R (R Z4756 u76 76) u84 84),Z271,Z271⟩,⟨(R u71 Z1169 71),Z5449,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2183 u122 122),Z6973,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3353⟩,⟨⟨(R Z436 u89 89),(R (R (R Z4914 u48 48) u84 84) u112 112),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u63 Z1563 63),Z5670,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u63 Z2413 63),(R Z7217 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3615⟩,⟨⟨Z685,Z5047,Z685,Z685⟩,⟨Z1756,(R (R Z5817 u48 48) u112 112),Z1756,Z1756⟩,⟨Z2686,(R Z7591 u28 28),Z2686,Z2686⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4526 u48 48) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z977,Z5243,Z977,Z977⟩,⟨(R u7 Z1992 7),(R Z6854 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u7 Z309 7),(R Z4805 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1212 120),Z5482,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2250,Z7019,Z2250,Z2250⟩,Z3424⟩,⟨⟨Z518,Z4953,Z518,Z518⟩,⟨(R (R Z1629 u28 28) u64 64),Z5712,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u121 Z2535 121),Z7265,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3663⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5095 u48 48) u84 84) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1794,Z5858,Z1794,Z1794⟩,⟨(R Z2767 u125 125),(R Z7649 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4602 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1067 93),Z5269,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6885,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u71 Z330 71),(R Z4847 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1365 u28 28),Z5600,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2306,Z7075,Z2306,Z2306⟩,Z3471⟩,⟨⟨Z561,Z4989,Z561,Z561⟩,⟨Z1659,Z5739,Z1659,Z1659⟩,⟨(R Z2586 u18 18),Z7392,(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3733⟩,⟨⟨Z758,(R Z5132 u84 84),Z758,Z758⟩,⟨Z1834,(R Z6738 u28 28),Z1834,Z1834⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7737 u28 28),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R (R (R Z4023 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4163 u48 48) u84 84) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z853 65),(R Z5167 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,Z6784,Z1903,Z1903⟩,⟨(R u120 (R u104 Z2914 104) 120),Z7802,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4702,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),Z5303,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2159,Z6926,Z2159,Z2159⟩,Z3320⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z4883 u48 48) u76 76) u112 112),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5636 u48 48) u112 112),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2358 62),(R Z7168 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3546⟩,⟨⟨Z654,(R Z5027 u107 107),Z654,Z654⟩,⟨Z1735,Z5781,Z1735,Z1735⟩,⟨(R Z2662 u116 116),Z7476,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4347,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z938,(R (R Z5215 u48 48) u112 112),Z938,Z938⟩,⟨(R u104 Z1951 104),Z6836,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u121 Z2961 121)⟩,⟨⟨Z291,(R (R (R (R Z4761 u48 48) u76 76) u84 84) u112 112),Z291,Z291⟩,⟨(R u71 Z1175 71),Z5459,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2188 u122 122),Z6981,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3372⟩,⟨⟨Z473,(R Z4919 u84 84),Z473,Z473⟩,⟨(R u93 Z1581 93),(R (R Z5680 u48 48) u112 112),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z7224,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3619⟩,⟨⟨Z693,(R Z5062 u84 84),Z693,Z693⟩,⟨Z1760,Z5823,Z1760,Z1760⟩,⟨Z2731,(R Z7596 u28 28),Z2731,Z2731⟩,Z3861⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4539,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z994 u18 18) u28 28),Z5250,(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨(R u7 Z1997 7),Z6862,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z317 7),(R Z4826 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1228 120),(R (R Z5489 u48 48) u112 112),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2257,(R Z7032 u116 116),Z2257,Z2257⟩,Z3430⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4959 u48 48) u112 112),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1638,(R Z5720 u107 107),Z1638,Z1638⟩,⟨(R u121 Z2544 121),Z7280,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3675⟩,⟨⟨(R u7 Z723 7),(R Z5115 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1815 u107 107),Z6714,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2772,(R Z7683 u116 116),Z2772,Z2772⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4624 u48 48) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1090,Z5273,Z1090,Z1090⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6890,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,(R u62 Z3192 62)⟩,⟨⟨Z334,(R Z4853 u76 76),Z334,Z334⟩,⟨Z1374,Z5604,Z1374,Z1374⟩,⟨(R Z2319 u61 61),(R Z7097 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3501⟩,⟨⟨(R Z620 u29 29),(R (R Z4995 u48 48) u112 112),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1689 65),(R (R (R Z5754 u48 48) u107 107) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z7420,Z2613,Z2613⟩,Z3739⟩,⟨⟨Z772,(R Z5140 u84 84),Z772,Z772⟩,⟨(R u104 Z1849 104),Z6744,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2825,(R Z7744 u28 28),Z2825,Z2825⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4182 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 (R u82 Z899 82) 90),(R (R (R Z5173 u48 48) u84 84) u112 112),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1919,Z6790,Z1919,Z1919⟩,⟨(R u57 Z2935 57),(R Z7821 u116 116),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4739 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5436 u48 48) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2164,Z6942,Z2164,Z2164⟩,Z3326⟩,⟨⟨(R u1 Z398 1),(R Z4890 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5656 u48 48) u112 112),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u126 Z2380 126),Z7191,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3572⟩,⟨⟨Z675,Z5032,Z675,Z675⟩,⟨Z1744,(R (R (R Z5796 u48 48) u107 107) u112 112),Z1744,Z1744⟩,⟨Z2669,(R Z7486 u116 116),Z2669,Z2669⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4443 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,Z5235,Z958,Z958⟩,⟨(R u104 Z1961 104),(R Z6841 u28 28),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z295,(R Z4772 u76 76),Z295,Z295⟩,⟨Z1187,Z5467,Z1187,Z1187⟩,⟨Z2207,(R Z6990 u116 116),Z2207,Z2207⟩,Z3378⟩,⟨⟨(R u90 Z485 90),Z4927,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u93 Z1590 93),(R (R Z5691 u48 48) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z7248 u28 28),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3641⟩,⟨⟨(R Z702 u94 94),(R Z5067 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1764,(R (R Z5838 u48 48) u112 112),Z1764,Z1764⟩,⟨(R Z2743 u61 61),Z7608,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4567,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1049 u29 29),Z5254,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6868,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4831 u48 48) u76 76) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5504,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2282,Z7042,Z2282,Z2282⟩,Z3441⟩,⟨⟨Z547,Z4980,Z547,Z547⟩,⟨Z1649,Z5726,Z1649,Z1649⟩,⟨(R u121 Z2551 121),(R Z7292 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3710⟩,⟨⟨(R u71 Z739 71),(R Z5121 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1820,(R Z6721 u28 28),Z1820,Z1820⟩,⟨(R u62 Z2789 62),(R Z7694 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3899⟩⟩,⟨⟨⟨Z161,(R (R Z4651 u48 48) u112 112),Z161,Z161⟩,⟨(R Z1101 u18 18),(R (R Z5285 u48 48) u112 112),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u57 Z2086 57),Z6894,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z339 7),(R Z4862 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1384,(R (R Z5610 u48 48) u112 112),Z1384,Z1384⟩,⟨Z2330,(R Z7128 u28 28),Z2330,Z2330⟩,Z3510⟩,⟨⟨(R u93 Z628 93),(R (R Z5005 u48 48) u112 112),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1698 65),(R (R Z5761 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,(R Z7442 u116 116),Z2632,Z2632⟩,Z3775⟩,⟨⟨(R Z805 u76 76),(R Z5144 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u104 Z1857 104),Z6753,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2843 63),(R Z7753 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R (R Z4096 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4215,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z5179 u84 84),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1923,Z6811,Z1923,Z1923⟩,⟨(R u57 Z2940 57),Z7831,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z267,(R Z4743 u76 76),Z267,Z267⟩,⟨(R u71 Z1161 71),Z5443,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2173,Z6967,Z2173,Z2173⟩,Z3337⟩,⟨⟨(R u65 Z422 65),(R Z4910 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1516 62),(R (R Z5665 u48 48) u112 112),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2393 126),Z7195,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3610⟩,⟨⟨Z679,(R (R Z5038 u48 48) u112 112),Z679,Z679⟩,⟨Z1752,(R Z5802 u107 107),Z1752,Z1752⟩,⟨Z2676,Z7585,Z2676,Z2676⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4506,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z967 u84 84),Z5239,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1966 104),(R (R Z6846 u28 28) u116 116),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4777 u48 48) u76 76) u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1203,(R (R (R Z5474 u48 48) u107 107) u112 112),Z1203,Z1203⟩,⟨Z2242,Z7003,Z2242,Z2242⟩,Z3386⟩,⟨⟨Z499,Z4931,Z499,Z499⟩,⟨Z1609,Z5700,Z1609,Z1609⟩,⟨(R u57 Z2512 57),(R Z7254 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3647⟩,⟨⟨(R u7 Z707 7),(R Z5090 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1788,(R (R Z5845 u48 48) u112 112),Z1788,Z1788⟩,⟨Z2758,Z7627,Z2758,Z2758⟩,Z3875⟩⟩,⟨⟨⟨Z88,(R (R (R Z4594 u48 48) u107 107) u112 112),Z88,Z88⟩,⟨Z1056,(R (R Z5261 u48 48) u112 112),Z1056,Z1056⟩,⟨(R u71 Z2021 71),Z6880,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3104⟩,⟨⟨(R u71 Z326 71),(R Z4838 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1358,Z5592,Z1358,Z1358⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7051 u116 116),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3447⟩,⟨⟨Z553,(R (R Z4984 u48 48) u112 112),Z553,Z553⟩,⟨(R Z1654 u94 94),(R (R Z5733 u48 48) u112 112),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2581,(R Z7356 u28 28),Z2581,Z2581⟩,Z3716⟩,⟨⟨(R u71 Z746 71),(R Z5127 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1827,Z6732,Z1827,Z1827⟩,⟨(R u126 Z2803 126),Z7727,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨Z165,(R (R Z4657 u48 48) u112 112),Z165,Z165⟩,⟨(R u82 Z1109 82),Z5290,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u121 Z2117 121),(R Z6899 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z4869 u48 48) u76 76) u107 107) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1389 u89 89),(R (R Z5625 u48 48) u112 112),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R Z2342 u125 125),Z7145,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3521⟩,⟨⟨(R u93 Z635 93),Z5010,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1704 65),(R (R Z5768 u48 48) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,(R Z7450 u28 28),Z2652,Z2652⟩,Z3782⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z5152 u84 84),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1871,Z6757,Z1871,Z1871⟩,⟨(R u120 Z2855 120),(R (R Z7766 u28 28) u116 116),(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R Z4130 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4159 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 (R u65 Z843 65) 82),(R (R Z5163 u84 84) u107 107),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1899,Z6780,Z1899,Z1899⟩,⟨(R Z2877 u127 127),Z7797,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4668 u48 48) u112 112),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),Z5298,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,Z6920,Z2136,Z2136⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4877 u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u90 Z1424 90),(R (R Z5632 u48 48) u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2348,(R Z7156 u116 116),Z2348,Z2348⟩,Z3531⟩,⟨⟨Z647,Z5017,Z647,Z647⟩,⟨Z1726,Z5775,Z1726,Z1726⟩,⟨Z2659,Z7464,Z2659,Z2659⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4331,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,Z5210,Z922,Z922⟩,⟨Z1942,(R Z6829 u28 28),Z1942,Z1942⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7852 u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z287,(R (R Z4757 u76 76) u84 84),Z287,Z287⟩,⟨(R u71 Z1171 71),Z5456,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2185 u122 122),Z6976,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3355⟩,⟨⟨Z440,(R Z4915 u84 84),Z440,Z440⟩,⟨(R u63 Z1571 63),(R (R (R Z5673 u48 48) u107 107) u112 112),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u63 Z2415 63),Z7218,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3616⟩,⟨⟨Z687,Z5052,Z687,Z687⟩,⟨Z1757,(R (R Z5818 u48 48) u112 112),Z1757,Z1757⟩,⟨(R Z2689 u56 56),(R Z7593 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4527 u48 48) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z980,Z5245,Z980,Z980⟩,⟨(R u7 Z1993 7),Z6856,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4806 u48 48) u76 76) u112 112),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u120 Z1217 120),Z5483,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2251,(R Z7020 u116 116),Z2251,Z2251⟩,Z3425⟩,⟨⟨Z519,Z4954,Z519,Z519⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5717 u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2538 121),Z7268,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3666⟩,⟨⟨(R u7 Z719 7),(R Z5096 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1797,(R Z6441 u116 116),Z1797,Z1797⟩,⟨(R Z2769 u125 125),(R (R Z7650 u28 28) u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4616 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1072,(R (R Z5270 u48 48) u112 112),Z1072,Z1072⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6886,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u71 Z331 71),(R (R Z4850 u76 76) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1366 u28 28),(R (R Z5601 u48 48) u112 112),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2310,Z7078,Z2310,Z2310⟩,Z3472⟩,⟨⟨Z564,Z4992,Z564,Z564⟩,⟨(R u1 Z1663 1),Z5741,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u82 Z2596 82),Z7412,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3735⟩,⟨⟨Z761,(R Z5133 u84 84),Z761,Z761⟩,⟨Z1838,Z6740,Z1838,Z1838⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7738 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4036 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4164 u48 48) u84 84) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z5168 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1905,Z6785,Z1905,Z1905⟩,⟨(R u120 (R u104 Z2920 104) 120),Z7812,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4734 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),Z5308,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2161,Z6928,Z2161,Z2161⟩,Z3321⟩,⟨⟨Z387,(R (R (R Z4884 u48 48) u76 76) u112 112),Z387,Z387⟩,⟨(R u93 Z1487 93),Z5638,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 Z2365 62),(R Z7170 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3547⟩,⟨⟨Z657,(R (R Z5029 u48 48) u112 112),Z657,Z657⟩,⟨Z1740,Z5784,Z1740,Z1740⟩,⟨(R Z2663 u116 116),Z7483,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4350,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,Z5216,Z940,Z940⟩,⟨(R u104 Z1952 104),(R Z6837 u116 116),(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨Z292,(R (R Z4762 u76 76) u84 84),Z292,Z292⟩,⟨Z1177,Z5460,Z1177,Z1177⟩,⟨Z2194,Z6985,Z2194,Z2194⟩,Z3373⟩,⟨⟨(R u90 Z476 90),Z4922,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u93 Z1582 93),(R (R Z5687 u48 48) u112 112),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7225 u116 116),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3620⟩,⟨⟨Z696,(R (R Z5064 u84 84) u107 107),Z696,Z696⟩,⟨Z1761,Z5824,Z1761,Z1761⟩,⟨Z2735,Z7598,Z2735,Z2735⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4559,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R (R Z5251 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6865,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z318 71),(R Z4828 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),(R (R Z5490 u48 48) u112 112),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2258,Z7035,Z2258,Z2258⟩,Z3434⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4960,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1639,(R Z5721 u107 107),Z1639,Z1639⟩,⟨(R u121 Z2547 121),Z7287,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3677⟩,⟨⟨(R u7 Z725 7),(R Z5116 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1816 u107 107),Z6716,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2777 62),(R Z7688 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3884⟩⟩,⟨⟨⟨Z141,Z4627,Z141,Z141⟩,⟨(R Z1097 u18 18),(R Z5277 u107 107),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z6891 u28 28),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u7 Z335 7),(R Z4855 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1375,Z5606,Z1375,Z1375⟩,⟨(R Z2320 u61 61),(R Z7105 u116 116),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3503⟩,⟨⟨Z621,Z4996,Z621,Z621⟩,⟨(R u65 Z1692 65),(R Z5755 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2619,(R Z7421 u116 116),Z2619,Z2619⟩,Z3741⟩,⟨⟨Z779,(R (R (R Z5141 u48 48) u84 84) u112 112),Z779,Z779⟩,⟨(R u104 Z1851 104),(R Z6746 u116 116),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 Z2836 63),(R (R Z7746 u28 28) u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4196,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 (R u82 Z907 82) 90),(R (R (R Z5174 u48 48) u84 84) u112 112),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1920,(R Z6791 u116 116),Z1920,Z1920⟩,⟨(R u57 Z2936 57),Z7827,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4740 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),Z5437,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2166,Z6960,Z2166,Z2166⟩,Z3327⟩,⟨⟨(R u1 Z401 1),(R Z4904 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5657,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u126 Z2382 126),(R Z7192 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3574⟩,⟨⟨Z676,Z5034,Z676,Z676⟩,⟨Z1746,(R (R (R Z5797 u48 48) u107 107) u112 112),Z1746,Z1746⟩,⟨Z2670,(R Z7568 u28 28),Z2670,Z2670⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4474,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z961,Z5236,Z961,Z961⟩,⟨(R u104 Z1962 104),(R Z6842 u28 28),(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3018⟩,⟨⟨Z296,(R Z4773 u76 76),Z296,Z296⟩,⟨Z1193,Z5469,Z1193,Z1193⟩,⟨Z2210,(R Z6992 u28 28),Z2210,Z2210⟩,Z3382⟩,⟨⟨(R u90 Z486 90),(R Z4928 u107 107),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u93 Z1591 93),Z5693,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7249 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3642⟩,⟨⟨(R Z703 u94 94),(R Z5068 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1765,(R (R Z5839 u48 48) u112 112),Z1765,Z1765⟩,⟨(R Z2744 u61 61),Z7614,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3868⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4570,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u93 Z1051 93),Z5256,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2016 71),Z6870,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u71 Z322 71),(R Z4832 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5588,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z7043 u28 28),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3443⟩,⟨⟨Z548,Z4981,Z548,Z548⟩,⟨Z1651,Z5727,Z1651,Z1651⟩,⟨Z2556,Z7300,Z2556,Z2556⟩,Z3712⟩,⟨⟨(R u71 Z740 71),(R Z5122 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1821,Z6727,Z1821,Z1821⟩,⟨(R u62 Z2790 62),(R (R Z7695 u28 28) u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z3947 u48 48) u112 112)⟩⟩,⟨⟨⟨Z162,(R (R Z4652 u48 48) u112 112),Z162,Z162⟩,⟨(R Z1102 u18 18),Z5286,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u57 Z2089 57),Z6895,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z340 7),(R Z4863 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1386,(R Z5617 u107 107),Z1386,Z1386⟩,⟨Z2334,(R Z7130 u28 28),Z2334,Z2334⟩,Z3512⟩,⟨⟨Z629,Z5006,Z629,Z629⟩,⟨(R u65 Z1700 65),Z5762,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,(R Z7444 u28 28),Z2635,Z2635⟩,Z3776⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5149 u84 84),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1859,(R Z6754 u28 28),Z1859,Z1859⟩,⟨(R Z2848 u56 56),(R (R Z7757 u28 28) u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4223,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u82 Z913 82) u84 84),(R Z5181 u84 84),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1924,Z6814,Z1924,Z1924⟩,⟨(R u57 Z2941 57),(R Z7832 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z268,(R (R (R Z4744 u48 48) u76 76) u112 112),Z268,Z268⟩,⟨(R u71 Z1163 71),Z5444,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2175,Z6968,Z2175,Z2175⟩,Z3341⟩,⟨⟨(R u65 Z424 65),(R Z4911 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1520 62),Z5666,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2394 126),Z7198,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3611⟩,⟨⟨Z680,(R (R Z5040 u48 48) u112 112),Z680,Z680⟩,⟨Z1753,(R Z5803 u107 107),Z1753,Z1753⟩,⟨Z2680,(R Z7588 u28 28),Z2680,Z2680⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4515,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z968 u84 84),(R (R Z5240 u48 48) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1975,Z6849,Z1975,Z1975⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z304 7),(R Z4778 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1205 u56 56),(R Z5475 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2244,Z7005,Z2244,Z2244⟩,Z3388⟩,⟨⟨Z503,Z4932,Z503,Z503⟩,⟨Z1614,Z5709,Z1614,Z1614⟩,⟨(R u57 Z2518 57),(R (R Z7255 u28 28) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3649⟩,⟨⟨(R u7 Z710 7),(R Z5091 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1789,(R (R Z5848 u48 48) u112 112),Z1789,Z1789⟩,⟨Z2761,(R Z7628 u116 116),Z2761,Z2761⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4595 u48 48) u107 107) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u93 Z1058 93),Z5262,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2022 71),(R Z6881 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3107⟩,⟨⟨(R u71 Z327 71),(R (R Z4840 u76 76) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1362 u28 28),Z5593,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z7064,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,Z3451⟩,⟨⟨Z555,Z4985,Z555,Z555⟩,⟨(R Z1655 u94 94),(R (R Z5734 u48 48) u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2582 u18 18),(R (R Z7360 u28 28) u116 116),(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3719⟩,⟨⟨(R u71 Z748 71),(R Z5128 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1828,Z6733,Z1828,Z1828⟩,⟨(R u126 Z2806 126),(R Z7728 u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨Z166,(R (R Z4658 u48 48) u112 112),Z166,Z166⟩,⟨(R u82 Z1114 82),(R (R Z5292 u48 48) u112 112),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u121 Z2119 121),Z6900,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z363 71),(R (R Z4870 u76 76) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1390 u89 89),Z5626,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R Z2344 u125 125),Z7148,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3524⟩,⟨⟨(R u93 Z637 93),(R Z5012 u107 107),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1712,(R (R Z5769 u48 48) u112 112),Z1712,Z1712⟩,⟨Z2655,(R (R Z7451 u28 28) u116 116),Z2655,Z2655⟩,Z3783⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5155 u84 84),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1879,Z6760,Z1879,Z1879⟩,⟨(R u120 Z2857 120),(R (R Z7768 u28 28) u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4131 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4161 u48 48) u84 84) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z5165 u48 48) u84 84) u112 112),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1900,Z6782,Z1900,Z1900⟩,⟨(R u120 (R u104 Z2907 104) 120),Z7799,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩⟩,⟨⟨Z194,Z4674,Z194,Z194⟩,⟨(R u7 Z1135 7),Z5299,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,(R Z6922 u28 28),Z2151,Z2151⟩,Z3318⟩,⟨⟨(R u71 Z368 71),(R Z4878 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1427,(R (R Z5633 u48 48) u112 112),Z1427,Z1427⟩,⟨(R u62 Z2354 62),(R Z7161 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3534⟩,⟨⟨Z652,(R Z5021 u107 107),Z652,Z652⟩,⟨Z1729,Z5777,Z1729,Z1729⟩,⟨(R Z2660 u116 116),(R Z7466 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4342 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,Z5211,Z924,Z924⟩,⟨Z1949,Z6831,Z1949,Z1949⟩,(R u121 Z2955 121)⟩,⟨⟨Z289,(R (R Z4758 u76 76) u84 84),Z289,Z289⟩,⟨(R u71 Z1172 71),(R (R Z5457 u48 48) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2186 u122 122),Z6979,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3357⟩,⟨⟨Z453,(R Z4916 u84 84),Z453,Z453⟩,⟨(R Z1574 u29 29),(R Z5674 u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u63 Z2418 63),Z7220,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3617⟩,⟨⟨Z689,(R Z5060 u84 84),Z689,Z689⟩,⟨Z1758,(R (R Z5819 u48 48) u112 112),Z1758,Z1758⟩,⟨(R Z2691 u56 56),(R Z7594 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4528 u48 48) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,Z5248,Z989,Z989⟩,⟨(R u7 Z1995 7),Z6859,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z315 7),(R Z4807 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1223 120),Z5484,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2252,Z7021,Z2252,Z2252⟩,Z3427⟩,⟨⟨Z531,Z4956,Z531,Z531⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R Z5718 u48 48) u107 107) u112 112),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u121 Z2541 121),(R Z7270 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3670⟩,⟨⟨(R u7 Z720 7),(R Z5098 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1813 u107 107),Z6689,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2770 u125 125),(R Z7671 u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4622 u48 48) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,Z5271,Z1076,Z1076⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6888,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R u71 Z332 71),(R Z4851 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1372,Z5602,Z1372,Z1372⟩,⟨(R Z2316 u61 61),(R Z7080 u116 116),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3498⟩,⟨⟨(R Z572 u28 28),(R Z4993 u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u1 Z1666 1),Z5743,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u82 Z2605 82),(R Z7413 u28 28),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3737⟩,⟨⟨Z764,(R Z5136 u84 84),Z764,Z764⟩,⟨(R u104 Z1845 104),Z6741,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u126 Z2815 126),(R (R Z7739 u28 28) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4051 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4167 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u90 (R u82 Z895 82) 90),(R Z5170 u84 84),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1911,Z6786,Z1911,Z1911⟩,⟨(R u120 (R u104 Z2924 104) 120),(R Z7813 u116 116),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4736 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),Z5431,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2162,Z6939,Z2162,Z2162⟩,Z3322⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4885 u48 48) u76 76) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5639,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u62 Z2367 62),(R Z7172 u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3550⟩,⟨⟨Z663,Z5030,Z663,Z663⟩,⟨Z1741,(R (R (R Z5789 u48 48) u107 107) u112 112),Z1741,Z1741⟩,⟨(R Z2664 u116 116),(R Z7484 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4356,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z942,Z5218,Z942,Z942⟩,⟨(R u104 Z1954 104),(R Z6839 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z293,(R (R Z4764 u76 76) u84 84),Z293,Z293⟩,⟨Z1182,Z5465,Z1182,Z1182⟩,⟨Z2196,Z6986,Z2196,Z2196⟩,Z3375⟩,⟨⟨(R u90 Z483 90),Z4925,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1584,(R (R Z5688 u48 48) u112 112),Z1584,Z1584⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7238 u28 28),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3632⟩,⟨⟨(R Z699 u94 94),(R Z5065 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1762,Z5826,Z1762,Z1762⟩,⟨(R Z2740 u61 61),(R Z7603 u116 116),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4562 u48 48) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1044 u29 29),Z5252,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6866,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u71 Z319 71),(R (R Z4829 u76 76) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1250 57),(R (R Z5492 u48 48) u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2262,Z7038,Z2262,Z2262⟩,Z3437⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4962,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1640,(R Z5723 u107 107),Z1640,Z1640⟩,⟨(R u121 Z2548 121),(R Z7288 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3707⟩,⟨⟨(R u71 Z733 71),(R Z5119 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1817 u107 107),Z6718,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2780 62),(R Z7690 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3885⟩⟩,⟨⟨⟨Z155,(R (R Z4649 u48 48) u112 112),Z155,Z155⟩,⟨(R Z1098 u18 18),(R (R (R Z5278 u48 48) u107 107) u112 112),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R (R u104 Z2078 104) u112 112),Z6892,(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u7 Z336 7),(R Z4860 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1376,(R Z5608 u107 107),Z1376,Z1376⟩,⟨(R Z2321 u61 61),(R Z7116 u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3505⟩,⟨⟨(R Z625 u29 29),Z4997,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1694 65),(R Z5757 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,Z7427,Z2620,Z2620⟩,Z3756⟩,⟨⟨(R Z780 u48 48),(R Z5142 u84 84),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1853,Z6749,Z1853,Z1853⟩,⟨(R u63 Z2839 63),(R Z7750 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z4094 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4207,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 (R u82 Z908 82) 90),(R (R (R Z5176 u48 48) u84 84) u112 112),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1921,(R Z6808 u28 28),Z1921,Z1921⟩,⟨(R u57 Z2937 57),(R Z7828 u116 116),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4741 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),Z5439,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2167,(R Z6961 u28 28),Z2167,Z2167⟩,Z3328⟩,⟨⟨(R u65 Z415 65),(R Z4908 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5658,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R u126 Z2384 126),Z7193,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3575⟩,⟨⟨Z677,(R (R Z5036 u48 48) u112 112),Z677,Z677⟩,⟨Z1749,(R (R (R Z5798 u48 48) u107 107) u112 112),Z1749,Z1749⟩,⟨Z2674,(R Z7578 u28 28),Z2674,Z2674⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4482,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),Z5237,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1963 104),(R Z6844 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z297,(R Z4774 u76 76),Z297,Z297⟩,⟨Z1194,Z5471,Z1194,Z1194⟩,⟨Z2212,(R Z6995 u28 28),Z2212,Z2212⟩,Z3384⟩,⟨⟨(R Z488 u76 76),Z4929,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1604 u127 127),Z5694,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2507,(R Z7250 u28 28),Z2507,Z2507⟩,Z3644⟩,⟨⟨(R Z704 u94 94),(R Z5069 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1773,(R (R Z5841 u48 48) u112 112),Z1773,Z1773⟩,⟨(R Z2745 u61 61),Z7615,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4575,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1053,Z5258,Z1053,Z1053⟩,⟨(R u71 Z2018 71),Z6878,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z324 71),(R Z4833 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1341,(R Z5589 u107 107),Z1341,Z1341⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z7046,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3445⟩,⟨⟨Z550,(R Z4982 u107 107),Z550,Z550⟩,⟨Z1652,Z5728,Z1652,Z1652⟩,⟨Z2560,Z7303,Z2560,Z2560⟩,Z3713⟩,⟨⟨(R u71 Z742 71),(R Z5123 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,(R Z6729 u116 116),Z1822,Z1822⟩,⟨(R u62 Z2792 62),Z7708,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨Z163,(R (R Z4654 u48 48) u112 112),Z163,Z163⟩,⟨(R u82 Z1103 82),Z5287,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u57 Z2095 57),Z6897,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u7 Z342 7),(R Z4864 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1387,(R (R (R Z5618 u48 48) u107 107) u112 112),Z1387,Z1387⟩,⟨Z2336,(R Z7133 u28 28),Z2336,Z2336⟩,Z3515⟩,⟨⟨(R u93 Z631 93),Z5007,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1701 65),Z5763,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2637,(R Z7446 u28 28),Z2637,Z2637⟩,Z3778⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R (R Z5150 u48 48) u84 84) u112 112),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨(R u104 Z1862 104),Z6755,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u120 Z2852 120),(R Z7763 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4226 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R Z5185 u84 84),Z917,Z917⟩,⟨Z1931,Z6815,Z1931,Z1931⟩,⟨(R u57 Z2945 57),(R Z7838 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z269,(R Z4746 u76 76),Z269,Z269⟩,⟨(R u71 Z1165 71),(R (R Z5447 u48 48) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2177,(R Z6969 u116 116),Z2177,Z2177⟩,Z3351⟩,⟨⟨(R u65 Z428 65),(R (R Z4912 u84 84) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,Z5667,Z1553,Z1553⟩,⟨(R Z2396 u112 112),(R Z7200 u116 116),(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3613⟩,⟨⟨Z682,Z5042,Z682,Z682⟩,⟨Z1754,(R Z5807 u107 107),Z1754,Z1754⟩,⟨Z2681,(R Z7589 u28 28),Z2681,Z2681⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4519 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,Z5241,Z969,Z969⟩,⟨Z1977,Z6852,Z1977,Z1977⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z306 7),(R Z4780 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1206 u56 56),(R Z5479 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2245,Z7009,Z2245,Z2245⟩,Z3390⟩,⟨⟨Z514,Z4933,Z514,Z514⟩,⟨Z1620,(R (R Z5710 u48 48) u112 112),Z1620,Z1620⟩,⟨(R u57 Z2521 57),Z7261,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3651⟩,⟨⟨(R u7 Z713 7),(R (R Z5093 u84 84) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1790,Z5853,Z1790,Z1790⟩,⟨Z2764,(R Z7630 u116 116),Z2764,Z2764⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4598 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u93 Z1060 93),Z5264,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2023 71),(R Z6883 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3116⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4842 u48 48) u76 76) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1363 u28 28),Z5594,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2294 u76 76) u112 112),Z7071,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3456⟩,⟨⟨Z557,Z4986,Z557,Z557⟩,⟨(R Z1656 u94 94),(R (R Z5736 u48 48) u112 112),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2584 u18 18),Z7370,(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3722⟩,⟨⟨(R u71 Z749 71),(R (R Z5129 u84 84) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1832,Z6735,Z1832,Z1832⟩,⟨(R u126 Z2807 126),Z7729,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4019 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4659 u48 48) u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1118,(R (R Z5293 u48 48) u112 112),Z1118,Z1118⟩,⟨(R u121 Z2126 121),Z6910,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4871 u76 76) u107 107),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1391 u89 89),Z5627,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R Z2345 u125 125),(R Z7150 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3525⟩,⟨⟨Z638,(R (R Z5014 u48 48) u112 112),Z638,Z638⟩,⟨Z1714,(R (R Z5770 u48 48) u112 112),Z1714,Z1714⟩,⟨Z2656,Z7454,Z2656,Z2656⟩,Z3784⟩,⟨⟨Z811,(R (R Z5157 u84 84) u107 107),Z811,Z811⟩,⟨Z1893,Z6761,Z1893,Z1893⟩,⟨(R u120 Z2858 120),(R Z7780 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4147 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31864 ok31864)
