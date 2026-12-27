import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s32175 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125351036780555) (lf 155653) (lf 155653)) (node (lf 1333091880732508168) (lf 819749700650844188) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14027448523) (lf 8265006138411358617658) (lf 14027448523) (lf 14027448523)) (node (lf 15168323762) (lf 6125039685380314759180) (lf 15168323762) (lf 15168323762))) (node (node (lf 1663115) (lf 1080966174479351866) (lf 1663115) (lf 1663115)) (node (lf 105564995961004) (lf 8855491083462813499420) (lf 105564995961004) (lf 105564995961004)) (node (lf 104576584825608357357961290) (lf 8855464081656258527296) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3391773) (lf 7231844335302459260950) (lf 3391773) (lf 3391773))) (node (node (lf 1261021641035644936) (lf 1035953267949748324) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 102816351084699) (lf 1035951066443415592) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101206689) (lf 9150639022727563657306) (lf 15101206689) (lf 15101206689)) (node (lf 3490133) (lf 108862389141536) (lf 3490133) (lf 3490133))) (node (node (lf 53328528793629) (lf 100061195714584) (lf 53328528793629) (lf 53328528793629)) (node (lf 55531042054213) (lf 1035951071141085280) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071985919098699946) (lf 6125012661583527231496) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3539325) (lf 108864402407486) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1597579) (lf 11543412743) (lf 1597579) (lf 1597579)) (node (lf 8633913991695816810634) (lf 8486322014807327686684) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7583965201) (lf 1053944574500307002) (lf 7583965201) (lf 7583965201)) (node (lf 1007725) (lf 7674737324360576057356) (lf 1007725) (lf 1007725))) (node (node (lf 1695919) (lf 1116998269764829248) (lf 1695919) (lf 1695919)) (node (lf 12550824083) (lf 864791188308672552) (lf 12550824083) (lf 12550824083)) (node (lf 761947) (lf 8486484168583169130568) (lf 761947) (lf 761947)) (node (lf 3457321) (lf 7674728322658879438870) (lf 3457321) (lf 3457321))) (node (node (lf 120409073868947) (lf 1117019160485757030) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575611) (lf 981884785868357686) (lf 12953575611) (lf 12953575611)) (node (lf 15504007363) (lf 8855491124144743727206) (lf 15504007363) (lf 15504007363)) (node (lf 3514795) (lf 7674737337554715590692) (lf 3514795) (lf 3514795))) (node (node (lf 1008911880453079196) (lf 900825483422728216) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13490512067) (lf 8043618185729653817398) (lf 13490512067) (lf 13490512067)) (node (lf 62129856929895) (lf 8781388844198808289288) (lf 62129856929895) (lf 62129856929895)) (node (lf 102263641554968) (lf 130855843250256) (lf 102263641554968) (lf 102263641554968)))) (node (node (node (lf 11074117765) (lf 136350985674872) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 8855301932278463594524) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107586579) (lf 9150611983537613340730) (lf 6107586579) (lf 6107586579)) (node (lf 3195139) (lf 6125039689778361270292) (lf 3195139) (lf 3195139))) (node (node (lf 10403094675) (lf 1080973871060746312) (lf 10403094675) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 1035930175722176552) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1576312652513787934) (lf 8855491107652069310536) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3473723) (lf 8191075029336124031002) (lf 3473723) (lf 3473723))) (node (node (lf 121506572230805) (lf 1008892084880637976) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806208975238779502624) (lf 1116994973712973882) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1062975421309026468) (lf 11812167728) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3457387) (lf 111061815083046) (lf 3457387) (lf 3457387))) (node (node (lf 1351717) (lf 125351037141016) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 8633977046484216512566) (lf 14027399365) (lf 14027399365)) (node (lf 8855513644349823500462) (lf 7674728314962298044424) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 136348502523928))) (node (node (node (lf 40134926082057) (lf 1080963975187660854) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040452267) (lf 1116978477548601372) (lf 16040452267) (lf 16040452267)) (node (lf 1827015) (lf 1008911876090396736) (lf 1827015) (lf 1827015)) (node (lf 3244303) (lf 7674728321559367811092) (lf 3244303) (lf 3244303))) (node (node (lf 1237015) (lf 1035947770123173978) (lf 1237015) (lf 1237015)) (node (lf 136352328261814) (lf 1026930672914726952) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826975) (lf 1080989262411497556) (lf 1826975) (lf 1826975)) (node (lf 3227975) (lf 828753601639006240) (lf 3227975) (lf 3227975))) (node (node (lf 4228112411) (lf 128649974317080) (lf 4228112411) (lf 4228112411)) (node (lf 5570617411) (lf 1080973873275338824) (lf 5570617411) (lf 5570617411)) (node (lf 1925227) (lf 7674512142180183867400) (lf 1925227) (lf 1925227)) (node (lf 3252619) (lf 7674755358550294872112) (lf 3252619) (lf 3252619))) (node (node (lf 56628540153895) (lf 1080992560946429976) (lf 56628540153895) (lf 56628540153895)) (node (lf 6241787973) (lf 8634085132875273601078) (lf 6241787973) (lf 6241787973)) (node (lf 132506990543024) (lf 7305577262904345001996) (lf 132506990543024) (lf 132506990543024)) (lf 1053928084040663068)))) (node (node (node (node (lf 548899) (lf 128652189450280) (lf 548899) (lf 548899)) (node (lf 58827831861283) (lf 1008900885000749084) (lf 58827831861283) (lf 58827831861283)) (node (lf 13893198023) (lf 9150449853951027707962) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 7305631306099873546252) (lf 8121147495) (lf 8121147495))) (node (node (lf 774704907278172292) (lf 105562176651328) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131954281685164) (lf 102266124582952) (lf 131954281685164) (lf 131954281685164)) (node (lf 122610379350219) (lf 8855491103254022799424) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522845) (lf 7231871356900223533078) (lf 3522845) (lf 3522845))) (node (node (lf 32437673631771) (lf 1053967666459263076) (lf 32437673631771) (lf 32437673631771)) (node (lf 102816283967642) (lf 1035953265466703912) (lf 102816283967642) (lf 102816283967642)) (node (lf 7181475939) (lf 8855464099248444571744) (lf 7181475939) (lf 7181475939)) (node (lf 3440987) (lf 130852622024736) (lf 3440987) (lf 3440987))) (node (node (lf 53328528777241) (lf 1035927976698888216) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907571876035) (lf 1053967668673855588) (lf 125907571876035) (lf 125907571876035)) (node (lf 893035) (lf 6051252706886319079432) (lf 893035) (lf 893035)) (node (lf 9060384779) (lf 7674755369545411149892) (lf 9060384779) (lf 9060384779)))) (node (node (node (lf 7158066364012550996100) (lf 119858311290970) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 837755298235498524) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353743) (lf 8412697184591615311930) (lf 132506252353743) (lf 132506252353743)) (node (lf 892989) (lf 5903633724897170210836) (lf 892989) (lf 892989))) (node (node (lf 3288473613) (lf 109956800512011) (lf 3288473613) (lf 3288473613)) (node (lf 12416491669) (lf 1008906378532012072) (lf 12416491669) (lf 12416491669)) (node (lf 6510321693) (lf 8412724213885960978504) (lf 6510321693) (lf 6510321693)) (node (lf 3244331) (lf 8191246163922941165590) (lf 3244331) (lf 3244331))) (node (node (lf 8043618171440365453450) (lf 1117021359509012586) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575583) (lf 1053942379906416694) (lf 12953575583) (lf 12953575583)) (node (lf 8634112179769926238370) (lf 720650715424620552) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424613) (lf 130852890460196) (lf 3424613) (lf 3424613))) (node (node (lf 2885984291) (lf 1026926274868150296) (lf 2885984291) (lf 2885984291)) (node (lf 13893165251) (lf 8633913996089433210934) (lf 13893165251) (lf 13893165251)) (node (lf 62129856897071) (lf 91268592222216) (lf 62129856897071) (lf 62129856897071)) (lf 109960223064088))) (node (node (node (lf 13221798021) (lf 864791193073483830) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 8265042150715703230492) (lf 3288719399) (lf 3288719399)) (node (lf 1728659) (lf 8855491099955487916090) (lf 1728659) (lf 1728659)) (node (lf 3326211) (lf 7010483405318030360596) (lf 3326211) (lf 3326211))) (node (node (lf 12013723795) (lf 123151745449995) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 900825483422728232) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025195679) (lf 1026940568519524436) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195197) (lf 96767358402586) (lf 3195197) (lf 3195197))) (node (node (lf 121506840682637) (lf 1080949679992307736) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691389089) (lf 1008911881190768704) (lf 106115691389089) (lf 106115691389089)) (node (lf 13208400242012121219142) (lf 5460866824533992112136) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342703) (lf 7305703380186586021930) (lf 3342703) (lf 3342703))) (node (node (lf 11611185315) (lf 1026940568519524376) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 1026920777310175286) (lf 1663051) (lf 1663051)) (node (lf 1657386792662171728) (lf 8191246156226359771144) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 819740903148535836))) (node (node (node (lf 9195012228) (lf 900822189384204346) (lf 9195012228) (lf 9195012228)) (node (lf 1450033) (lf 9150566931048665137180) (lf 1450033) (lf 1450033)) (node (lf 14967005335) (lf 1080969471202066496) (lf 14967005335) (lf 14967005335)) (node (lf 3195157) (lf 7674755343157132083220) (lf 3195157) (lf 3195157))) (node (node (lf 10256524826167014998022) (lf 1117012563415990362) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 33539064487963) (lf 1117002666804314152) (lf 33539064487963) (lf 33539064487963)) (node (lf 1585320401457348688) (lf 1117019159478976596) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408201) (lf 828755800662294560) (lf 3408201) (lf 3408201))) (node (node (lf 6375858207) (lf 102266124582936) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 125355869110356) (lf 15235326147) (lf 15235326147)) (node (lf 109412288176133265261609002) (lf 5903633718300100444168) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3449251) (lf 891820490707484740) (lf 3449251) (lf 3449251))) (node (node (lf 127005875298467) (lf 819740897712603164) (lf 127005875298467) (lf 127005875298467)) (node (lf 12249124504285802479628) (lf 8634103147273783115830) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 974931) (lf 5682272791614206427148) (lf 974931) (lf 974931)) (lf 1116978478823964700)))) (node (node (node (node (lf 1204357) (lf 100067101958198) (lf 1204357) (lf 1204357)) (node (lf 129204361732267) (lf 1080958479038808092) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040845519) (lf 8412616119798322495546) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161204) (lf 96766418878476) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1302667) (lf 1026926274868150279) (lf 1302667) (lf 1302667)) (node (lf 1499315) (lf 119858310889512) (lf 1499315) (lf 1499315)) (node (lf 999920078253867210) (lf 1008916274136907848) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178789) (lf 91269531746326) (lf 3178789) (lf 3178789))) (node (node (lf 50031738707987) (lf 1117018060974129252) (lf 50031738707987) (lf 50031738707987)) (node (lf 1423172670715281436) (lf 1080990361923141672) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 6913024035) (lf 8855491120846208843872) (lf 6913024035) (lf 6913024035)) (node (lf 3277151) (lf 828759099465662500) (lf 3277151) (lf 3277151))) (node (node (lf 87045020344130017658339344) (lf 864793387331960856) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1026930679425286276) (lf 1080990365949755494) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175177963) (lf 7231844327605877866504) (lf 16175177963) (lf 16175177963)) (node (lf 136348502523915) (lf 122058944790596) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 4630585349) (lf 126455380754439) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125901) (lf 8855274910680699322396) (lf 130303739125901) (lf 130303739125901)) (node (lf 131956429430990) (lf 8412724206189379584058) (lf 131956429430990) (lf 131956429430990)) (node (lf 1933532) (lf 7674521155976508391444) (lf 1933532) (lf 1933532))) (node (node (lf 3288604689) (lf 1008916276754251848) (lf 3288604689) (lf 3288604689)) (node (lf 11946721428) (lf 1080963973643681832) (lf 11946721428) (lf 11946721428)) (node (lf 15101305051) (lf 9150593976835685220424) (lf 15101305051) (lf 15101305051)) (node (lf 3309873) (lf 122055857782806) (lf 3309873) (lf 3309873))) (node (node (lf 18143888236557) (lf 85764591550488) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819292335) (lf 900822191598796858) (lf 12819292335) (lf 12819292335)) (node (lf 107598678076771388835266596) (lf 891800695404544032) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359079) (lf 909828290939273254) (lf 3359079) (lf 3359079))) (node (node (lf 12013838499) (lf 109956800512024) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 8265006136212335362102) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194343) (lf 7305703361494888349704) (lf 16175194343) (lf 16175194343)) (lf 119855827861528))) (node (node (node (lf 319495) (lf 981884783385329718) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 8855337961075482624028) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 8043681241621995257920) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178761) (lf 7674566191972782178324) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 126450682986507) (lf 1220629) (lf 1220629)) (node (lf 855785096552530086) (lf 1026926274868150312) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15101321423) (lf 1117012562409111636) (lf 15101321423) (lf 15101321423)) (node (lf 3408193) (lf 7674737332057157451802) (lf 3408193) (lf 3408193))) (node (node (lf 990879889489084556) (lf 102258474024984) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115624272032) (lf 1080969475228827712) (lf 106115624272032) (lf 106115624272032)) (node (lf 131407143526567) (lf 7305541231908302716936) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457393) (lf 7674755355251759988778) (lf 3457393) (lf 3457393))) (node (node (lf 15369347237) (lf 1035951066443415576) (lf 15369347237) (lf 15369347237)) (node (lf 1053955576127045770) (lf 1116992771199762486) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192107217) (lf 114358336749576) (lf 132507192107217) (lf 132507192107217)) (lf 900805696441352220))) (node (node (node (lf 1138699) (lf 1008908580441292858) (lf 1138699) (lf 1138699)) (node (lf 62125695639569) (lf 8855446047466539712540) (lf 62125695639569) (lf 62125695639569)) (node (lf 2040009) (lf 9150566950839874437184) (lf 2040009) (lf 2040009)) (node (lf 3277079) (lf 6051225692985136201750) (lf 3277079) (lf 3277079))) (node (node (lf 12282159251) (lf 1035951068658057312) (lf 12282159251) (lf 12282159251)) (node (lf 32439015923739) (lf 128649974677544) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585320401323032608) (lf 8412724223781565628506) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3457357) (lf 891813892027105312) (lf 3457357) (lf 3457357))) (node (node (lf 14966595743) (lf 119858310889496) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 136350985551956) (lf 14161633475) (lf 14161633475)) (node (lf 131407546245291) (lf 7010438362724686807048) (lf 131407546245291) (lf 131407546245291)) (node (lf 3187075) (lf 936857586492899398) (lf 3187075) (lf 3187075))) (node (node (lf 1035927981531652230) (lf 85767544438812) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465223) (lf 8855473083357955145782) (lf 5436465223) (lf 5436465223)) (node (lf 1007667) (lf 7674521151578461880332) (lf 1007667) (lf 1007667)) (lf 105562176487464)))) (node (node (node (node (lf 1335431) (lf 105564660097088) (lf 1335431) (lf 1335431)) (node (lf 129205167055019) (lf 819740899725983772) (lf 129205167055019) (lf 129205167055019)) (node (lf 62127843434569) (lf 9150485882748046737466) (lf 62127843434569) (lf 62127843434569)) (node (lf 2039992) (lf 12349177868) (lf 2039992) (lf 2039992))) (node (node (lf 1433735) (lf 1035933476472012864) (lf 1433735) (lf 1433735)) (node (lf 12550856883) (lf 128654404042792) (lf 12550856883) (lf 12550856883)) (node (lf 999919527894007962) (lf 1080973869248577608) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260711) (lf 12349259798) (lf 3260711) (lf 3260711))) (node (node (lf 120407194837147) (lf 1053968765970890854) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576148527) (lf 837769597792239670) (lf 34638576148527) (lf 34638576148527)) (node (lf 15772459235) (lf 9150621013826612281444) (lf 15772459235) (lf 15772459235)) (node (lf 3408225) (lf 12349374500) (lf 3408225) (lf 3408225))) (node (node (lf 123708011454623) (lf 1026922976333217816) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 1117024660526923888) (lf 1630279) (lf 1630279)) (node (lf 16175177901) (lf 828752500516749320) (lf 16175177901) (lf 16175177901)) (node (lf 9328459800) (lf 114362497499206) (lf 9328459800) (lf 9328459800)))) (node (node (node (lf 10000343173) (lf 128654404042763) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 8265006121918684200988) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 9150593969139103825978) (lf 6107603027) (lf 6107603027)) (node (lf 1818814) (lf 6272586620770541846548) (lf 1818814) (lf 1818814))) (node (node (lf 1812111379) (lf 1026930675532202056) (lf 1812111379) (lf 1812111379)) (node (lf 65424633159703) (lf 102260219002920) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 9150611991234194735176) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 7010483408616565243930) (lf 3522871) (lf 3522871))) (node (node (lf 85837127663781805736280076) (lf 864776894657298456) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738356162593) (lf 1026922981165400122) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307497435301) (lf 936839990213214246) (lf 130307497435301) (lf 130307497435301)) (node (lf 3539303) (lf 107763280150566) (lf 3539303) (lf 3539303))) (node (node (lf 15235080355) (lf 1053952271081603096) (lf 15235080355) (lf 15235080355)) (node (lf 1477224663142137864) (lf 9150449851752004452406) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16040943823) (lf 891813890416492552) (lf 16040943823) (lf 16040943823)) (lf 125353654517784))) (node (node (node (lf 1368199) (lf 1035927978913873974) (lf 1368199) (lf 1368199)) (node (lf 12819243183) (lf 1026906483659014172) (lf 12819243183) (lf 12819243183)) (node (lf 12544308438262509764628) (lf 8633977051981774651456) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3293449) (lf 8191102047635353419796) (lf 3293449) (lf 3293449))) (node (node (lf 10182728842672787832836) (lf 131950724382804) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 855784546461073558) (lf 1116998268757737512) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14967070879) (lf 1080987063388209236) (lf 14967070879) (lf 14967070879)) (node (lf 3522881) (lf 6493992592248802672672) (lf 3522881) (lf 3522881))) (node (node (lf 2214846487) (lf 119852807553048) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 1008916279237279816) (lf 4765294659) (lf 4765294659)) (node (lf 130857387704486) (lf 5682263782215928414216) (lf 130857387704486) (lf 130857387704486)) (node (lf 3359091) (lf 7305793455477668479024) (lf 3359091) (lf 3359091))) (node (node (lf 1368103) (lf 1053967664244621336) (lf 1368103) (lf 1368103)) (node (lf 5436432453) (lf 8855419040162426601526) (lf 5436432453) (lf 5436432453)) (node (lf 132507124990160) (lf 6124985642184786214924) (lf 132507124990160) (lf 132507124990160)) (lf 1026906483658555403))) (node (node (node (lf 614411) (lf 1026922978950807610) (lf 614411) (lf 614411)) (node (lf 106114751783085) (lf 8855464061865049227292) (lf 106114751783085) (lf 106114751783085)) (node (lf 51133398278171) (lf 8855446067257749012544) (lf 51133398278171) (lf 51133398278171)) (node (lf 3490073) (lf 8191048005539336503318) (lf 3490073) (lf 3490073))) (node (node (lf 13745439023113) (lf 1117015861950873696) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178115550791936065562) (lf 1026940568519524392) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101321377) (lf 8855464095949909688410) (lf 15101321377) (lf 15101321377)) (node (lf 3375445) (lf 7674728328156437577760) (lf 3375445) (lf 3375445))) (node (node (lf 12819095703) (lf 131952938975256) (lf 12819095703) (lf 12819095703)) (node (lf 6778560579) (lf 1053962171115716698) (lf 6778560579) (lf 6778560579)) (node (lf 1071986469458690250) (lf 8191029983444245594120) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3416479) (lf 13960151120) (lf 3416479) (lf 3416479))) (node (node (lf 26940786663433) (lf 1035913683047612444) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989323) (lf 9150666024534118629430) (lf 6375989323) (lf 6375989323)) (node (lf 111830139851395718072385586) (lf 7010456379322219577356) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 119855827861544))))) (node (node (node (node (node (lf 286725) (lf 125353654517800) (lf 286725) (lf 286725)) (node (lf 1333091880732491784) (lf 837764099160358940) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14027448519) (lf 8412580091001303466042) (lf 14027448519) (lf 14027448519)) (node (lf 991349) (lf 6272613637970259607564) (lf 991349) (lf 991349))) (node (node (lf 1155085) (lf 1116994971229945914) (lf 1155085) (lf 1155085)) (node (lf 131953275027628) (lf 9150638988642703196188) (lf 131953275027628) (lf 131953275027628)) (node (lf 104576584825608357357961242) (lf 9150611986836148224064) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3440925) (lf 8191075027137100775446) (lf 3440925) (lf 3440925))) (node (node (lf 1261025489527685128) (lf 1053967664244621319) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 104466155454634) (lf 1053965465221333032) (lf 104466155454634) (lf 104466155454634)) (node (lf 1013431976714698912) (lf 9150666044325327929434) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3539285) (lf 7674755349754201849888) (lf 3539285) (lf 3539285))) (node (node (lf 35736342749209) (lf 981884780365135896) (lf 35736342749209) (lf 35736342749209)) (node (lf 6778691653) (lf 1053965469650600032) (lf 6778691653) (lf 6778691653)) (node (lf 1941613) (lf 7010456377123196321800) (lf 1941613) (lf 1941613)) (node (lf 3383707) (lf 114361960628286) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 11543830612) (lf 1335443) (lf 1335443)) (node (lf 8633913990596238000266) (lf 8633895967397272535068) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192777) (lf 1080966172667183162) (lf 62128917192777) (lf 62128917192777)) (node (lf 1007709) (lf 108861046964236) (lf 1007709) (lf 1007709))) (node (node (lf 927837191354269830) (lf 1116998270033264704) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 12416606373) (lf 900819985864507432) (lf 12416606373) (lf 12416606373)) (node (lf 6241869853) (lf 8634058121173113978952) (lf 6241869853) (lf 6241869853)) (node (lf 3522857) (lf 8191237156723686408214) (lf 3522857) (lf 3522857))) (node (node (lf 6862900449933387776138) (lf 1117019160754192486) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691372703) (lf 1008906383632629814) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007331) (lf 9150639029324633423974) (lf 15504007331) (lf 15504007331)) (node (lf 3539297) (lf 108862657576996) (lf 3539297) (lf 3539297))) (node (node (lf 123158188531870) (lf 105558753935384) (lf 123158188531870) (lf 123158188531870)) (node (lf 127007083520195) (lf 8264979114614571089974) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129856929871) (lf 828753600028393480) (lf 62129856929871) (lf 62129856929871)) (lf 102263909990424))) (node (node (node (lf 13221601413) (lf 136350985707640) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693858444) (lf 9150449837458353291292) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12470404363979179180050) (lf 8634112156672061128762) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3227907) (lf 6272613642368306118676) (lf 3227907) (lf 3227907))) (node (node (lf 12013707411) (lf 1117002667811340360) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503480342) (lf 1053944574500093992) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1576312102422429726) (lf 9150639012831959007304) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3506491) (lf 87971265249306) (lf 3506491) (lf 3506491))) (node (node (lf 121506572230797) (lf 1026906483658555416) (lf 121506572230797) (lf 121506572230797)) (node (lf 1441187619047604256) (lf 900825490133680192) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 129757741613220) (lf 1507445) (lf 129757741613220) (lf 129757741613220)) (node (lf 3506539) (lf 114360350015526) (lf 3506539) (lf 3506539))) (node (node (lf 55528088969251) (lf 128649974677528) (lf 55528088969251) (lf 55528088969251)) (node (lf 13490495625) (lf 8855337975369133785142) (lf 13490495625) (lf 13490495625)) (node (lf 1974385) (lf 8191237149027105013768) (lf 1974385) (lf 1974385)) (lf 136348770959384))) (node (node (node (lf 79790579942186610048679940) (lf 1080963975456096310) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12819226791) (lf 8265123215508996046876) (lf 12819226791) (lf 12819226791)) (node (lf 1826967) (lf 1026926274868314176) (lf 1826967) (lf 1826967)) (node (lf 3260687) (lf 107762072190996) (lf 3260687) (lf 3260687))) (node (node (lf 30238247673875) (lf 1035947767908483083) (lf 30238247673875) (lf 30238247673875)) (node (lf 1531963) (lf 1035937872303685672) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 1117018059967332436) (lf 1843297) (lf 1843297)) (node (lf 3260743) (lf 7305658338692754096160) (lf 3260743) (lf 3260743))) (node (node (lf 6375596059) (lf 131948911853592) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 1117002670294368328) (lf 13356277955) (lf 13356277955)) (node (lf 59930564976683) (lf 8191020976244990836744) (lf 59930564976683) (lf 59930564976683)) (node (lf 3375481) (lf 111062486171696) (lf 3375481) (lf 3375481))) (node (node (lf 88858040197222780681601030) (lf 1117021358502264856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7315529797) (lf 8855446061760190873654) (lf 7315529797) (lf 7315529797)) (node (lf 958515) (lf 7453151215494289850380) (lf 958515) (lf 958515)) (lf 1080949681536499740)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131950724382760) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994520702000933650442) (lf 1026915283510263836) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966972619) (lf 900822185693216826) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 7453205258689818394636) (lf 8121147447) (lf 8121147447))) (node (node (lf 85771370446980) (lf 105562445086784) (lf 85771370446980) (lf 85771370446980)) (node (lf 1466419) (lf 105564659515432) (lf 1466419) (lf 1466419)) (node (lf 122610379350171) (lf 9150639008433912496192) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178785) (lf 7305658333195195957270) (lf 3178785) (lf 3178785))) (node (node (lf 32437539397651) (lf 1080989263955099748) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362575931) (lf 1053967664244621352) (lf 4362575931) (lf 4362575931)) (node (lf 6778806339) (lf 9150612004428334268512) (lf 6778806339) (lf 6778806339)) (node (lf 3473755) (lf 828753601907441700) (lf 3473755) (lf 3473755))) (node (node (lf 53330676293661) (lf 1053942375476805656) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907571875973) (lf 1080989266438127716) (lf 125907571875973) (lf 125907571875973)) (node (lf 7584194661) (lf 6125039683181291503624) (lf 7584194661) (lf 7584194661)) (node (lf 119855827861515) (lf 111063828348996) (lf 119855827861515) (lf 119855827861515)))) (node (node (node (lf 872488965) (lf 123156846141536) (lf 872488965) (lf 872488965)) (node (lf 130304007577771) (lf 8264979100320919928860) (lf 130304007577771) (lf 130304007577771)) (node (lf 132506252353737) (lf 8634058113476532584506) (lf 132506252353737) (lf 132506252353737)) (node (lf 761917) (lf 6124994653782087483412) (lf 761917) (lf 761917))) (node (node (lf 2214731785) (lf 109960491597896) (lf 2214731785) (lf 2214731785)) (node (lf 12349489316) (lf 1026920777309929512) (lf 12349489316) (lf 12349489316)) (node (lf 761941) (lf 8486511190180933402696) (lf 761941) (lf 761941)) (node (lf 3309867) (lf 108861718052886) (lf 3309867) (lf 3309867))) (node (node (lf 8043618172539877081226) (lf 1117021359777448042) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325111) (lf 1080963977670688822) (lf 12819325111) (lf 12819325111)) (node (lf 1876069) (lf 9127813128) (lf 1876069) (lf 1876069)) (node (lf 3457381) (lf 828759099599880230) (lf 3457381) (lf 3457381))) (node (node (lf 2886000675) (lf 1053947873035026456) (lf 2886000675) (lf 2886000675)) (node (lf 15503777987) (lf 8855274924974350483510) (lf 15503777987) (lf 15503777987)) (node (lf 13503516619794991923246) (lf 7305676339897124077576) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 109960491499544))) (node (node (node (lf 1105927) (lf 900819990092513334) (lf 1105927) (lf 1105927)) (node (lf 4228259887) (lf 8412616103305648078876) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 9150639005135377612858) (lf 14698569923) (lf 14698569923)) (node (lf 3482023) (lf 7231844334202947633172) (lf 3482023) (lf 3482023))) (node (node (lf 12013756563) (lf 123154631229524) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 105558753935400) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321423) (lf 1035947767908483156) (lf 15101321423) (lf 15101321423)) (node (lf 3309887) (lf 7674701303260138422298) (lf 3309887) (lf 3309887))) (node (node (lf 121506572181645) (lf 1116978477548142616) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691323553) (lf 1026926279700283456) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208400242012121219110) (lf 5682227753418909384712) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375473) (lf 12349423658) (lf 3375473) (lf 3375473))) (node (node (lf 125905692565667) (lf 1053962166686400536) (lf 125905692565667) (lf 125905692565667)) (node (lf 7181393995) (lf 1035927976699134006) (lf 7181393995) (lf 7181393995)) (node (lf 1657386792662171696) (lf 108860778528776) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 819740903416971292))) (node (node (node (lf 109960357789828) (lf 102263641767994) (lf 109960357789828) (lf 109960357789828)) (node (lf 62125695688745) (lf 8412724189696705167388) (lf 62125695688745) (lf 62125695688745)) (node (lf 122059885166742) (lf 1116998268757901376) (lf 122059885166742) (lf 122059885166742)) (node (lf 3162391) (lf 114359142055956) (lf 3162391) (lf 3162391))) (node (node (lf 10256632915856673923078) (lf 1117012563684425818) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 33539064422427) (lf 119852807913512) (lf 33539064422427) (lf 33539064422427)) (node (lf 1585320401457348640) (lf 1080992560946430036) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3457353) (lf 7453277327278972731424) (lf 3457353) (lf 3457353))) (node (node (lf 10805829787) (lf 105564659515416) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 126455380754516) (lf 13624729795) (lf 13624729795)) (node (lf 109412288176133265261412394) (lf 6124994647185017716744) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3473785) (lf 909834889216999492) (lf 3473785) (lf 3473785))) (node (node (lf 819750800901554310) (lf 837755296490520604) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12249124504285399777292) (lf 8855464076158700388406) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 974899) (lf 5903633720499123699724) (lf 974899) (lf 974899)) (lf 11543863336)))) (node (node (node (node (lf 1335429) (lf 100067101990966) (lf 1335429) (lf 1335429)) (node (lf 102815948431523) (lf 1116987276057837596) (lf 102815948431523) (lf 102815948431523)) (node (lf 1712209) (lf 8486403096093294919738) (lf 1712209) (lf 1712209)) (node (lf 206716307161204) (lf 882806691430170636) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1433739) (lf 1026926277217255488) (lf 1433739) (lf 1433739)) (node (lf 1532083) (lf 123156845821992) (lf 1532083) (lf 1532083)) (node (lf 999920078253867162) (lf 1026930672914825288) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195173) (lf 96767089967126) (lf 3195173) (lf 3195173))) (node (node (lf 85232590831888008332066826) (lf 1117018059967332363) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 1117019159478976552) (lf 1564735) (lf 1564735)) (node (lf 7181459523) (lf 9150639026026098540640) (lf 7181459523) (lf 7181459523)) (node (lf 3318163) (lf 7305703376888051138596) (lf 3318163) (lf 3318163))) (node (node (lf 87046200935750735069642768) (lf 900822184887795736) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1026930679425286276) (lf 1117019162968784998) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726117) (lf 7305631303900850290696) (lf 15906726117) (lf 15906726117)) (node (lf 85770966892568) (lf 130855037943876) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 4630683653) (lf 126455380754443) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 9150422815860589019164) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898670280) (lf 8486511182484352008250) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16040845503) (lf 8191029990041315360788) (lf 16040845503) (lf 16040845503))) (node (node (lf 5436088337) (lf 1026930672914726919) (lf 5436088337) (lf 5436088337)) (node (lf 12349374612) (lf 1116992771199516712) (lf 12349374612) (lf 12349374612)) (node (lf 14832853149) (lf 8486529204579442917448) (lf 14832853149) (lf 14832853149)) (node (lf 3359031) (lf 6125039693076896153626) (lf 3359031) (lf 3359031))) (node (node (lf 15944730714125) (lf 94568469200920) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292319) (lf 102266124795962) (lf 12819292319) (lf 12819292319)) (node (lf 13134604257418382180388) (lf 936836691275677728) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3408231) (lf 12349390886) (lf 3408231) (lf 3408231))) (node (node (lf 15235063971) (lf 1008916274136809496) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 8412580088802280210486) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194319) (lf 7453277314084833198088) (lf 16175194319) (lf 16175194319)) (lf 123154362794008))) (node (node (node (lf 581639) (lf 1008906381149601846) (lf 581639) (lf 581639)) (node (lf 7449468967) (lf 9150485866255372320796) (lf 7449468967) (lf 7449468967)) (node (lf 12544308438262509879364) (lf 8265042170506912530496) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3211529) (lf 8191075026037589147668) (lf 3211529) (lf 3211529))) (node (node (lf 46730922074131) (lf 128651921014868) (lf 46730922074131) (lf 46730922074131)) (node (lf 855785096552530070) (lf 1035933474257109032) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 15101321375) (lf 1026943867054456916) (lf 15101321375) (lf 15101321375)) (node (lf 3440961) (lf 7674755346455666966554) (lf 3440961) (lf 3440961))) (node (node (lf 990878240020267148) (lf 105557411561496) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115624206496) (lf 1116998272247857216) (lf 106115624206496) (lf 106115624206496)) (node (lf 127008828350631) (lf 7453115184498247565320) (lf 127008828350631) (lf 127008828350631)) (node (lf 3482023) (lf 114360618450986) (lf 3482023) (lf 3482023))) (node (node (lf 125905692565637) (lf 1053965465221333016) (lf 125905692565637) (lf 125905692565637)) (node (lf 1053962173398212746) (lf 8265123229802647207990) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132507192107185) (lf 122054918258696) (lf 132507192107185) (lf 132507192107185)) (lf 85770967351324))) (node (node (node (lf 106507) (lf 1026922976333217799) (lf 106507) (lf 106507)) (node (lf 62126769446929) (lf 9150593952646429409308) (lf 62126769446929) (lf 62126769446929)) (node (lf 16711950537) (lf 8412724209487914467392) (lf 16711950537) (lf 16711950537)) (node (lf 3293463) (lf 6125012669280108625942) (lf 3293463) (lf 3293463))) (node (node (lf 12282224791) (lf 1035951066443415563) (lf 12282224791) (lf 12282224791)) (node (lf 94905178124558541550665770) (lf 131948912214056) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101321437) (lf 9150593986731289870426) (lf 15101321437) (lf 15101321437)) (node (lf 3490125) (lf 909828290536620064) (lf 3490125) (lf 3490125))) (node (node (lf 10671579287) (lf 123156845821976) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 1008926174841929818) (lf 15235375299) (lf 15235375299)) (node (lf 131407411962059) (lf 7231799291609604079624) (lf 131407411962059) (lf 131407411962059)) (node (lf 3219847) (lf 13289062470) (lf 3219847) (lf 3219847))) (node (node (lf 8486322024707295297670) (lf 981870486713860124) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6376005711) (lf 9150620988537844842550) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 82472767504396) (lf 811091) (lf 811091)) (lf 109960223064104)))) (node (node (node (node (lf 1597575) (lf 105564659515403) (lf 1597575) (lf 1597575)) (node (lf 129205167022243) (lf 8043600157037493141532) (lf 129205167022243) (lf 129205167022243)) (node (lf 6510223433) (lf 981886979388637242) (lf 6510223433) (lf 6510223433)) (node (lf 1007723) (lf 7453340366678639755276) (lf 1007723) (lf 1007723))) (node (node (lf 1695879) (lf 1035933474257109003) (lf 1695879) (lf 1695879)) (node (lf 12282388643) (lf 131952938975272) (lf 12282388643) (lf 12282388643)) (node (lf 1810525) (lf 1117002666804412488) (lf 1810525) (lf 1810525)) (node (lf 3309863) (lf 8191210135125922136086) (lf 3309863) (lf 3309863))) (node (node (lf 102814874558611) (lf 1080990363466727526) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732417495893667069982) (lf 864791195556511798) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15369789635) (lf 8855491123045232099428) (lf 15369789635) (lf 15369789635)) (node (lf 3440993) (lf 7305793448880598712356) (lf 3440993) (lf 3440993))) (node (node (lf 123708011454621) (lf 1053944574500093976) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027628456416746422278) (lf 7084387493895012302902) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15906676909) (lf 7305649318299359805448) (lf 15906676909) (lf 15906676909)) (node (lf 11543830552) (lf 122059079008326) (lf 11543830552) (lf 11543830552)))) (node (node (node (lf 11074084997) (lf 128654404313194) (lf 11074084997) (lf 11074084997)) (node (lf 792728653582860428) (lf 8412580074508629049372) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5704933443) (lf 8486529196882861523002) (lf 5704933443) (lf 5704933443)) (node (lf 15973728446) (lf 7010456383720266088468) (lf 15973728446) (lf 15973728446))) (node (node (lf 1812127763) (lf 1053952273028038728) (lf 1812127763) (lf 1812127763)) (node (lf 11437260579116744491030) (lf 981886979388424232) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332690034767) (lf 8634112164368642523208) (lf 53332690034767) (lf 53332690034767)) (node (lf 3359035) (lf 7231844337501482516506) (lf 3359035) (lf 3359035))) (node (node (lf 88521223397525) (lf 900805692213133336) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738221944865) (lf 1035930180420157498) (lf 35738221944865) (lf 35738221944865)) (node (lf 129757741859012) (lf 11141079078) (lf 129757741859012) (lf 129757741859012)) (node (lf 3359083) (lf 7674737338654227218470) (lf 3359083) (lf 3359083))) (node (node (lf 12013887651) (lf 1080973869248479256) (lf 12013887651) (lf 12013887651)) (node (lf 13490512069) (lf 900819986669961270) (lf 13490512069) (lf 13490512069)) (node (lf 16040943791) (lf 12349145096) (lf 16040943791) (lf 16040943791)) (lf 126452897726488))) (node (node (node (lf 1630343) (lf 1035927979182309430) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 1035913683047972892) (lf 16040468655) (lf 16040468655)) (node (lf 1827027) (lf 8855337980866691924032) (lf 1827027) (lf 1827027)) (node (lf 3195149) (lf 91269397528596) (lf 3195149) (lf 3195149))) (node (node (lf 10537312403) (lf 136348502523988) (lf 10537312403) (lf 10537312403)) (node (lf 12953526455) (lf 109956800512040) (lf 12953526455) (lf 12953526455)) (node (lf 14967070927) (lf 1117015860944044116) (lf 14967070927) (lf 14967070927)) (node (lf 3547567) (lf 7305649331493499338784) (lf 3547567) (lf 3547567))) (node (node (lf 4228128799) (lf 123151745089560) (lf 4228128799) (lf 4228128799)) (node (lf 5570601027) (lf 1026930677746794568) (lf 5570601027) (lf 5570601027)) (node (lf 127008761233574) (lf 5903624711100845686792) (lf 127008761233574) (lf 127008761233574)) (node (lf 3391859) (lf 107763951239216) (lf 3391859) (lf 3391859))) (node (node (lf 30239321546787) (lf 1080989262411497496) (lf 30239321546787) (lf 30239321546787)) (node (lf 5436432397) (lf 9150566945342316298294) (lf 5436432397) (lf 5436432397)) (node (lf 132507124990128) (lf 6272559594774731063308) (lf 132507124990128) (lf 132507124990128)) (lf 1026906486276390940))) (node (node (node (lf 1155211) (lf 1035930175722176523) (lf 1155211) (lf 1155211)) (node (lf 132503030849709) (lf 9150611967044938924060) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232909905995) (lf 9150593972437638709312) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522841) (lf 6125039690877872898070) (lf 3522841) (lf 3522841))) (node (node (lf 18143619768329) (lf 1117015862219309152) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911276715) (lf 1080983764853276712) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305041) (lf 9150612001129799385178) (lf 15101305041) (lf 15101305041)) (node (lf 3391829) (lf 8191237162221244547104) (lf 3391829) (lf 3391829))) (node (node (lf 14966841503) (lf 136350985551896) (lf 14966841503) (lf 14966841503)) (node (lf 55531042021443) (lf 1080983768879988826) (lf 55531042021443) (lf 55531042021443)) (node (lf 1071986469458690218) (lf 82472499068936) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3441021) (lf 15973417070) (lf 3441021) (lf 3441021))) (node (node (lf 26940786647049) (lf 1053928081825529884) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 7379562422871689527354) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 7231817308207136849932) (lf 1859795) (lf 1859795)) (lf 123154362794024))))) (node (node (node (node (node (lf 548869) (lf 126452897726504) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 864785696924631068) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 8486367067296275890234) (lf 14966989007) (lf 14966989007)) (node (lf 958565) (lf 7010483400919983849484) (lf 958565) (lf 958565))) (node (node (lf 9887580933094851559428) (lf 1116994971498381370) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1080969475564880044) (lf 9150666010240467468316) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 104576584825608357357895706) (lf 8855473088855513284672) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3473693) (lf 87970996813846) (lf 3473693) (lf 3473693))) (node (node (lf 1261025489527668744) (lf 1053967666190827620) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 104466155454618) (lf 1080987063388209192) (lf 104466155454618) (lf 104466155454618)) (node (lf 1859683) (lf 8486529217773582450784) (lf 1859683) (lf 1859683)) (node (lf 3359067) (lf 114359947362336) (lf 3359067) (lf 3359067))) (node (node (lf 53328528793625) (lf 1008906378532012056) (lf 53328528793625) (lf 53328528793625)) (node (lf 5704818693) (lf 1080987067414872160) (lf 5704818693) (lf 5704818693)) (node (lf 7584194667) (lf 7305604282303086018568) (lf 7584194667) (lf 7584194667)) (node (lf 9059893259) (lf 8191246189211708604484) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 1597587) (lf 11543863380) (lf 1597587) (lf 1597587)) (node (lf 8633913991695749628042) (lf 8855256896282189807644) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192721) (lf 1116994970223018042) (lf 62128917192721) (lf 62128917192721)) (node (lf 1007677) (lf 114358605185036) (lf 1007677) (lf 1007677))) (node (node (lf 1140957193) (lf 109956800512007) (lf 1140957193) (lf 1140957193)) (node (lf 12416606357) (lf 100061195714600) (lf 12416606357) (lf 12416606357)) (node (lf 6510321749) (lf 8855419050058031251528) (lf 6510321749) (lf 6510321749)) (node (lf 3162411) (lf 107762206408726) (lf 3162411) (lf 3162411))) (node (node (lf 8043492070650799079562) (lf 1080992562489983082) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575607) (lf 1026920782142144566) (lf 12953575607) (lf 12953575607)) (node (lf 15772442819) (lf 9150666050922397696102) (lf 15772442819) (lf 15772442819)) (node (lf 3375461) (lf 114360215797796) (lf 3375461) (lf 3375461))) (node (node (lf 123158188531868) (lf 981890277923356696) (lf 123158188531868) (lf 123158188531868)) (node (lf 13893181639) (lf 8412553067204515938358) (lf 13893181639) (lf 13893181639)) (node (lf 62129856929839) (lf 7305658325498614562824) (lf 62129856929839) (lf 62129856929839)) (lf 105562176487448))) (node (node (node (lf 11074183301) (lf 837769595309211702) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 900805693018800156) (lf 1433647) (lf 1433647)) (node (lf 1794259) (lf 8855473085556978401338) (lf 1794259) (lf 1794259)) (node (lf 3252619) (lf 6493974571253223391252) (lf 3252619) (lf 3252619))) (node (node (lf 14161191059) (lf 119855827861588) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 1080966172666970152) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101321435) (lf 9150666034429723279432) (lf 15101321435) (lf 15101321435)) (node (lf 3522875) (lf 7674593216869081333786) (lf 3522875) (lf 3522875))) (node (node (lf 88521223348365) (lf 1035913683047514136) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441187618913386528) (lf 105564659679296) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1892455) (lf 1507451) (lf 1892455) (lf 1892455)) (node (lf 3162479) (lf 122056931524646) (lf 3162479) (lf 3162479))) (node (node (lf 55528088969221) (lf 136347495596056) (lf 55528088969221) (lf 55528088969221)) (node (lf 14027399305) (lf 9150485880549023481910) (lf 14027399305) (lf 14027399305)) (node (lf 62129856716849) (lf 107761266884616) (lf 62129856716849) (lf 62129856716849)) (lf 85770966990876))) (node (node (node (lf 79791760533807327459983364) (lf 1116992772206690358) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452263) (lf 8412697168098940895260) (lf 16040452263) (lf 16040452263)) (node (lf 1630359) (lf 1035933474257272896) (lf 1630359) (lf 1630359)) (node (lf 3293455) (lf 7674737328758622568468) (lf 3293455) (lf 3293455))) (node (node (lf 30238650343447) (lf 1080983766396960858) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638710399019) (lf 1053952271081603112) (lf 34638710399019) (lf 34638710399019)) (node (lf 53332689952801) (lf 1053968763756265556) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293511) (lf 8191102054232423186464) (lf 3293511) (lf 3293511))) (node (node (lf 4228112407) (lf 136347495235608) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 119858310889556) (lf 13624713411) (lf 13624713411)) (node (lf 61030076604459) (lf 81372987424776) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408249) (lf 114361021104176) (lf 3408249) (lf 3408249))) (node (node (lf 88859811084653856798556166) (lf 1117024657037197336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436383245) (lf 9150593966940080570422) (lf 5436383245) (lf 5436383245)) (node (lf 1007735) (lf 7674512144379207122956) (lf 1007735) (lf 1007735)) (lf 1080949681804935196)))) (node (node (node (node (lf 1106053) (lf 136348502523944) (lf 1106053) (lf 1106053)) (node (lf 10994736874783047434250) (lf 1035922482765021212) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040714443) (lf 8043681238323460374586) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 7674566187574735667212) (lf 7986798647) (lf 7986798647))) (node (node (lf 94567463469188) (lf 981890280943468608) (lf 94567463469188) (lf 94567463469188)) (node (lf 3959873587) (lf 109962706092072) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066955) (lf 9150666030031676768320) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211553) (lf 7674593214670058078230) (lf 3211553) (lf 3211553))) (node (node (lf 50031738724379) (lf 1080989264223535204) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124061) (lf 1080989262411497512) (lf 4094124061) (lf 4094124061)) (node (lf 7181492323) (lf 8855473106447699329120) (lf 7181492323) (lf 7181492323)) (node (lf 3490139) (lf 7305658340891777351716) (lf 3490139) (lf 3490139))) (node (node (lf 53328528744465) (lf 1080963973643681816) (lf 53328528744465) (lf 53328528744465)) (node (lf 125357748953282) (lf 1117018063457157220) (lf 125357748953282) (lf 125357748953282)) (node (lf 925805) (lf 6493974564656153624584) (lf 925805) (lf 925805)) (node (lf 123154362793995) (lf 8191291225207982391364) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 1409359877) (lf 123156846174304) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 8412553052910864777244) (lf 95119232770189) (lf 95119232770189)) (node (lf 123159329751240) (lf 8855419042361449857082) (lf 123159329751240) (lf 123159329751240)) (node (lf 14020074998952721350716) (lf 6493929535256949604372) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 3288473609) (lf 981894678989979720) (lf 3288473609) (lf 3288473609)) (node (lf 12349489300) (lf 1035927976698888232) (lf 12349489300) (lf 12349489300)) (node (lf 6241820701) (lf 8634085142770878251080) (lf 6241820701) (lf 6241820701)) (node (lf 3178801) (lf 7674755344256643710998) (lf 3178801) (lf 3178801))) (node (node (lf 1286173) (lf 1117024658043895920) (lf 1286173) (lf 1286173)) (node (lf 12819325103) (lf 1116992774689718326) (lf 12819325103) (lf 12819325103)) (node (lf 13134604257418382426180) (lf 792721503602212896) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3506533) (lf 7305703377987562766374) (lf 3506533) (lf 3506533))) (node (node (lf 11208532131) (lf 1080969471201902616) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 9150422830154240180278) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192090855) (lf 828759097586614280) (lf 132507192090855) (lf 132507192090855)) (lf 9060384792))) (node (node (node (lf 73735) (lf 100064618512438) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 8486403079600620503068) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 9150666026733141884986) (lf 14698569875) (lf 14698569875)) (node (lf 3514795) (lf 7305631310497920057364) (lf 3514795) (lf 3514795))) (node (node (lf 14161240211) (lf 125353386082388) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 981890277923356712) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843423) (lf 1053962166686400596) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 8191210137324945391642) (lf 3350935) (lf 3350935))) (node (node (lf 720662262378037388) (lf 11543052312) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115288670369) (lf 1035933478955040832) (lf 106115288670369) (lf 106115288670369)) (node (lf 13208400242012120989734) (lf 5903588682303826657288) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3408241) (lf 107763548586026) (lf 3408241) (lf 3408241))) (node (node (lf 15369281699) (lf 1117012562409111576) (lf 15369281699) (lf 15369281699)) (node (lf 129207314768067) (lf 1053942375477051446) (lf 129207314768067) (lf 129207314768067)) (node (lf 13577312605488510795824) (lf 7674755336560062316552) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 837755301658050588))) (node (node (node (lf 109960357789828) (lf 981886982408585274) (lf 109960357789828) (lf 109960357789828)) (node (lf 35737416572945) (lf 8486511165991677591580) (lf 35737416572945) (lf 35737416572945)) (node (lf 1843401) (lf 8412697187890150195264) (lf 1843401) (lf 1843401)) (node (lf 3211543) (lf 122055723565076) (lf 3211543) (lf 3211543))) (node (node (lf 10256632915856606773254) (lf 1026943869403299936) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576115739) (lf 123151745450024) (lf 34638576115739) (lf 34638576115739)) (node (lf 12986944728738600452128) (lf 1117021358502264916) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3490121) (lf 96767761055776) (lf 3490121) (lf 3490121))) (node (node (lf 10805829783) (lf 109962706092056) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 128654404042836) (lf 14161600707) (lf 14161600707)) (node (lf 109412288167125515646877738) (lf 6493929528659879837704) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3506553) (lf 936856486981271620) (lf 3506553) (lf 3506553))) (node (node (lf 1035923583015338118) (lf 864776894657396764) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124504285802430476) (lf 9150611981338590085174) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1007715) (lf 7231799293808627335180) (lf 1007715) (lf 1007715)) (lf 100064618266664)))) (node (node (node (node (lf 1597573) (lf 102266125246522) (lf 1597573) (lf 1597573)) (node (lf 129204227498147) (lf 6863008536317934354460) (lf 129204227498147) (lf 129204227498147)) (node (lf 7583965263) (lf 8633977048683239768122) (lf 7583965263) (lf 7583965263)) (node (lf 206716307161204) (lf 909828289194442764) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695883) (lf 1026926274868150283) (lf 1695883) (lf 1695883)) (node (lf 1466531) (lf 125355869110312) (lf 1466531) (lf 1466531)) (node (lf 999920078253801626) (lf 1035937872303784008) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162407) (lf 855785094336987158) (lf 3162407) (lf 3162407))) (node (node (lf 87421711769747) (lf 1117018061242564708) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356244535) (lf 1117021358502264872) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181459491) (lf 9150666047623862812768) (lf 7181459491) (lf 7181459491)) (node (lf 3342687) (lf 7453277329477995986980) (lf 3342687) (lf 3342687))) (node (node (lf 106113677910173) (lf 102260219002904) (lf 106113677910173) (lf 106113677910173)) (node (lf 125357547602052) (lf 1080992564973011050) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906726061) (lf 8191075019440519381000) (lf 15906726061) (lf 15906726061)) (node (lf 85771235328024) (lf 111063962566726) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 4630814725) (lf 128654404042759) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577765) (lf 7379562406379015110684) (lf 130304007577765) (lf 130304007577765)) (node (lf 131956429430984) (lf 8634085135074296856634) (lf 131956429430984) (lf 131956429430984)) (node (lf 1949918) (lf 82473304375316) (lf 1949918) (lf 1949918))) (node (node (lf 5436219409) (lf 1026930675263766600) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 864793387331960872) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 8634103157169387765832) (lf 15101304989) (lf 15101304989)) (node (lf 3408183) (lf 6272613645666841002010) (lf 3408183) (lf 3408183))) (node (node (lf 18143888187405) (lf 819740897712504856) (lf 18143888187405) (lf 18143888187405)) (node (lf 7084410014100092207262) (lf 981886984891613242) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 130307497681093) (lf 10738425888) (lf 130307497681093) (lf 130307497681093)) (node (lf 3424615) (lf 7305793449980110340134) (lf 3424615) (lf 3424615))) (node (node (lf 11476983971) (lf 1026930672914726936) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 8486367065097252634678) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194287) (lf 96766150443016) (lf 16175194287) (lf 16175194287)) (lf 123154631229464))) (node (node (node (lf 1122439) (lf 1026920779659116598) (lf 1122439) (lf 1122439)) (node (lf 11879702699) (lf 981870486714220572) (lf 11879702699) (lf 11879702699)) (node (lf 12544308438262509879316) (lf 8412616123096857378880) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3227913) (lf 87970862596116) (lf 3227913) (lf 3227913))) (node (node (lf 46731190542357) (lf 128652189450324) (lf 46731190542357) (lf 46731190542357)) (node (lf 828762948696850582) (lf 1053947873035026472) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14967070927) (lf 1035951066443415636) (lf 14967070927) (lf 14967070927)) (node (lf 3473729) (lf 114359544709146) (lf 3473729) (lf 3473729))) (node (node (lf 990879889489035404) (lf 109955994943512) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115221553312) (lf 109962706190408) (lf 106115221553312) (lf 106115221553312)) (node (lf 131407143297191) (lf 7674476113383164837896) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506545) (lf 12349472816) (lf 3506545) (lf 3506545))) (node (node (lf 15369281669) (lf 1080987063388209176) (lf 15369281669) (lf 15369281669)) (node (lf 1053962173196812426) (lf 8412697182392592056374) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507191877809) (lf 130851011411976) (lf 132507191877809) (lf 132507191877809)) (lf 85771235786780))) (node (node (node (lf 221195) (lf 1026922978682372154) (lf 221195) (lf 221195)) (node (lf 11215908654132681310224) (lf 8486529180390187106332) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16644833480) (lf 8486511185782886891584) (lf 16644833480) (lf 16644833480)) (node (lf 3326231) (lf 7010456384819777716246) (lf 3326231) (lf 3326231))) (node (node (lf 819742003734659206) (lf 1053965467167572064) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 94905178124558541550665754) (lf 136347495596072) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025212113) (lf 8486529214475047567450) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195219) (lf 12349341728) (lf 3195219) (lf 3195219))) (node (node (lf 12819095707) (lf 125355869110296) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 1026940573351444570) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407411962027) (lf 7305586267904576503816) (lf 131407411962027) (lf 131407411962027)) (node (lf 3375485) (lf 936859785516154954) (lf 3375485) (lf 3375485))) (node (node (lf 26940786663461) (lf 1008892084880736284) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449747535) (lf 8855491097756464660534) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 6125012663782550487052) (lf 811059) (lf 811059)) (lf 109960491499560)))) (node (node (node (node (lf 1204363) (lf 105564660129856) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 8264961085922410414108) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7583965257) (lf 1008908577555513402) (lf 7583965257) (lf 7583965257)) (node (lf 1007707) (lf 7305793435686459179020) (lf 1007707) (lf 1007707))) (node (node (lf 1433759) (lf 1053947874981527616) (lf 1433759) (lf 1433759)) (node (lf 12282388627) (lf 136350985551912) (lf 12282388627) (lf 12282388627)) (node (lf 6510321755) (lf 8265123239698251857992) (lf 6510321755) (lf 6510321755)) (node (lf 3408169) (lf 7305793441184017317910) (lf 3408169) (lf 3408169))) (node (node (lf 120407060603027) (lf 1080990361923141643) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405487) (lf 900819992575541302) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789603) (lf 9150639028225121796196) (lf 15369789603) (lf 15369789603)) (node (lf 3473761) (lf 7674728330355460833316) (lf 3473761) (lf 3473761))) (node (node (lf 105563922088092) (lf 1080966172666970136) (lf 105563922088092) (lf 105563922088092)) (node (lf 98531217785703672605851654) (lf 7379535399074901999670) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080994218402152620) (lf 7453223270889304653832) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 100064618266648) (lf 114362765934666) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 13221568645) (lf 131952939163760) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693907620) (lf 8486367050803601473564) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5704933395) (lf 8634103149472806371386) (lf 5704933395) (lf 5704933395)) (node (lf 15973728446) (lf 7231817312605183361044) (lf 15973728446) (lf 15973728446))) (node (node (lf 5570256915) (lf 1053952273296474184) (lf 5570256915) (lf 5570256915)) (node (lf 11437512784544503578662) (lf 1008908577555300392) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034719) (lf 8855473093253559795784) (lf 53332690034719) (lf 53332690034719)) (node (lf 3391803) (lf 7305631313796454940698) (lf 3391803) (lf 3391803))) (node (node (lf 121506840682651) (lf 85767544340504) (lf 121506840682651) (lf 121506840682651)) (node (lf 1441187619047702576) (lf 1053944578929672250) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 129757741858980) (lf 101166881923120) (lf 129757741858980) (lf 129757741858980)) (node (lf 3391851) (lf 108862791794726) (lf 3391851) (lf 3391851))) (node (node (lf 15235113123) (lf 1117002666804314136) (lf 15235113123) (lf 15235113123)) (node (lf 14027399367) (lf 8043681236124437119030) (lf 14027399367) (lf 14027399367)) (node (lf 16040911055) (lf 7305766411889671651336) (lf 16040911055) (lf 16040911055)) (lf 126450682494987))) (node (node (node (lf 1122313) (lf 1053942377423388726) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 1053928081825890332) (lf 11745452199) (lf 11745452199)) (node (lf 1728711) (lf 9150485886046581620800) (lf 1728711) (lf 1728711)) (node (lf 3162383) (lf 96766955749396) (lf 3162383) (lf 3162383))) (node (node (lf 10537312389) (lf 136348770959444) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 981894675969933352) (lf 16711622839) (lf 16711622839)) (node (lf 14967070879) (lf 1035953265466703956) (lf 14967070879) (lf 14967070879)) (node (lf 3162439) (lf 90170691190816) (lf 3162439) (lf 3162439))) (node (node (lf 6375612447) (lf 125351036780568) (lf 6375612447) (lf 6375612447)) (node (lf 6644342851) (lf 1035937877001551944) (lf 6644342851) (lf 6644342851)) (node (lf 130857387475110) (lf 6493920521460625080328) (lf 130857387475110) (lf 130857387475110)) (node (lf 3424627) (lf 7674737344151785357360) (lf 3424627) (lf 3424627))) (node (node (lf 30239724216359) (lf 1117018059967332376) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315480645) (lf 8412724203990356328502) (lf 7315480645) (lf 7315480645)) (node (lf 1085498367919390896) (lf 7010429357724455305228) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1035913685262712860))) (node (node (node (lf 1269899) (lf 1053944576715079738) (lf 1269899) (lf 1269899)) (node (lf 132504104607919) (lf 8855473069064303984668) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232909840411) (lf 8486529200181396406336) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 6493974572352735019030) (lf 3162395) (lf 3162395))) (node (node (lf 18143619751945) (lf 1035953267681312868) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911276699) (lf 1117012562409111592) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101304993) (lf 8855473103149164445786) (lf 15101304993) (lf 15101304993)) (node (lf 3424597) (lf 107762877497376) (lf 3424597) (lf 3424597))) (node (node (lf 8191210140627843104918) (lf 864791188308672536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5704851525) (lf 1117012565899018330) (lf 5704851525) (lf 5704851525)) (node (lf 1071986469458493610) (lf 8781325793804024987656) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3473789) (lf 107764890763326) (lf 3473789) (lf 3473789))) (node (node (lf 1333091880732508196) (lf 1080949679992406044) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7449731143) (lf 864793388674187322) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 7305604284502109274124) (lf 1859763) (lf 1859763)) (lf 123154631229480))))) (node (node (node (node (node (lf 286739) (lf 126453166161960) (lf 286739) (lf 286739)) (node (lf 58827831894059) (lf 94568469659676) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040730831) (lf 8855301948771138011194) (lf 16040730831) (lf 16040730831)) (node (lf 958549) (lf 7231844329804901122060) (lf 958549) (lf 958549))) (node (node (lf 95118293049477) (lf 900825487650652224) (lf 95118293049477) (lf 95118293049477)) (node (lf 131954281685166) (lf 100067101294632) (lf 131954281685166) (lf 131954281685166)) (node (lf 104576584816600607743361050) (lf 9150620994035402981440) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3490077) (lf 828753600967917590) (lf 3490077) (lf 3490077))) (node (node (lf 1269787) (lf 1053967664244621323) (lf 1269787) (lf 1269787)) (node (lf 104466155389082) (lf 1117015860944044072) (lf 104466155389082) (lf 104466155389082)) (node (lf 6913040483) (lf 8634103170363527299168) (lf 6913040483) (lf 6913040483)) (node (lf 3391835) (lf 122056528871456) (lf 3391835) (lf 3391835))) (node (node (lf 35736342732825) (lf 1026920777309929496) (lf 35736342732825) (lf 35736342732825)) (node (lf 6778560517) (lf 1117015864433901664) (lf 6778560517) (lf 6778560517)) (node (lf 7315742821) (lf 84671522357256) (lf 7315742821) (lf 7315742821)) (node (lf 9060024331) (lf 108864805060676) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 1597603) (lf 119858311258202) (lf 1597603) (lf 1597603)) (node (lf 97318390292645) (lf 9150404801462079504412) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178595529) (lf 8265123232001670463546) (lf 132505178595529) (lf 132505178595529)) (node (lf 893021) (lf 5682272796012252938260) (lf 893021) (lf 893021))) (node (node (lf 2214731789) (lf 109960223162440) (lf 2214731789) (lf 2214731789)) (node (lf 12013838485) (lf 981884780365135912) (lf 12013838485) (lf 12013838485)) (node (lf 794717) (lf 9150566955237920948296) (lf 794717) (lf 794717)) (node (lf 3195179) (lf 7674737329858134196246) (lf 3195179) (lf 3195179))) (node (node (lf 8043618172539944263818) (lf 1080992562758418538) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575599) (lf 1035927981396901942) (lf 12953575599) (lf 12953575599)) (node (lf 15772442787) (lf 9150666053121420951658) (lf 15772442787) (lf 15772442787)) (node (lf 3391845) (lf 122056797306916) (lf 3391845) (lf 3391845))) (node (node (lf 2617548835) (lf 1008911876090232856) (lf 2617548835) (lf 2617548835)) (node (lf 15503794375) (lf 8486340043499488362550) (lf 15503794375) (lf 15503794375)) (node (lf 62129856897103) (lf 7674593206973476683784) (lf 62129856897103) (lf 62129856897103)) (lf 105562444922904))) (node (node (node (lf 13221666949) (lf 837769595577647158) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 8043681221830785957916) (lf 3288719403) (lf 3288719403)) (node (lf 1728707) (lf 9150620990736868098106) (lf 1728707) (lf 1728707)) (node (lf 3318163) (lf 828750302298767380) (lf 3318163) (lf 3318163))) (node (node (lf 10403111059) (lf 119856096297044) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091751) (lf 1116994970222805032) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321435) (lf 1008926169741606996) (lf 15101321435) (lf 15101321435)) (node (lf 3178813) (lf 91269800181786) (lf 3178813) (lf 3178813))) (node (node (lf 121506840682645) (lf 1053928081825431576) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691389105) (lf 981890283426496576) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808136231) (lf 936856482887630916) (lf 61029808136231) (lf 61029808136231)) (node (lf 3285391) (lf 130853024677926) (lf 3285391) (lf 3285391))) (node (node (lf 1315073083908046852) (lf 1008926169741606936) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 936859236700815496) (lf 1008906378532257846) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129722499121) (lf 7674737322161552801800) (lf 62129722499121) (lf 62129722499121)) (lf 94568470110236))) (node (node (node (lf 79791760605864921497911300) (lf 1116992772475125814) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040583343) (lf 8855419025868775440412) (lf 16040583343) (lf 16040583343)) (node (lf 14967005383) (lf 1053947873035190336) (lf 14967005383) (lf 14967005383)) (node (lf 3326223) (lf 108861583835156) (lf 3326223) (lf 3326223))) (node (node (lf 84022336846697872777953286) (lf 1080983766665396314) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638710399003) (lf 1080973869248479272) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332555735073) (lf 1080990361923141716) (lf 53332555735073) (lf 53332555735073)) (node (lf 3342663) (lf 91270202834976) (lf 3342663) (lf 3342663))) (node (node (lf 6375596055) (lf 100067101294616) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 123156845822036) (lf 14161584323) (lf 14161584323)) (node (lf 109412288176133265261609034) (lf 5682272789415183171592) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424633) (lf 130853695766576) (lf 3424633) (lf 3424633))) (node (node (lf 88859811120682653817520134) (lf 94568469299228) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124504285802479684) (lf 8486529194683838267446) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 974947) (lf 81373255860236) (lf 974947) (lf 974947)) (lf 1116978478555529244)))) (node (node (node (node (lf 1138821) (lf 136348770959400) (lf 1138821) (lf 1138821)) (node (lf 102816082665643) (lf 1053936881274535964) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714439) (lf 8265042167208377647162) (lf 16040714439) (lf 16040714439)) (node (lf 2039929) (lf 91268860657676) (lf 2039929) (lf 2039929))) (node (node (lf 81605370723245044590002182) (lf 1008911878707740736) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691405347) (lf 11543412776) (lf 3691405347) (lf 3691405347)) (node (lf 122610245066907) (lf 981894675970031688) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244321) (lf 8191102048734865047574) (lf 3244321) (lf 3244321))) (node (node (lf 50031738740763) (lf 1117018059967332359) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362575901) (lf 1117018059967332392) (lf 4362575901) (lf 4362575901)) (node (lf 6913024067) (lf 9150621011627589025888) (lf 6913024067) (lf 6913024067)) (node (lf 3211615) (lf 91270471270436) (lf 3211615) (lf 3211615))) (node (node (lf 53330676293657) (lf 1116992771199516696) (lf 53330676293657) (lf 53330676293657)) (node (lf 109964384813188) (lf 1053968768185483366) (lf 109964384813188) (lf 109964384813188)) (node (lf 893029) (lf 828750301493461000) (lf 893029) (lf 893029)) (node (lf 126452897726475) (lf 114362363281476) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 2483101701) (lf 125355869429860) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125925) (lf 8633913981795782049820) (lf 130303739125925) (lf 130303739125925)) (node (lf 131955422773448) (lf 9150566947541339553850) (lf 131955422773448) (lf 131955422773448)) (node (lf 1941725) (lf 828744804740546580) (lf 1941725) (lf 1941725))) (node (node (lf 5435957257) (lf 981894679258415176) (lf 5435957257) (lf 5435957257)) (node (lf 101167016476820) (lf 1053942375476805672) (lf 101167016476820) (lf 101167016476820)) (node (lf 761885) (lf 8855446071655795523656) (lf 761885) (lf 761885)) (node (lf 3211569) (lf 114359276273686) (lf 3211569) (lf 3211569))) (node (node (lf 18143888236565) (lf 1117024658312331376) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325087) (lf 864793394579767354) (lf 12819325087) (lf 12819325087)) (node (lf 13134604257418382426148) (lf 101165808132128) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3539301) (lf 96768163708966) (lf 3539301) (lf 3539301))) (node (node (lf 11476967587) (lf 1116998268757737496) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 864791189650931766) (lf 1646665) (lf 1646665)) (node (lf 16175194347) (lf 7231916385199915925512) (lf 16175194347) (lf 16175194347)) (lf 9328820248))) (node (node (node (lf 188423) (lf 100064886947894) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 8633977032190565351452) (lf 3154468903) (lf 3154468903)) (node (lf 51132995625029) (lf 900825484228100160) (lf 51132995625029) (lf 51132995625029)) (node (lf 3547567) (lf 7453205263087864905748) (lf 3547567) (lf 3547567))) (node (node (lf 7748434236364146507923) (lf 126452897726548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 1008911876090232872) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101321375) (lf 1080983764853276756) (lf 15101321375) (lf 15101321375)) (node (lf 3375425) (lf 107762474844186) (lf 3375425) (lf 3375425))) (node (node (lf 990879889489084564) (lf 100059182333976) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115624272048) (lf 1053947877464555584) (lf 106115624272048) (lf 106115624272048)) (node (lf 131407143526599) (lf 7231754255613330292744) (lf 131407143526599) (lf 131407143526599)) (node (lf 3441009) (lf 7674737340853250474026) (lf 3441009) (lf 3441009))) (node (node (lf 11611185285) (lf 1026943867054456856) (lf 11611185285) (lf 11611185285)) (node (lf 981897982089117834) (lf 1080963973643927606) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657386792527724592) (lf 111059801817096) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 837755301926486044))) (node (node (node (lf 13422895238) (lf 1008908580172857402) (lf 13422895238) (lf 13422895238)) (node (lf 62126769446953) (lf 8634085118581622439964) (lf 62126769446953) (lf 62126769446953)) (node (lf 2040033) (lf 8855419045659984740416) (lf 2040033) (lf 2040033)) (node (lf 3227927) (lf 5903651740395191353366) (lf 3227927) (lf 3227927))) (node (node (lf 100615985488019) (lf 1026943869671735392) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638576050203) (lf 125351037141032) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457250336) (lf 1117024657037197396) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391821) (lf 855785095008075808) (lf 3391821) (lf 3391821))) (node (node (lf 12819112095) (lf 11543412760) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 131952938975316) (lf 15235342531) (lf 15235342531)) (node (lf 131407546245323) (lf 828744803935240200) (lf 131407546245323) (lf 131407546245323)) (node (lf 3539321) (lf 13154844740) (lf 3539321) (lf 3539321))) (node (node (lf 1035927981061849222) (lf 900805692213231644) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 8634112154473037873206) (lf 1695823) (lf 1695823)) (node (lf 1007699) (lf 7453160222693544607756) (lf 1007699) (lf 1007699)) (lf 102263909990440)))) (node (node (node (node (lf 1204359) (lf 105564659515399) (lf 1204359) (lf 1204359)) (node (lf 129205167038635) (lf 7084369465202851627036) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750412361) (lf 8855337977568157040698) (lf 53331750412361) (lf 53331750412361)) (node (lf 25233924212) (lf 936849886958714892) (lf 25233924212) (lf 25233924212))) (node (node (lf 1302663) (lf 1026926277485690944) (lf 1302663) (lf 1302663)) (node (lf 1466515) (lf 126455380754472) (lf 1466515) (lf 1466515)) (node (lf 990912328639266970) (lf 1053952271081701448) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211559) (lf 891813891356016662) (lf 3211559) (lf 3211559))) (node (node (lf 102815008792731) (lf 1053968763756265483) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356211743) (lf 1117024657037197352) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504023779) (lf 8855473108646722584676) (lf 15504023779) (lf 15504023779)) (node (lf 3375457) (lf 96768029491236) (lf 3375457) (lf 3375457))) (node (node (lf 123705863954589) (lf 1008908577555300376) (lf 123705863954589) (lf 123705863954589)) (node (lf 125357748953220) (lf 1117021361992040554) (lf 125357748953220) (lf 125357748953220)) (node (lf 16175177957) (lf 87970057289736) (lf 16175177957) (lf 16175177957)) (node (lf 9060024344) (lf 8191291226307494019142) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 9463472261) (lf 128654404280426) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 864776895999770652) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 8855446063959214129210) (lf 1728595) (lf 1728595)) (node (lf 1949886) (lf 6125012668180596998164) (lf 1949886) (lf 1949886))) (node (node (lf 1543675923) (lf 1026930672914726923) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 900822184887795752) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160135155868) (lf 8855464086054305038408) (lf 123160135155868) (lf 123160135155868)) (node (lf 3424567) (lf 828750302701420570) (lf 3424567) (lf 3424567))) (node (node (lf 85837127663781805736280084) (lf 837755296490422296) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581121) (lf 1008908582655885370) (lf 1581121) (lf 1581121)) (node (lf 125909316706469) (lf 1071944680097038368) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457383) (lf 7674728331454972461094) (lf 3457383) (lf 3457383))) (node (node (lf 12013854883) (lf 1035937872303685656) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 8633941017687197483062) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943847) (lf 855785093397463048) (lf 16040943847) (lf 16040943847)) (lf 125353386082328))) (node (node (node (lf 1237127) (lf 1026920779927552054) (lf 1237127) (lf 1237127)) (node (lf 11879702695) (lf 1008892084881096732) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726246480931749908) (lf 8486403099391829803072) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3260681) (lf 7674593213570546450452) (lf 3260681) (lf 3260681))) (node (node (lf 46730922074117) (lf 131950455947348) (lf 46730922074117) (lf 46730922074117)) (node (lf 855785096552431766) (lf 1080969471201902632) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1827035) (lf 1053965465221333076) (lf 1827035) (lf 1827035)) (node (lf 3506497) (lf 6125057710773940551712) (lf 3506497) (lf 3506497))) (node (node (lf 2214846491) (lf 5637472280) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 981894681473007688) (lf 1597507) (lf 1597507)) (node (lf 130857387704518) (lf 76974940848136) (lf 130857387704518) (lf 130857387704518)) (node (lf 3539313) (lf 7305766433879904206896) (lf 3539313) (lf 3539313))) (node (node (lf 1026915284114751620) (lf 1117015860944044056) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634058124478159274122) (lf 8634058111277509328950) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057660081) (lf 5534689831825006821388) (lf 132507057660081) (lf 132507057660081)) (lf 981870489734168604))) (node (node (node (lf 352267) (lf 1026922976333217803) (lf 352267) (lf 352267)) (node (lf 11216124826914795094032) (lf 8634103132980131954716) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1794139) (lf 8634085138372831739968) (lf 1794139) (lf 1794139)) (node (lf 3408153) (lf 7674539171474529533974) (lf 3408153) (lf 3408153))) (node (node (lf 18143619768341) (lf 1080987064931844192) (lf 18143619768341) (lf 18143619768341)) (node (lf 94905178124558541550600218) (lf 1008926169741606952) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101321425) (lf 8634103167064992415834) (lf 15101321425) (lf 15101321425)) (node (lf 3342675) (lf 7305793446681575456800) (lf 3342675) (lf 3342675))) (node (node (lf 14966579355) (lf 128654404042776) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 1035947772606201946) (lf 1613893) (lf 1613893)) (node (lf 131407411765419) (lf 7674521149379438624776) (lf 131407411765419) (lf 131407411765419)) (node (lf 3391869) (lf 13557497930) (lf 3391869) (lf 3391869))) (node (node (lf 22542605918217) (lf 1026906483658653724) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 9150639002936354357302) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 6272586616372495335436) (lf 679987) (lf 679987)) (lf 9060384808)))) (node (node (node (node (lf 1335435) (lf 109962706608200) (lf 1335435) (lf 1335435)) (node (lf 8633859947400709554314) (lf 8412535038512355262492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7584096337) (lf 1026922976333430842) (lf 7584096337) (lf 7584096337)) (node (lf 1007675) (lf 107761535320076) (lf 1007675) (lf 1007675))) (node (node (lf 1695903) (lf 1080969472745799744) (lf 1695903) (lf 1695903)) (node (lf 12550824099) (lf 837769590141796392) (lf 12550824099) (lf 12550824099)) (node (lf 6241869909) (lf 8412697192288196706376) (lf 6241869909) (lf 6241869909)) (node (lf 3424553) (lf 7453367393773962166294) (lf 3424553) (lf 3424553))) (node (node (lf 120409073885339) (lf 1080990363735162982) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405471) (lf 100067101540406) (lf 106115691405471) (lf 106115691405471)) (node (lf 15772475619) (lf 9150666049822886068324) (lf 15772475619) (lf 15772475619)) (node (lf 3490145) (lf 107763145932836) (lf 3490145) (lf 3490145))) (node (node (lf 123156108132508) (lf 1116994970222805016) (lf 123156108132508) (lf 123156108132508)) (node (lf 12027736546106338197510) (lf 837769591886659638) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 90169080578056) (lf 1957999) (lf 1957999)) (node (lf 100064886702104) (lf 130855440597066) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 10000375941) (lf 131952939196528) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693907596) (lf 8633941003393546321948) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107586627) (lf 8855464078357723643962) (lf 6107586627) (lf 6107586627)) (node (lf 3187075) (lf 7305604288900155785236) (lf 3187075) (lf 3187075))) (node (node (lf 10134659219) (lf 1080973870792310856) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 1026922976333217832) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12913153249393756454942) (lf 9150620998433449492552) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440955) (lf 7674566195271317061658) (lf 3440955) (lf 3440955))) (node (node (lf 86322065875085) (lf 981870486713761816) (lf 86322065875085) (lf 86322065875085)) (node (lf 1441187619047702560) (lf 1080966176693944378) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 125909249589412) (lf 11812118576) (lf 125909249589412) (lf 125909249589412)) (node (lf 3441003) (lf 7674755353052736733222) (lf 3441003) (lf 3441003))) (node (node (lf 8338730055520019054755) (lf 123151745450008) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512009) (lf 8412616117599299239990) (lf 13490512009) (lf 13490512009)) (node (lf 16040911023) (lf 7453367386077380771848) (lf 16040911023) (lf 16040911023)) (lf 131950455947288))) (node (node (node (lf 22541666164741) (lf 1053942377691824182) (lf 22541666164741) (lf 22541666164741)) (node (lf 12819226795) (lf 1080949679992766492) (lf 12819226795) (lf 12819226795)) (node (lf 1728663) (lf 981890277923520576) (lf 1728663) (lf 1728663)) (node (lf 3211535) (lf 7453367392674450538516) (lf 3211535) (lf 3211535))) (node (node (lf 85771907383428) (lf 1008926172358901850) (lf 85771907383428) (lf 85771907383428)) (node (lf 16711688377) (lf 1008916274136809512) (lf 16711688377) (lf 16711688377)) (node (lf 1827023) (lf 1053967664244621396) (lf 1827023) (lf 1827023)) (node (lf 3211591) (lf 6494001599448057430048) (lf 3211591) (lf 3211591))) (node (node (lf 2080595991) (lf 126450682626072) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 1053952275511066696) (lf 5033746499) (lf 5033746499)) (node (lf 1071983720075411622) (lf 828743704423596040) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3506547) (lf 108863462883376) (lf 3506547) (lf 3506547))) (node (node (lf 56628003282983) (lf 1117019159478976536) (lf 56628003282983) (lf 56628003282983)) (node (lf 5033730061) (lf 8486511180285328752694) (lf 5033730061) (lf 5033730061)) (node (lf 132507124760752) (lf 7231790286609372577804) (lf 132507124760752) (lf 132507124760752)) (lf 1035913683047514123))) (node (node (node (lf 1400971) (lf 1080966174210916410) (lf 1400971) (lf 1400971)) (node (lf 132504104607917) (lf 9150620974244193681436) (lf 132504104607917) (lf 132504104607917)) (node (lf 50033349713947) (lf 8634103152771341254720) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244315) (lf 828750302432985110) (lf 3244315) (lf 3244315))) (node (node (lf 1261025489527685140) (lf 1035953265466703883) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 105015911211163) (lf 1026943867054456872) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709890896033) (lf 9150621008329054142554) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473749) (lf 7674737335355692335136) (lf 3473749) (lf 3473749))) (node (node (lf 1318945) (lf 900819985864507416) (lf 1318945) (lf 1318945)) (node (lf 6778593349) (lf 1026943871886327904) (lf 6778593349) (lf 6778593349)) (node (lf 1062978719843958954) (lf 5903651732698609958920) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3506557) (lf 7674737351848366751806) (lf 3506557) (lf 3506557))) (node (node (lf 1333088032240467976) (lf 1116978477548240924) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7449862223) (lf 8043645209526441345082) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 7453178237092054122508) (lf 1728691) (lf 1728691)) (lf 125353386082344))))))
set_option maxRecDepth 524288 in
private def p32175 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2842299c6050a6514b6302852c8a5f181429747418ed21d7239ac7690e691ade3b486b68d3f1da434f47298ed21ca2390c7790ebd1bbe3bc86ee8d031de434046438ec2190a32ec7710cb91b6e3b887448db31b6c36c46c58db61b12351c6db0d451a2636d86888cf71b6c33d471f8e421c7a386c7210e191c0639087008de71c8437946ed8e421bb2343c7210d0d1cee3a987408e6f1d4c39b46f18ea61bc2375c7530dd51cae3a9872a8d931e0c36447318f061cea366c7830e61110e36684428e8f1b343a447158d9a1c52388c7470e211b1e3b986c68c931dcc32446418ee61902349c7730d2518b63c0862c8eeb1dfc316475f8eee18b23acc7750c591bde3be862c8deb1dec31645f98ebe17e2364c7590bf1110e37b84428d8f1bd422143118d8e0c42324c6c90621002e324800a8c87190c00546418c82002a821c05920853fce03f8ff29fdf01fc7f74ff180fe3fc21e7c081079d023603d808c83d701640f543d181020f421eac08107a907ce02c81f283df01640f741ed80b207b20f8c05903e1089603f8224843b01fc10e421f80fe087a110c07f04413efe03f8fbe844701fc1114fc380fe3f0a1d6c05b075903d602b80f480df0154037408980f602227d9c07d1f65049603e8124824701f4091412980fa04a2035c03d00d53e9e02c8fa682db05b434cc0570d3141862928028a0bf00fc045502b815a40aa045c07b0115393e02b816d01e9382e7058131025e378a705ce0b0266393a82ec4fd0c61416e0d381c6a0b3111424c47138b2a08fa365c7130d9519f63b8867ca0af06b40eb4fc180fe3f02036c055007601b2331c03700d1023e331808ea0ab00ec0344405880a028a829c6dd0ca140ce3ab86db0db20d121e9c08107a50f5e04083d6a05f058403a902e800f0adc003502f81760adc81946558caa1aa2333c667011d197632e808ea05340a40f2475b8ef21d6c2fc469b809a07dc01780628cb303ec05581f90492001a073c337050d001e02680e70e261a6c0f18007000640ba073c04d0cb219cc073467f8cde19fa345c00b011e1a2c32046ab8e261aaa828c0bf20751b9e36686e68cbf197c047466984b6176206cc02d009a02ac09780650cd20362827d047068941361c48fcaa04b06b4812501f80b2407a105c0770415412e0fe86a10ed51af63bc86bca0930aa412046a780f608cc35350478ece1b4a822c1c10561410e12b81ea8c27184c31687650ef21dda350c7530d4118563018439093e1852326c64d0e01407e12b901e8e0f1de438346cf84de0cf235dc6bb0f061b3a3b3c7690ecd1996332808ea083034415646fb8ef21bea81fc19b06a5408e81183548cd319a43b98652a07b101c051503b80ae05e416480f48d4b1dc435250398d1e19563b08654a05701440fc902aa067013c047903301d940de3c186baa06b14040d1503180723f4a815c02d00c5196e3b9865a8d5b1ab413b4fc58bf218b47e287588dcb17e481587248d4f010404446958ee61a9a323c19b06a918fe34a869b0c7e191c32886e520611986330808ea06340c403346e1811e0e7433087610dc1039e031800101cd19be3b0866ea06719bc3b086608d63191c3585031800a0e72811c07b028a408a335c7710cd540961318059058e07aa36ec7710db91a2e3b9865e832302c40c8808f204a1a2a093c07d024d191604786610c8a19bc0744699817e03d2338c6710e8e1a62817c0e700c619ac3b88650a05b0644346c0d90d1a1dcc334502b8f061d62813c07f204d1cf63bc873ca0531a6c04786470cc9409e12f8220825701f4063812a8d5b023c35690258ee21972811c03f0111408602c8263203f06b40f5475180b2098c0d681ec8c97192c3a8501d80fa04aa35cc5b10c6d193e32786b8837306dc0dc860083b3076415e461588aa1c0430a864d8c9a1db280dc4a9031213aa367c6cf067d40663048610a02f043409b4ffb9ff61aea80ac2910559401631684ed200a1dda809c71f0c9a1b5c19f5011836200a2807c1af0082075a806c33f057e402e36786b38f061aca804c4e9200f1bec802c7790e31400e1d583748ebb1d742fc50018d061bf63b486fc8cf3193433c4fff8e1a1c843614ffd8df21c163c187049ff71e0c3b14ff9860a0c1c14f821e9fef3fd4300427d84fa028a7fac023004a14a27f9c1bd04c2087a7f8c25f04393fbe12e821e9fdb18442748feb8ece1da438d4fe9802200941c74fe7860a0c247f2c07f035e097c10f4fe386420c127e8c36b1fa13f86040840906d60f5a7efc7470ce13f7614982aa9fb7025404d8028836718b439487690ef506c60d881b30c010f0e20880a280d30154034406b80aa0f0c0354fd9817e037a7ebc40508653f56143809d03413f4e02a806c9fa3020420483ce89ff13fc3184fcf888e11242ff8fcb05553f36316833d0eee1de43684fcb83aa07340144fc9894218741e585891f8f120431687051f8b1e0c3ba4fc38ae23f0613082209f7f06d410e4fbd8c3a16241e5856a9f77180c309852f1f731d94393c7790e4d3ede30e84a10796121a7dac49d09053ece06681249f6317ec2ad855704ca07aa30bc6030c2d3ebe301860b0c293eb67d6830b061e28c27d6ca41061a301a7d5c30f16a13ea630f828d062a0c2c1794fa7836a09740f94fa58b1a129c1f34fa383c207f2308c6030c21) (ReplayFast.packedGroup 6 0x1afa868c5190af124760cd8350922f12cc479c11f0925238e7f5861091a31c043b6861091371bf422a48338eca18423c7c7190e361bec3b384550bd218421f4c41f0b1a0fa2342c51d0a3600a217bc4a921a104e62f3861080e304e4479807111c6131c17b870b0e7620cc342891d0c6a43742cf878f122d20ce09c88f300e2238c3efc4b10c6101c603881390ef223ca038c071123a187417b870b0e761c1409c88f30b3e1e3c48b858d094220cc25a87df11a2181c3ac830f061a439444d483385ee1c2c39d8071123a167c3c7891721ba18c23c7c07900ee16142b5407185ee1c2c39d90eb00e113d613d80a280e343b4419813911e6134426982f70e161cec342878f00e213d42ee863704b2028a876c2f70e161cec31a90eb80ee167c2d78fbd122d3b3624f8ecca1d316d42d980a2a1bf16d405150478c220fae823833e832f065c05142f787d604e447982f7106718c42cc8832a1971d9c7d746858b06432a1f5c68507d5434e13385c08d0b12ac46843eb827223cc17b83eb11c642dc09c88f3098e434c3428634a1b3164c31850d38c6a103447fc5c110f7099c31c47bd8b0618c2342c56f0c610fae03a807921a50bde03a8079093612c486c413985ee189c87483eb0d861c3434287df0c5201cc343807502711a1603a8079096643621f5c87b11fe0bdc31483eb00ea01dc2c68589123a245c41985190b5e18dc2bd8313042e1a1209cc13903121ef243dc58f05ed1d0e10b857a85ef0fac17b82f9893618c217bc3eb0c620bdc1f5807500f20be43a186f30e1a21ec86cc8e321a73b34468487b80f201cc25987df061e434c1f4889b10662474209868984fe178217cc2f9122e0fac03c80770ada436c28288ff1066074429e42f785f2245c30d807500f201dc87490df21b218b43ba87590d121c34398856b0ada167c2f98637090e0bdc471889b096621ea874c3eb0c61439e28c853c90f743443ef42f987d60be431842f780ea01dc18982f7064221ea342c2f710f50be61f5807500f201cc17c87df0966439c46888e3123a3b342d7870b0de20fa420985d885f30be444d90d10d0a1bc41f5807900e6434c1f4891d082616bc2ec42f985f2439643d832121c9439e03a8079096623444718ecd21a61bc438550e59066438e10b90e185260c0a17cc3eb00ea01e403982f9061a20cc3ef84b311a2238c766870b0de2434c1f4891d082616bc2f1c27f0bb90be630f807500ee437c17b82f90626178c31b86f70b5e1bc4869891ca1bf1b1431690d98c0e23421f5c07900e6160c25390d9123a432c2cb874311fe1bcc1f5838311a1436686c90dea1a701e403990d2a1bf437c47f859b1065437e2c190db122e43762ca8832a1b701e403b90c8a1b3129c2c1807900e61d0c37990d2a1af0a4c19086390c6e0c0c13084110b81435630887670e7d434e20f83e8a1a301d4039830f031604e2867c709219b1d9c30850cb80f201dc2cb859111fe245c864c5090ad9414e20685c09d9b10e42434e9b8086022a73cce7902be3a6a73cce791cea059c7664e7982ca05840b48e789d37058c0b08e9a873b0e748298066a18f147c2bc50c5896a0552861c4d52183111424850bf82e6031c09150bd891e3eca85dc04903ae009c1ca50b982e603d285bc4450962131424850b5818205ac09d8122a0e3164c83850b38246049c0668490a1630a0c050842ea15f010c04650ad88c618e2830c52720c142ae2a78600a15316342e550a78a521802852c07b02a50f161e2806ea1470dbc1b68600a1430da41c74149829218c284fc4030759427611b808ca1371d043848480a13316cc31a509785220aaa84ac65107e61972849c4cd0c714246805833ca11f00fc046508d8b7218d2845c57f0fc14226006808aa10f146429d50858b22420e2d7857ca103175c318507f84b618da83ec17b066908ce0208232a0f71664120431f863e028a83cc25902f61012119c23301190f0e0bd83c2a0ef037c06182aaa0eb147c2bf435986b20e6a839c36907250f0e13383c2a0e314642bf5039a072064a3b0c76100c51aa6354866f01d141be382871709d141b61518600a0d708e431850698296022a832c65d0cce19443739064a0cf06c40eb506580ce00141cd468d8d1a064a33fc0e90cfe044a831c293061140be047871109810bc61788fc4a053103c1b183ac8193032407a4fb5866a099c31a477d85921df234cc1790d313eae36c862c9f4b10ac2f040c981920ab23c1c70509011e0627184748eff18b436c833e86d30da41b386008efb40ec06483090ef70cd41338779899a18d23bbc03900d11dce3ba871f09d11dc637987748ed30df422947618ca6196c0424145807e0514045475f808202323aec051205118fe029863e81b3094481740b98172036232cc1590cb1019e026806680c701340314065809a01922b5c61b0ad515b630d856c8ad3186c2b445678c36159a242c61d0909120630e84808a63181429841e380a2078a106c0770419044e03a8112873b014c1ce408580e602121cdc05307350e7e029839e83cf01440f341e580a20792076c04f01d903a602780e881d7013c0754753883e3e9222cc60708b1115e303845688ab181c22a42f38c3e0bca243c61d090d120e30e84828e9318747da42f98c3e0be217bc61f05ed0bd630f82f488a7181c22947459f56)) (q (ReplayFast.packedGroup 6 0x1fc3ed482f89721e3c27547e59026182c30f86031bf220b441284a50c221d943b686fb0e0e1c7c3f7817f069213ac27884b90fca20ec41787208fcb1294040807b00fa054c24a87e490771fbc040807b0c5e051c2598e27105220ec21c8fb708a60b9c70d482f8b0618c40a38e270b1220ea3f7c07b00fa05440a684b30fcb03446b388288fb7163c2c4882f20e220ea3e5c07b00fe1fbc13483470fca1f6c423861f10ae162c6c187cb061a3774256884e9bbb180c3908ddb8e9a172c3f0c59f0c6d1f6e3f787e50126007c0f5834d068e09a44978d830c16187c3018ddb0b0616543ed830d095e184a3edc60b0c3e020403d807d0fb61f8430885090eca1dac393864b0a5a173c1f083e51c36380c1738de89bb7182c040807b00fe09040e082a90c221d9439388790fb6162c297916d0a0a422a497c07b00fe211e2cd91788fcb024c00f81eb069a0d1c765807b00fe218c3f288470b364122423cecb068e0d343f2807b00fe2434154884704811f9603d807d029a1f9443ccddb1bba0bbc73748479d960d3430f807b00fa160c317859502a2249c3f28509061a12bc423872b0a5a0e0c46c48478c061bda3f7c07b00fe08fc11d85830c5e16542cd81c10c3e180c73887ef0bce182c42b87cb0a5e0c3425781b28fdf187c30887650e4e211c8b687ef0fb5211e30f87e10fdf0c3476247cf85be1fa4423860b1066205473a915d05be1fa44238d830f9e182c049807b00fe007c03e872703d61fbc308876b0d42192c70581c110f208fc1348347069a07f46ee8e6f056e24bc09781331bd53b2e03d807f04fe460243cc5830b2a166c43e916d10f1382e6c187cf010201ec03f823b048209a41a3834d04fe160c2ca8ddb1cde220443e8e0b0aca172a73ac8151cea360e6c182a900f601fc03e814d02a60d3475cc62f047d37e603d807d1d7137de2588df69bd337a46fa82b71bf139be03d807d1cde377242dc60b0c12216a762c4af1c05390e3058e038c06184a6fbc08100fa131c24a4ddb80fe37dc6ed81310266390a6edcdf700f601fc6ed812f1c053ae625a819b02a139de2758e73897218e2713c081001e01fc00f91729baf0f2c2b3492f9c4e375c0988e288fd345740488885125e39cc3f4810d11d639dc25888fb11ba39d43e1819f01aa062472a4e77910a45744978e730fd204348b088ea9ceb007400780de9ce739cc738807b00fe01f43178843047e0d34154814c9ce7360c4214d6788721152497cd670fd2219c04a809300f601fc00f807d03d6210c6c18e710c5e12d48bb823f11f624bc2188347083e3b2c76282b71ced39c603d807d0552054a6c1c07b00fe01f411d8241069a360631781509acf0c34433828d1086360c4218867012601ec007807f003e01f43e18e7504760d3403481eb101e359c7598d8101f639ca6b3c2b71ace07dc7384e758126007c0f58313025a219c03d807d055239d41a68e6fa30e0adc7138e6f026a37a273ac09106a6424c0cf4d8380f6003c03f807d05ea1afc39487c31b0608fc11d85830b3616540e0891522da24aa6c1c347069a39d40348eb901f6360a8c3c07b00fa3acc71b81351be9461637b864b0b91460e2ca8630a303166411f517f8e761b0275ac6f71c731cac2964df780f601fc03e8df71d6a04d471c517d8e7615a28bdc23f01260a1a8bcc1d1048145de317807b00fe09fc11f5175810201f48aa51658c160a348b25083810201fc8415173a0e215fc0eb91718bfa0ac28b7c83b0b0a20fa8b6c5090a5d45ae8b5858b0b0e249a8b5c9090b0a2432724c33d0da638ee3b386169bbb01ec03e8ddd1c75381630591649bbb377472481331c0945a635e86b49c7738ec75c5167846a0a0a8b2c2bf0c22458e327876ea2c3020403e8445092d457e3268454a2bb007404880f49137226c37a515ba1ee114a8acc6030c221d948abc7270e4217b42974e3b9c7604d46fc4ddd825e04c46ee5155888a135c24c515384ba06d40f65151835a410c12b81d705020a0c2cb834b052218c415682d3028e3f628a7c25722854536577837f15b5452e3ac903705e545260dd81bd0c01451e30081bd06114516383871909d5199603b82470cc9450e0d681eca0b707dc82d4e1b87b20f9470d514182ea0bfc091513f82e2028a89ec255044e44ee0d7821ca273009406f51378b16443289ac5091f7544ce29991319f721842479c44511e544be2848530a25b0124839512ba242028c03e8308a2530e0c1be88b49bbf0f6c1ec8ddea24f172c2aac64b0ed5153e283850d17d1103e1e785808587103c31a42bb857617ac161436f88c20dbc31a854f075907ce2aa81f2a24b096419a51238e3e1dd2890c07f04be028a88fc26303d544762598152a23702342cc8430a233032c80e4645809e191232ac6550415445e0d5820aa22b1484300510188124402889c46d071d44461a881470c61443e514830f17f94436283852ea2171b343925109888a124a883c0c10245441616e82d2a2071644318510186d60eb287fc7290e7d0e5e2cb85e0871b0e3400a8396a1fb1bdc32585cea1f70d941c750f98bfa150287bc7010ee943d624e84eaa1b7161c86d50f3823e418a878c6fb0e4e14b42f98452a1df074415850ed85260ac2875c6f70e7615b21b3c5fb0a7a14ec0248367071d0abe14882aea1cb085c18450dd8dfa) (ReplayFast.packedGroup 6 0x359c07c8e84a367468404b81a3234946be04b81a3235e003402d80550036372c1d8838f1b8946c602a8d64873b12942754009a00e1162001c00900060e728d7c05b00ae0ed475580fb1e0146b627791ad08e21ea28d6c41b0f65357e02b80551abd3ac675887f681c70394071868a9ed30ed41db8f68a3570b7c30c519b8b3618c2796c2dd23153c3602d805900aa3694783cf0d03f63cb247ec85503c223f2758c8cf03c22132723c0fb1add38be42988f103c21fea6b7c79723361e726afce2f1c8e357c02b805501ee35ba723c0571c5e01546c74e2f9c8e03ec07e8e2e9c8f391c07c8e7e9b2b365407d8f069b2b015c7584d7980ae01546bc8d9501ee358a8d4c1f51b69469e259811f029d469602a8d96a34703ec07e8e34a34322c43d4818f110d38c607d80fd1c61467602d80590b621572277c61908e20b7c277519b83c21eea277c09b233613bc8ce91a1085a1ea402d801b001a465c7cc83b3071e3e3a8d0c055031e22c4030919fa33237428cec09b110e1e94030842d232f01546e844ef812e068c04d80551e0a10cc8cb84ef110e46743d25197a33e1eca277cf0509de1c8c36c9196a33f0154458919d80c2365a8cbc05900aa365c773919703f20d0c2ea87caa337025c0d187970ff61fc40c78f052333026c216519780b201545eccbd91b2d46561908352a32712cc3184ef180b2015c195829905b13a5e02d805700aa3a5c6dc80fb1de13c460fc81f71e2146462cd81d1231f43e4155518b80b2015c14882d4a2f3166c2a1508f83ee3742806c05b00b2348628b855a8dc7016402b832505ad195e32b86e3076a0e6c00280648ebb09243ae4cfd8c7e07920b0c15f02c24032644d00b067d2f6677681f91dcd249e1b283ce923f123c80e491b837207aa473c44706e61802440c047072919fe0af80bb025e03dc33f487f831e218e1f586168d83182430590930ef2099c3608863188a2eac2de8333110221fc05148638c161824849877904ce0cac19788628d83182c84986c10616239c31586290c1217a42f3908f0e7e1bf4236876917860c9462d48e7979e0c9463446c1a1261de413386090c161b048c5833311ce247c48d8d210b72028a473d0930c1618243bc86c123160ccc849877904ce16f42db8925124e028a360cc890d821de42cf860b0c06239c8bc8bd891cf180c3608c890ef2167c30488e70b7a45e467e48e78c061b0464487790b3e463c8bc88e6a31f424c64483330d82424c3bc82670c06167c051917911c943ee0a890c501824072644c6c105c6424c18984cd0bd6179430184b12212041c17a86c50c5a162426687790c12182c87d8c891246462e5f885b717e9322664285b7191143ee84984b1099a44240ba8337231e1dea360d09306261334304860b0bd6179c313849b231611dc884810705ea1b0439d90fb231f11142668779216e1034236918f08d624641b585b707a1463e3bc9093059e18048c6c40d0ae60dcc1e8518b894212ac66751898a3e17ac2f490c70af60f2410284811ffe0bca8c3c1971c4d45e62f285e7079616248bbc6f70e76159a8b9c73b0e15218e5f8886310c216f4051508f8ef213342cf908f22e6248c5f885b71bae2fd28b9d08f0ef2167c64285b71bae3222847c7790b3e424c87d8325190a31bc2db90b7211e322287dc7790b3e2fc45ec85b7216e2fd4847c3c90acd422e02c81ed003e028a841c7650e4e14b283ac5b10c6924062c78900a0930e047bdc5090a59389e25a850292470c9431c4919888a1244880846a92030dfc29644518be61144298485b8c5e0544847814e90af145c29d46f38de61cb2407c53d0a76012487d4771894e1dc43a9480b8b4214342b3480987120e2c0144807810201fc83a48039c4e024c00f81eb0f8e3b2c3de880310c6202c762891e90071f1c76587bd010201ec03f880f10ae201c83885950afe200c11f82410afa14142c582690382167c2e58e750a5d201e4038095012620242e085a11ef5215e42d87c71d961ef404a8093010201fc42b8f4b1eee18443b287271202170448c85651ef52406040807b00fe41c42ca857f12020904282858b038214ba42bc093003e07ac3e38ecb0f7a0254040807f1d8a248c2e090712092162c42b49238126007c0f58ec512463dea824c923010201ec03f90710b2a215c11f824104d207042e591371ceb1ca43a74923810201fc2cf85a11cea217a407c093003e07ac3de892310ce203c762c1e11e6539d62ca857c922b24bc48a487d8c3620ec43e4e718c0612a430947c78f8e2052737c53d0bfa0aaa3e3c7c71086389e3de86189c3710742e44e0b8a0e18147e24df18b8218d26f6c08100fa12cc24a4deb9bd637c41ec8dec9bd70f6c1ef8ea09bd3007c0f54ddd883e1dca6c1d12309d5213e25c88478b3e18ea41dc591210520b61c1852c8bf317e4414c70108a520962cb863090271d947d747ef8e421fa63b286168fcb147c2db85808f9f167c3e5c3130c6d1f1e3de8813104a1f2c3e384ad061a182c30f860310751f2e3058df9105a1f2c21c884f096620a23e5c4a5010201ec30887650eda1bec38f87ef08a605fc27883e507b238523ded15d05be1fa43e787cb10261f943e388470f7a209418684ad0c16187c701484f810201f421b8439092e20a2423c7c7061a182c30f8603093620ee30987db8102))) (q (q (ReplayFast.packedGroup 6 0x10b42eb867501f2001c1d98f1b016e0ebc27184f71dfa02ac14280ec8ceb175c0038f1b0cea03dc1d780551a9a104c34d46759e36001c33a83af00aa39b2355c3811b8919d633a846f0f8119d678d85d7016e001c3d686170eca1bec35583b107e21a9427180550f6213146e181670ce91aae30b876b0dd60ee41be87ac8d4b127c21c84528d3701546e88f851b2d1a5e0d3875c84ef066c13b41e58d2e0792332d12309e119160ac80b10c89082e10586ab0cc903b60ac80b701da19bc3478193026a387a142c4e302b202ac006828501da19bc3478193025a022a076c0ed1f211a5623e867e8d1b0d14278871f0dad0a1604d8dcd1ed210b2076c16701d1001e02d8f73075e175c07680071f0a0a1434680f90f0a1a541a48dfd09f203e402d805900963cf47cc8f5f1f360924057902b02ce425234ac68d00b6016479e8f991ebe3e0412480af03f23722346c05b00ae3aaa339c34921250a16339834d075e016c7c2828507233e1c1db8f98850b026400d800d1a960a142cd83908ce70d3413bd05d1bf9001e00382768cab0034046427780b63c02003c277083603b41db80070bae03f4055802d075e195405b81590d19195602d8057003600341c78e9c84ef09dc02d8f98849f3c8c318400784ee03b42eb80fd0156025c02d805900ae005c006812d026a04bc34a8f3b1d4e388476881590112048c17180070d4e08a47908f4f0d36069c1278654800f005c04b812305c6015c02d8ea700b23cec7ae8673205607e400386511efe1a948a091171e9d1a562eb812d01da0edc09a805b075e422477d8e1c8ce7016c00b824904a2093c7ab91411e9109de1d7809b04ee10b220bc1f71e2509de13b83af09f6356213bc0ed0bae03f406890c50f26016c2eb8277026a388a13bc12d211103b602d80550bae0ebc02b8db91aea02dc0768d9301ee0564074866f0d1e09dc20b8dc709f61a5405386728d2b13ec271805500b6015c6ba815901ee064c09a86739ab2354220bc4e300aa016c02b8d7502b202dc07b80e90cde1a3c00680b3032604b409a808b1aa109de02a805b00ae35d42eb8db901da364c0ac80b701ee03a4337868f075e46646e380b30836064c09681351aa202cc02a805b00ae35d40ac80b701ee03a433986b11fbe01646d2804b001a022420b8dab04ee08a421184191b621e34124808e882f02cc02a805b00ae35d40ac80b701ee03a4337868f0cda1a5402c8da5012e005c03b824f03561914105841705c6064c091812f1b0909de006808900b2016c02a8da50d9608a46cd8db103ea092405882768d9700341168088863701dc0d5864081db016c02a80571aea02dc7518dfd066e015402d80571aea0d246de816500b236941a68db104920adc07686730d960c6a751c501075e3bec7514f378ed61842751c05b00aa372c6a6cdc5076237422ebc5d700aa35346dd4d59813635642174d7780b601642ad4d7380ae01546b983b11aed38261d78e089a9b3c6c2eb8d4d00aa359402a8dc509720ebc78e82a90a7e3822732c05700aa35ea2ebc05b00b23cdc79e85d71cca3a8c7b4c4fb0c613a8e04d8e65075e10b2732c5d71ed20edc79b805b1ee239941548f2103ee3a8a031c0fb2072018a791c4b508e93a8e02b805b1d4e1e5c07d8eff0c6213f475145d79ed20edc79b83af00b6015c7558f991f0a3c0407d809900b61e5c0fc81f71ebe3c8c2eb91669f0b14048cc4f699e363cdc02d8f868e2b1dac30b467581d212fc38a86749e6f0ed41d98d4d07f63c6c1d7809b00b2015c0258f8f1d4a3ce4216842f02ce140427d8efd01f61e1400090811eb535a602b805502ba059c6b44f358c9a185a78ec05b00ae17ec2354f1b875e3bea77bc5ff08d53a8e04b8147033d000605681f90492197432286510002018a6e6c09b1a9610ba6e4c165000d1abe34986ae9ab300348cf808c8ebb07d43ae4d4d9a9a01546ac8dc909ee374a6e4cd591b920ebc6e683b100aa3bec6e24dbf87b636fa6e6cd59232d35566e683df1aa93826894837f119937266ac805500b635342668dc89b2b127c6b34d599a9a38248d98d5907660edc1bb805b1b2a13dc7cd4d9580b6016402b8017001a36547cb8f3b1d4e13e406f8eff055204b405580fb02b23a8c7904d599a9a3e1427b83af00b6006c0068d59071e3da47b64d599c1235348d98f8509ee13e477b8d5901560ebc02d805900ae005c00680df055204b477d8f1d076a3a7479a8f8d1e353c76055805900ae3a8479b8f1d1f1b05647514ef7875e016c00d800d071e3bdc1da8ef89f0b0ebc7c88efb803600341c74ea3a0721a6a6acc3af003600341c7805b00ae3a8c1da8f851d3a13e46ac4ea39d463e3475084f901f63be2751c4f70a023a8c07d8efaa33f16643184e6d9b8a0ec48cf4e099c120ebc04d91b1076a39ac73684f7085946e630891b78d921d8a8dac3af233146ce27184ef09c60ebc23a51af8a12161c29751ad8a2e14f28d4d1a91b513af6283852c9ccf18cc7be4e0980b6399a6fec097034536567b883b31ed935fe6bf8ebd026638226bfc135025e37f26acc0fb1ded35361d784ef08e9352e00d800d0b2e0e426a4cd4b1ab635240988d589a97352c6a681331afd352e09a812f1a9513be8d584ef012e015c8d681a308e246bc45891a1114e0e7425287190df646cc6ca84d7115a) (ReplayFast.packedGroup 6 0x1c2c866873b1b994a4628b853ea51f0e9c2ab528d9ce6120a93ac6eb24ea489a945c59723594a262cb8542a4e312ac938528789721202931c43907960df420d928708a52c7621c8b1d16520df420d83cb24c64a1e1f386f10dfd4a1630588d0a50712e491b48d191a21a92940c58916d949fe21c8748a4fb49746798fb71a2549ee0468152a4f310e47db52778026009c1c7527586560a6487b86371d4211a4300527386fa3142938c4a70942331a937c5e922b5497e92f8fe70a7949b628b8600a4d7129c64852698b122e0a925c51d0a36492a933c4d711e549965b6858516dd498e3528453094a2f4a930c61d0c3633328dbd1b720312f2e30586091795497e2fe851d24214976679843919b51ea600387a89fe7127c7f9525b80fa007c90852598a7218c292bc3d323d3102c8f44717893a13a438b8484a4ab015402d809b08620f1a929d245060a49460b7814ea49f0954141524d80fa01fc183524ba49200a408d9210a4930a7c1508028a14b01f48525117834605427fcc30700fe3fe27f0cfe107a6445c235524786420d42922c1a3029d490e30e861b1a01490630e861b17ad48fe12a821e9ff30c847fc8307247b098431b46eb85320cac37582d8a477167c39e8fbca4730c0c7508600a46f0c8431c52358eb21c147db4ddd894e377290ec589243948ce5bd858516f148c65cb8585173148be2c48b96a3bf14ec8ef8542a45b16145c2522b85320cac1825229840a489e14c832b060547b630e91eca44b1c84911c6d106894886304860b17dd487e1b883d4a43b16345ca521b972a162c5c4521981ea11aa7a4c4a91e91485e25084a719e548563b39018a427063c03081048dd71bac181521186120c1412f821ea41f106c274520d8b0e2d2a905c4af094e29ca34bc0b10d2d48162539204a413129c2578a38a40f12bc4fa5205895e29aa665c4a11995480e2cb85d8a4032d9424e8b668bc716642f151ffa3fe12742518a56a3ff331c2548a54a3fb167c13485dca263161c8988f7aa3ef127c8fb51fb870247e67bd882990521cb2531c4ad14c547de1c18ff2a3eb07ac2af51f38b1e0e0c8ad51f18702114a531c49f094a298a8f7c049072547b621c915aa3d70e0c87851e9881a18d28f3c2052191471e8e3872ca3cb129450e51e38d9a1d8a8f0c5070c123eea334c6690bc1477e2fe8fe6a2b7181c8ad51dd8e0619ec08251778b3e45da8edc60d0c0a184a8ecc6350b3e159a8ebc041011139962598e64a3ab09a420985e0a3a7163c5c451d1895612bc2538a56a39f010404551cd895e298251bc4af146d472e0c5877ea39309a411e51c78e0211628e2c3730a51470e189863aa38310041e851bf870603b28dec3830b1e03b287bc32b0c713e1e2c48f86881343dc22c436b86d610241e851bb887243428dac61b0a12161c8d9c1b30a5d46c630d85090b0e45da8ccc18b030e273a7aecf5d1475465e0c58946a283238c275512f8e7e1ca47bd5123862a0faa461c0071185221e00388869177001c45d5117813e03d2887c255044943ee2c587eea1d7111c014504fa09e1842864c5872191439e398874aa1ab104c2e450d18c36143430491b8a17b115c85cc7010e5941a6206826120d142561b983650a754226382810d1d9941a6112802707ad417630490d51015416e16980c782e6031c0925049865607aa81cc5070b163ad2815c73d0e9a17227c3c50d1f0d405e01482a11ffb11243004ff388723b347fe84529fdf1124078846a9fd7161c63947178e0a1c5a7d5c0d50c290d067d583409f7f13c47cbcfeb0c2d3e3620985dc87d70fac7d74f878c3643aa7c2c6bd1f513e060c586649eff161468f4f71870244ca7aec18913513d5e00387d09e9f001c4534f238c0a3c8a7a4c18b026d3cf613085da9e77062c6464f238c36161c28490ea9e43349c2c58d1c920b24142c2858712152416482858b1249018e05580629e3712d487d4657815e195a6a8c5871aa10e4620983908ebb0c343ae45d78b2a175a18dc05106353c562c390489e2700bc82d40b981fa02e2736c4b31cd90b160db82c49e0f161c897480b8b0a202a0f9c26503e523ce25988f29df7031c85c4ed18b2e439a755c59321a119c60bb867090fb187c43e4ea782ee42f2751c03f20d13a862ba8ff29d3b09747df4e6d823e1252732c11f1b67124c2ff83089b3b36cc6ce81f91e2936ce0fa81f71b65388e20f84e89c43066c7134e1f88c2155a70ec1ad03d537362f3856c9b930c9431b4dc78e9a172a12bc25703e10b1616281ee9b8706b40f74dbd8b1614b26d5c5190b2614f26d2c5cf0aaa185a67ec0ad19f9364e2ff82d49b0b0a4c1824cfd800633f26b9c4d722113566887830b061a28da6a8c383225d35362c685890b1e346a1c8c3b50721089e18482271fcd352e1c18ce88d9700ac365491f9cea172a338c0cd123d03ae33880ea8f0b282c1c18a068ec306bc0eb475d8946405a291c52300511bae0da8fee8d9702943b044179e0e07e420b46b1818e40ea34dc19d03460a041438675896a467a2ebc21704790a162c7852c81db182428390830c21001e07685d7000e0ebc8da82848baf03b400383af0bae19d41d984fb00ae18c46e68ea48ceb03b473245d7875e001c07682859df6015c6b983b3076a3a82076c0070cea0ecc1da8f1b1f1e0ebc7c283af0136)) (q (ReplayFast.packedGroup 6 0x3ebc96b87630eda1dbc359871f0db213c42758343097602d414785f7057e0af4072847b0ada06ac105428f8c162d1428488210c0a0b8c0c78faf25ae1d943b6876f0eb61c7c36c828f09e213ac1a184bd097602d410583cb2191082e123820aa2db1bb45b850458b0e2db27dccfb922d93eee5c185090c2a41147dd52db8e4e1bec8b6904508a94b661708fdca5af1cfc3b38faf16e14b4638086a4a17342e478347838f061c92376d2d10dda4b5614f8b7ea5a34b443768b82897f023c38884bea5a3451c14986ed25a22d9a969c3a70ab9247e2c3826f123e45b2397c72f0e4e1b643a6833d0f9e172a968cff316e5451e222811f228d4b3e3949136a59b041c0a750e7a1ce4b02965c2dd0c3141160689044a593011482b52c7883e1992962c26f0b9545168a2927ea437486c2c2858717154b0e2529200a58314242b451478526451c90852bd8c3606cc7bd5033a066173a385c70b0679376e1898ddaa2fb1bdc284917ca57309bc5ca52ad8a1a18342d0926983c2152a929c6372497104431c43d7881a239c1eb52139d9a47ee8b98566a3cf0cb431b826121c146d68da84568ddb1bb4190829305be438441181af05551bb614f91e70dda499c5ba49a5a4ce33da376c6ed23ce499c5bc46eda3ce1bb49338b6492e3047c92946eda3ce0a4c23886ed094a0a7c91483831ef61cb4380871f134a47ec20d843709e213a40c784b9122e25c24d2c4a516ae047c259925301a21162376d1e7053e11c49148383094a3dec39686ed0e021c7c90991fb0836116421b84f109d20ee425c80fd122e2692909d26718a1479e14f847123ce2db49148b8907062d3c24e82931dd643c40e0867705622a644bb8b5f01a2484a8f3c29f08e2492c23b925716d20f2c1c68f8b06fe2d527f9c3cb07061a947f986ff020e1cec8f38308a4bf116c31a524b893a48a4925926316b5492e21c849d163948a62c491d2a36b1bfc3958f7aa0df18148da4eeb87061a9485c8532963b0e0c8fc483786ee477a413c26512350a7e933829e9033180c3f7470b8c961b52375c3c910150a7e14f8b83053e2d9c37582931dd620940a082b1053e046c957925b0e16237c92592b31f951c2e93482931dd6041c3858b8724f21c243b388191f5e08149138b228e1749a41498eeb020e4abc92d870a90470c8495c90e0853f0a7c375883720dd0a7e375829f104641ba14fc589163a0a4c92d92af104e492c3758597053e487e1b38600a0df0a4c775811b24b60a7c9564b1d8dd60a4c92d92af1dd6041c38592790e121d9c9388b1d053e21047788faf10212c7693c87090ece498c5b18faf103248a458e470ba4f21c2c39d83cb0b2e3fcc1bb853b0a0a492c2b38dcd09dd3bae2cb925e9c3f145c70f4dcd8b3e1d2625c86348dd70a4c3758ff90642438491e821f035e0ac409d828306a51bae3758b830dd62dcc1e586eb170a0a4c957925b051220ac5a48a93249609bc3a447e1888e3f2a3a4c601243e3d8a375c7e10526496c90e92710dd63fe4190810721c2081491e821f003206f40d782b102760d4c13486370b3e48dc30084b9086e37345b287490e163bac32585cb19d53bae384870b0ece1cec30885e70ad1373679a906e903310e46e646eb8fc248743758b95169e107c41e8a988dd71f8490e86eb10323baa93ec4370c013bae20f8b47107a2a4240cc6eb0fc2487440c841f168a2a3c41ec26f1b49206637587e124e20f2c21c841f209a12e487b8293255e496c41e88191636492c7d7864d20dd20f620f860f052620f414992af24b60b843cd924b1dd520f6307818f05c213c415680d10f1d1bae3f0829324b64abc41e924b0c1e1baa7b0d0cd0e1249e2375cf610dd6180423490f69ec30a4c1708eeb9f9e18023f0ceeb1ec23fe419091ab020e43846898cf324fa0814385873b0fc23ef27b0ceeb170e2e0c5b9925707962e141448b49152609bc238843516b210747b04eeb85263bac7fc832121c24af49278352a57b04ec15881cd257348f410f4eeb9dd625c4938921d16f6107c5a392b915213bae9388eeb257a46ac5cb52bfa55213a295ecb95083e25dc90e8b4f15324ae60c7826f09e21c74391864b0db24ade2e687cf06853bae90e8eeb1ff20c8408390e1040a46ac95b8ff9020e0f2c20f92830e2d4ade1e592b719de45cc93c52b78fc215aa775d2b7257a2d1492b83cb12de0a24547818f04de3bac95c81a3013e10c295ed21d24e24af44bd926308e225b295ed2b705264abc92d9271257a2d4c420818f083e492c27887190df641ba95ed21d24e2495c95e926308e22a3295ec471051210d493192b9257709bc5a152b98796107c7b052b7a4e22dbc5cc921d24c611c45b045558aaa173a837c601086e112422384551f960344158504d893a41bc240429f8526496c957924b0b2e0a7c8ef904d0a794ad620583d2a09b046c82652b3888e1802958c70509054abe06e81d505614ab6412859702820d9c15886010a363f2a955cf3900d636a2804c37d0836402435252a98e3e1d52953c41f08363262952c3130c714a8e1e58fb7090a17cc950c4b923b14a7e1bb915a87170e2c29f474b8d9a1d2a94ec1ad0ab53fe61908ff8a537102c1e852998a2e4a3a8efc5970a750a7e2cb925f23be0a7c1508808a52f16cc21385d8a52b155c949c26503d537361e58fb70e12) (q (ReplayFast.packedGroup 6 0x48842c692df17e94e060cb876926ff1334281537d89421bd29b3c4b126cd217e42f885d01454dce0238fe901bd411e0c3900090f721ec31a4769882611b45e0904717ea4dcc2c687790b3e17243a6874f0df61d9c30885e9179a12ac3b4504790be4dec3bc9093062613344c5885d20ea17449b590e9176e0cbc5d4830b08de2fdc823818725ae288a3a3c7470b554dee2038778a6f316fc31b45558aaa18429bbc26f1f994dd683a85b10d7241e42ed536f9f721ae25f7c047071d065e9b9819726ee288a0cbd37517ea13e431c863504ce4dbc5db83130b3e05fc42f885d032e16f45f79019208e1dac314864b0b9609bc557537789f218e49b78313176e0c3c0bf8862a6df13e49b78638a6eb13e40bf885f10ba18d431c909920ea099c189936b032e2edc511830f208e4dce2378bf6a08f48848235371895e1c829b7c19b14460c845d4885d10be4dac268898b033205fc31a840d09fa42cc24a8bd7179a4006251843901aa1154800875ca6db0d3c89fc25b227d4dae194832701454da6193863704b640fa9b3c4c70a054d960c584a909d54d8e2c4858d1a4d4d86121824104f2089201ec03d1fa54d7e74e855ea69701f403d934a85370a6c7fe535d862a0cf29adc4a10956317a6b6c0fd01ee35b2862c19b218949ae255926a839714740e5853ca6b305ac80e535782de05329aac44706e94d4e120824304f60892990c1d526414d462629108a69f16b42bd534d8956129c66d534b8122445a9a4d01d02a10d960408364a68f05ec1825345968a12945a4534381260a0297ac11d25e94d062228600a67f095412d857aa67b0274140533ba2320ac299cc1af04454cde14982aca66b0d246c2533382ea40721b2c36500514cc657681e119a94cbe05b80e8a65b097c112532b86e20f3a3f0d3251ffa1f82994c26303d94c9e14882d0a64b0a4430044d58966113408e84d509664bf424983d1023a3f6a991c11909254c662f093190bb54c867e5829d1e153c4614e86009e17036c1564dad86c60a726cccdad1b323c4478551bb851a180c8dd531f8a7a17f428d851d05624c7606d8028853b0a5414b802885370a6c14e531b88be1802868c60321a14c3622292fc9b5b4c346d65319880e10b214ec29d00514c5e00387f2a62b09940f6400180a20002989c18f2623129c20d84f0a61f0acc158829105c1498e2c49262a61b07ec0fa8da2a6170c5418583eaa61336ec7aa81f91e654c1e08a814ca60b112414e8600a60707441214f2b8bfe0b426d6cf2b1e2236b2980c047071e0a441b452ff81e611aa061c0c3018a180297ec4b309214bee6198ec515794be60d1814ca5ef1fec4298ec511e14bce20e92f2a5eb113424952f38b1a43f26d9c58d1c050c1e28c8595042e15ec979811f096636cc3198306a5e714642ca82170af615fc20683cf06ca0c7e0e88540863b0c7418f4e6d922e39b4978c44b07a14bbe1c092bca56310e424f92b0a5db142448052eb800e207a973c11f092d47b62848566a28f0c8418148d1852623427f9c38316cb12ac8f648d196ca451c97392ed11a23fcc590838325d54bb610592e716da142458f8faf0eca1c9c480846d16a94bae3059130a5d30b8415552e784164b96195909296cb0a4c5b252e186420d4c2e98636a5bf133483a4b65a5be2e5c96f8b6525c14b8e190909296cb082c4798b64a5c34b7c5b848f3898a23ca96fc46f041542e685c86a4a5634ac43ac52dd84164b5e25a8630a5ab12842558cd0822f0cbc08b8304865b0cb493fc5b50c6d49f68748634a4eb0cb491e8302a4b711ac1d38474a46b48e431e4fe1a56a3f828b9c56722e612128e9c61b094248d289ac6010a471484291512f823e0c1231dc4b90c75445638a852ea08b161c89a4fbb8792120226ac4d507a2125a376c383238e354223dc44722290a3e2c38b968417082c14792d4853f49f422a428f88f6082c14f8b69053e49d41498b89094a2c947d787650df61c1c9338b750872115406882b1051e3f9a23dc20b053e1bb45c6428f820e49e2105d04508f6082c9338b8316e6161c24f84391f762c8c195922b244e041c102828e9f7711ec1058b830b0e499c5b98293208a182c7dd428f851e1fa2822c20b16cd11ee10586ed170d082e23d820a9f7316c483a85db20f2176223dc29308f60c8491b863708b648e223dd2670dda0a7c7dc912f08f62de48e9904488f73ee4376912f21c208142c386370b3e0e0c23d50459b0a041c8708439208a07040d7821f04c218f425c927f0e121ca486685e70a5d44be933832b225e23465bc88d1165144be933832b0b0e44ba8b6c10724fd44be8978439208a070441047158e561c52897cb210c1644d40e092d891a3182c1c188d0a1bf18448f58764a08b0a4c25282b101a23fe68af86169f730a4c93386ed172e2d967f98b7c92df137c31a4823883e173a105c29f0526496c1058ff9064248dc08b863721c2137c4118019035e437c15881410b3a18c223dd12f2581082e933927122da499c82286ed04160cac9159227020e08145b68b65168a25bc0c7847b0c2d20867dc861684174114933820b1b0a4384083820516da2d945a28b1f12de063c7d7847b8eca1db439e828f0e3e432423d84ea851f1c1c39e8483109e4b02105d26724c24114171831316ca2db44108b45163e1424305896f031e) (ReplayFast.packedGroup 6 0x3e2423a81b513a614241e58f7b0f061c9425c873123b106d61d385b70b2a18dc9c0855f0b0206d413190491d393e269ce89cf26de275422289c7088e26fc1c18471136610d41c6841d1f12274c22d8f169f1315841e583d51f114ece1098308a763167c8c253af8c3e4eb61868e02a75716dc2ab42cd84c60b340f553a98b621ae483a8619275211842ae53a984c60b1c48d536fa6de25ca9d3c715235d4dbe3da81df0b324dba9d2d39d0b1e273a9d1d043203e4e8614a82aaa73f4e6c144539d92e64e6e2cd81d123594e662cd853c9c3f387c31a53978b1a4dd620e85cea68f0a441498985132e46a6185935c85370a6c014513f8b62165c9ba85d8a15f0c944918dc906a20d3c208c411227d3c5e2db86349e1f138431c4e838822102c86348f582ee4d1a357c5b70ab109d6222932a838f078447a41498292166c857416382c646a46cf416382c607e40fb8f1682c73c3c0fd8f2e82af057c0ab81631d0506a60fa8da8815b02b412381a9005e07ec13a86af038d4b0631a90790c6d00de01b808c8f07127c21c850907060a141e58782a497147c9604df58b5a431a0adc135025e37d2052c0a500cd02ce0ad80b30ccd3e7e92585c09f2b09841124ebb8c1a07842a44e3fa6d618e271bc607095a1c82703cf411f2a151c7cf4dfb9bf604cc0978e069bf737ec09a8eba9bc338fc6f04dd99c6e376271fce4d026238fa71bce3702623902761c13502663b0a6f4cde90145383e0fc8e0e83db06e40f64d9d879636729cad14904394e4e8a48ff0a72308ac1414e2d813e10ba6b6c28d05e935767168d6d1ab925165368945031e28f29c7c1b504ba07aa9c6c29105b6011415643ff87fe0fd42744e538b26394a18dc04f00a20b020f2c31b03c94e2e2cc823ca71312c42638492a70f09940f8538581aa11629c1c58b0c0a45642f385e523654a6e77d846a892f17ec249849706e64a6a8eac7030df61b6438c834523aa13c28eed1dd08b14e0631a84d7269f102c1e7530d87b2172297bc51f0ab14a9616d9014a2fb0c34390515f85b6425a136c5090e561cec136852ea267180c257830f0fdd40ae815856686cb01241b2510d89ae4c327ffcfff090542a63908d830da212e4952833ea05f18148be46658c3e0624186866499fb092467e4f678b1e347210cc219041e082a0b5c16b02453cb60dc81ee87ef01fc03d823b0fd50d7e1fb835f07350886110821d037a15e2716c0fd01f638b2729c5190af538d62d785da9c6716bc2bd4e2f8a3e1d0a6bcc0571af238bc72980fb1c6538be07c80fd1d051dc62c6877092e312cc4b84e23894e388a6b4c49d09521f5a47cd19f041523de20f886091eb0a3415e48f187663e3a476c4a52281237e02d8057111f111426b846a90df03e407b8d9690a712b470147fb815a02ac1a141df83be1fea415c0571c69077e0ef90a88f1b457c3084549851a0c5415e450b8b0e1c9c39e910d04db47fc0e082050479077e42988f10c1220cc42988f10a16003439e81df1056166413f88b10b3e16bc47a850d0b1215a42b38205079608f411f88df20d612cc04541df9056214c47886090c221dbc36c876b0e6e223c285878d00b2015c02a804b11da167c2d788f50a1a152c2a48e2f03be3bc4437830b05220b641898633067a0cfc13681f902fe374c6b483fb205d23b6285859910a623c4304860f0c221dbc36c888f00b2176c13488ed05c24bda476cef10c6e21bc189934e9163166413f85da90a7467428547b380b6016402b855b0bfa0b62285cf6700b6016428588f909de12e43a4cf1d0ab5142e7968853000e22c447b938111da162c3a4859f00b6015430586110ed6192c2e585c908260f1c1bb87b32266142c9c14f2d91ee4e0447687490b3e016402b8f2d052223e416a82db25ce223a9c1c269038207d4786450b91ee1d242cf858b0c1618443b5864b0b92172c3b2873d1ece1e341f8850b0b6e23d41ec91ec8a1709ac138860b0c221d8c35987650e4e162c899852d038607140fa85f50a16038c1605381a01a3d9e7b390a991f2001c23888b09ecf23dc47887490b3e1824308876b0c963d9c447826f21513d9e3a4809b01321704478860911ee18443b587370b3e1d9497a8e2f0a96141c47685930ec61acc42985f5057a17cc2f687070ece180c1898631093618e425c84d711be120c0838d8510de0b9c2c686f48e931d247b3938111e2182430887630d6637244298e2f0f960af4146886f064218da3a1c5950e854e0602c805b0ab93d9e02c805b0aba23dc447826f01320a1c7b388f08e9323e43a484ee9ecf016c02c8f671ebe151c797535186ee104c1e3534f86160cf297ac2db0dc54b9e2c5861704de449a7a4c30f1e91195e1f8865697af03dc5eb52c18b224d3a8f6c58723d9488625992e6a3ff161c9604a6394c647fa834c57720d13dee2c38f7aa2af12c49a84e2789664bd20e5c59b0395038e02780e282c3055c0b0477d82f21df25ebc159265d00c61db803100c9217e30f84a50c0e0c2c20447698c0a455a13cc2790145065e0cb876926ce2f5c9108ba9061a0c2c5118bb7165212d4713863109a6134478d885f046e0c9c1a95221832e1da49108a2324831334713522197ae0c3c9718bb697af4e045e6849b131611bc5fb81970ed24d9c5eb8439096a288c06a84550e0249043018fab0eea))))) (q (q (q (ReplayFast.packedGroup 6 0x7dc6ea4f279e8a3b7479384e51e493d1684793ff03ee3b9c2728f44a7ff365c2728dd2a11f423c7a153e981ba4fa29fec0dd21d94fee2d78636a7f30c540c383eaa0971844137904a8d13166434453f7853a0ac28b8d1710a7d4fd61c182848717145c1c553f38a3e0054009855f03d64e3c050840ea71b4e348af53f181ba0ac29f7c187067e1b64257862ca7db061c43153eb874e3482385c70b0b954546148915f05b64a941a7835105a201148a853e9839e43b29f3c32521254bfe27092fe91c7127482684e90bd2238a9f2cb99083e2e1a9f1c17720394f860c790f4a7bf166421753dd852e036c87753db8b4217229ecc59b0a814f5e2cf8e52a7ab046c184822d02994f4e2558452a7a3004406d927aa79f165410b857ea563181c95853cd81624f329abc17526ad078e15b81e2a0cb122c092404d809a41929e6c24d0cc14f2e28c8540a793165412153c7860a08929e2c5510c014f0e2ba8600a783131480e53bf84b640f29dec3b106b145268a48224a777428c1d64067815e019a9dcc4f908d530ae30d8c2aa6470aac80a8e69808a037a730c45d0c01379625993229857187430f8c2a9bbf377c7304de39bc639a41ef8de49bc70f941ec8de2a76f352c68c53b580920e52346c30f09521a327c0c30f1f014bde2d692f69e333c6479981f71b754eae12b938f2495383e18481750605355e7088e0f1aad4e9e1e28162a74b4e949d3818f031227b29d3cacf030e27d29d2c95b12a6062c498539d9cba35940fc8e5a8197032c091537185be313a9b7c3b507623712416c591107616bc41686350bb212e427b84eea6db0c2c497881ca3a716248e95347894e4b1a88ec07b00fa4472343c41f09e104de3ba8687026d47ee21c80d508a93fee7d78ffb1f511f5625784ab0fa945ae2c1880722d541ee03d807f20f50d061858340918f12ac25088c6922b0b6c19282d291f7418c44288fb093a1874048807b00fa228c0d1830b029a034446e86071b2a1c043ba87db0b1e2452389c07b00fe1c4a8d8c3cb0b1247ec24051818c0a46c22abc5fd0aad3bbe03d807f23013a5677780fb1d2938067b485e09bc301ec03e814d0122068c25a90a4826704cc7004d7f9afe37827c0c4a91f011b9e04980910f8e0cd2059c6e70165418e03f807d20c54c3628f93aaa5cf186c2c49370a4d349a451584a5145149a625484ad1839494e03f808120e1022e10b808b0481480e30d85851c053b2e26b86348de73b2c3e343ed8b1e0fb43798532a3b300c44e84443880210ba005c44300151b96372852ca393141c75a51738b0e4af284ac4df213142262c483cb094245ca717c2170436075a4e3c60d24d120b62c885af105a17624a0c597240620b696085da8e2b4e1c12b85da8db747a484a83d08b570b7c2d5417182e248da2d5c32124a618e42d5863686030c0475392388b574db4923426d8b424c3440542538a3e16dc2bd41b586160c547d4833d040a47220d5c31503f900c69ce89cf036a16dc4e985090b3e00c44df936f13aa256c0d593a505be269c13785cb0e9a1c9c41641b5836a25ca0f2c467272506d631a84b90c6e0c4c4df936f13aa4e744e7895b036a4e9430281e5134e09bc318849b03fa265c71789d30c363f341878941096647620fec61f06163f320f2c1fd006326fc0188985273a273c0d581b5274a18144eb82e11f5e18c43b2876b12e6126c12986370c6a0c8425c89970c3e1c8418689410966271c3c181e513a60f2486342538c964dbc4ea81b5274a4e744e7859f0b6e172c4e9826904d907f616f81aa8063256c9b789d503564e744e782db134e0b744eb89bf0062167c973403183fa06ac9ce89cf00620b6c4d382dd038225cc98781b5274a181412989d307eb0e0c7bd425385221ed40ef851f0af6085c86393411ffa4acc10a89970792271c014861f0616127c06e8759211225020fec1ab05ba1c544eb4031a73a273c4ad81ab274a0b7416d89d7134e20849b789d504de4e744e793a50a8a1c54299852f0bce18443b586a10c96080c0fe85cb0b9e02bc018825307ea194436d85aa835706ac30c89d6a15f126485f846aa093116c300481384c6246a0d5c1b50f6a077c0d589d30a3e16dc2bd90c710262614148860106e2425c80a8045035e3cde0618028902706d40d589d30b6e431c1e486350c6212e424489c71026079624d8707090210e44df41aba0924e744e781ab130a425c0e093a6835725cc4cb90af273a273c284861b0ac24dbc4ea81b5274a18142a28f370e563dec29781c1006a0aac15982950356269c3189361029600fc83b41ab851a182c18a86110eca1d8c3b786bd0eb61acc36c8fa91ada0d6c2a49347048e06ac05e826f03c93cde3058f36a15f4e744e785090c3606d430287b503be41244cb830d061625044d390af0c622614259860b051a26fc4e3838308721b947bd5049a73a273c28493a50fd21c9c2978f8983823f720dad39d139e26fc1c181b526de10d41c689d5136610747c741b5836a0e9c7c489d30a3e16dc82486369f1306d49ce89cf137e0e0c3178f7b0e4a1cc49da86350c7211ac7c48179004a148495982cf01e94ed625c84d723b31e0c4e35049874e0b36300855f037306e41664f898ac24e744e7859f0b7a47b41e883cb138e135c24841b5a73a273c4df8383274a17ec2238445138e) (ReplayFast.packedGroup 6 0xc22413c60520710e461c88dd111e23e622abc5fd0bfe156c413855684c315e42bf82612729372e12f914887230e449b78dcaa913106c20f8c16a90f16dc70f5485819a49eaa41c1e11b515206956874b8e96172a20cc5a308321722a3bc5a128ee172270dc58d1c3551fe28e81ad0a7951761998f0ea81f0cb431b85d90c6a0cbc20250ffa81e4dac31b4f6d9ef643fc8f64ec982f618d26ffcefd1d9e04bc731448d829a082c80e407984de2b6a039c07300f237fa205c48d08164caa70bceed1c2204c476443df9eea3db41ef8e169d8309bc5cc46e18c0a181c67143fd8aa218da14dd2b30535014e02983fd0dc11a0e18686829d5b1804225c44d089600a274fcbf9191a0c546264def9d4a3abc1f28df29bd717eca2e41579bd63a7c6f783e51d590386070815902ae059c7604f099e123c042a38ee6a8fb0a1c0508432904716344115249879a4922903c4a7240d51ee62d8a51031632ba293c61f1b65078e2ca8527042a15ea0b2c4f7086903ae0b282b701d6078a065c17505fa032aa3cc09f086551de1f1947587b2159a7c9c609226115967c98f4d0aca3e2a79bc05500723cdaa39d14d1edd51c625784ab1489473625591cc8cc305e407a4247829a0554259933280ef01dc12386608823248c19282db0821074e2cd81d303962022a37c4ab0706471c9fa4137861e04daa36c5fd0ab10a3e1478b8ca8d716343ac5469898e18e2a33c4b91f91519610a81bea2d30c4c3bf50c787924132805d00b067d382e2c58e0aa003062480050918c0a162c8be4e3b862a424475d4c8999123aea44dd45322d23aea3aec3ad08d51aee30291728d1f05dc09346838872187c44d467f862a1aeca29466f86c60b0c1d6464589724d921f5c1890eba38ec34141938b6e431a0b7c16f1e1d02c618a828d1f5e0fac70287650ede03dc0ae80b717ae1af436c866f1f5235b419e868f00ee091c097867f0162191425d8192a8c73a6c121546182de50120e9c1d30a75517e2fe85fb01e2033a7ffc58f187d074e34281d30a8512fe256810d08723ffc6b643f980ea11f41fc84bea39712a48e5545d819e148aa2dc61f1031516661c84a91465515e25384af14e15156143823aa8a70c546b654519caa513e4378e84a89b032c7fb8122a897273c2c389d2a893334c2c38cd69fd73fac63b542b831e061c515519797d6161c5fa49e1a32e276c2c389e0a32f162c2c289d894df465c63b8a6f030e274aa01c9d5135a062c4a44f3b9a2a3cec54253bd927628d40c78a48a71746342485353a2ae13140b58502a49f16bc76551498bfe4522161c4df0585103e2db840ea3f7147ca1551eb8b1e47aa8f8c49f23f502fe05f940283c709440f15087894a47c26f0c2df1bc116ae83185aa835307ec0d444d5804613527dccfb90d71403e1f893bc845308a4927422d845a403a357c51f0d5d029613f938a805700ac0524e338b2238ca6fac593210d05ce2c88df4825705cc0954db38c1236ca2fcc6070bf14a8e25092a2a3f316649a94b1d8b0e2c723bec58723f11ac6358877c89ab004426a4eeb8b1e3baa376c4ab0dd93ee68ce8fb8a47b0c9c91e5009894a40221f4c4a707d14b0e27192c2a4c7127c9314fc58b123f12808c045202141960bb80c102824192a23c26303e1465e8cb8189031e28fa8cbd19713550d0630f8340a1bf129c86f47738c061dca80dcf9720351dce21c877516ca1c343b98480a4df12947dfd26f1c0520de21b85fb106e114a19dc33b1f7d1a360c5868c8d0f129c34354458c963d1a47cc4b311f135ce26b8d730c721ac448c52258c0a09bc9125443a06e35b2a20c60d038d50fe18981c6a87b16c46e444db89b642627a3c58d1e8d50ee0c7839ca87307a40df52cd8c0e226a82dd22b05320cac82d5127a24e18426b3c4391ace120c06892cca3d712ac8f5543781aa1e32a1ac507138d4dde187937692030c3c37a41b38c0a141c2c781b3120150ce1858e029d2b131c31a4db79d2a36daa18c587169d50bea1680a309ba38faa16c4db2119136626c8de4a85716dc86385810b2a3a72a14c6050c0e324a13ac2750c010e4e0e8930e85a7011c1c941ed85a60b5413181eca84f165c29e542587063ce2743c58709562c726d1cee11d0e03ec6d1542385ba425aa10c26f1ea941068208454a2a30c948a8541fa506406aa0ec4110c711f8614887e0a837167c765500ba0160af2819c18b20654f2e2c993caa833187c146875aa82f1d3ca0ac735138d504e1c1837f1931483e253920ea823174c31852ef8b0e4bbaa07d36b1e1e43a2a06c4d11b8316f431a441186a20d3c2088636940728141858a029b5b016c6d644098c0e10226dfcdbf1b813a7e6f58e9e8027004c01180dea80f098c83e406382b2018a8a6d14d280e0df4570540b81ba036c2915409808e41caa03c383229945f630f917ca80b3ed431c5403a0a2500678780f4a36b303c0c78bfa8ee70f641ee8772a2ff054401f814ea1f301140208152834302440d050eb870646d2062c0c521d541b62b4917f05e53dc606081249dbf43e41584ed9a0da1862264c4c91bc93b5e2c58f709b13362476b8d8d03ee3b7a76bc1fb03ea362a6c4ced91b1207e476b485b8b32216a9ffc0230022075a847c6850a7d40be2ca821704813d1e20f85c89e8b0dcc1ea4f298b0e40ba6eacf471e52)) (q (ReplayFast.packedGroup 6 0x4e74002810317b1006609a800300ce016402a80990502058c00c800d03ae021404b805b206a13f492c83c6826b4bac033c005013204d400180970d36019c0b481e71caa07de02b8055289d079e15480b082d3016402a815f9dba365c0fb8ee680cf13bc002818f03be061c033859900b6015400d8017001a4b5c06f8f57085611cc1e38393072904d60338599000a000c00384ef00b201540428fa50bc213fc5ec818725ae1f42033c005000602c404c809700b20154143816300ce0aa49ce808502062f6413b819c8207015c02a80f701fa35ea06ccbd9026a355a042c005000613bc04b805900aa077c0d1818f17b1019e02c8055000602641438163000a02c427785830b361654154939d00ce242c137808480cf000c058805900aa026414381630552070400384ef01b209bc45f89250a12019c88a892c81b3015404c8003050e01649ce8005010b015c02a8db501f23a4a033c01b001a11cc44e4005800a11c43d4400581620b842778ef10f420c2c30f80050f6e1f0446f87b10f5a127c015c58f103100163d484710f82237c3d8879b072607442cd80d1235a1eec80c87650df636543d640038f2e4c5c236808509de036423c809703be068c0c7800308260014068802b09e21c6c3c787672032233a015c4a50fed001602a886f1ca9000e27781df031e025c0d180551b2e079c27781df031e025c0d18085000604b4003809b00b603e40b486910d261b7433e8653005600147288eff1df238341af813f1e063afc493815f0176040a002c0b1000e016c0338005005e092c72682a91db5092e1f8839a82d3077c04b81a309de063c04280f9016205a476e82a91ca905a6789816883cf4c5c02a805b06ee0f1a0b4c4ef0226077c0c780970346052602c8ee6822711b498b410388ee044a042c479100a4c5c2778085031e1c0a042c0d90c1218443b6867901fe040c0168003025a4c5c003809700b6015c02a801b001a05a481a8eaf078e02bc03386530cb60e540a480851be505a602b8e8481b32034238931680074c5c2778097002e00340ce847108da037c0ef87c50316000c3e088db009b035472a4003a62e11b40ef87c5095213bc0c5830f012e067423c80070096000c06c8609209e18443b2876d0ede1a0438f86d905ee4d94278833f07e602d41258169009a380c2e386ac81b31eec06a88ce80074c5c23681df0f8a12a4277818b061e005c00680df012e0674003805b00b2015c02a8e291ab6390472687f70f1e4d9427883fb015e036467e863f0006413c30581e681b3062c18786090c22218c3b280d90d023d22026c05b00aa34c40268d2888f3001c3f9847908e2203223cd19d00b2016c2ae800709de156c282900d08f222d43db846d1e3a23340ef86330972063c3d988ed0c16215223ccd790a56016402d855d0b3e13bc91089050ab611e43df846d1e3a235c0ef86330972063c3d988ed0c16218223cc6170eca1dac393864b08f135e60038d7711be3c7430b88ad097213343b681df23421c7c87a447980b6015429693510b91002e23c800a914f18242c285a1224d228630e937c913f166c96b489d872a4952449c1c121d922262c790de910f3e5c1ce42b78b1e4722058c2b701621eb2424c30b28a51e462c78e0281630adc30c80b10f811e2637f85071c711c0e23681de816302c444381de8163462c27782b70f3a182c7d787650df61e2406893370f420c2c05887028f130adc6ca88df0f611c0e2528fed0c221d9437d88df0f62187435283e31c050ade42484ef11121c0c3c882b72316213215bc78900ae015474b80591b460ebc7d7876d0ede1c7c36c889307f611b446f81df118a063c24e84bd1cfe363c27882b7015e227c1a148939f5e1db438f846d11be077c9f088c48f2322243c884ef0e06357c068884908da077c255878f28751fee149912e8f2312e438188891abe034402b884900b611b40ef84a508d610dc7fc47039112357c068805700aa3a5c02c8da310920ebc30c84ef11b6224c153888703be12940c78e7f1b1e227425c83fb02ce3c74300879100b2015c21b8d9308aa219438182b70db20d0c3fd889f849207e4026489d9abe0344a1d87190df6365444cc8df11d1224e444861909de026404b805700aa425c7ee8865066a220c446c3151b6d222604b81a3110f11b4424c84925d60ddc8c887f09093462c30c88c3000e212c30586110eca1bec7a786a511be22b23f8d1291c12229a3d2c0d11b291d26305912689df1d24277809900b201543f8828726111d263a4919d11311d263a4884909de462a3a4c4ef00b23b143f844ef910e11c423688a103be222479a88df111a1a941bb8439093a13bc44f888708e2228402d80570c2e1d943a484b90c6a3c7423585af23be17fc44e88930b0e4b6a3a4c76d0e3e1d9438386a50872127424083d909d117162c293da89df237c446874909de22846bc84cd03be127404c85c3050e016402b80550c2e1e9417088890eca1db414886fb0e3e0b646ca84eb09d218cc0688d5d01fa03dc2e28d7c9af3237c446888708da37f43d286171af222243b280d10df63652277c749110e11cc2774749910e1d2423888a0a443016c02c851f0b6e157a3a4d221113212e402d80590e9148866e686090c221dac325888708da3d1c0ef48f1823e23c48729249244123c62ff844b0436) (ReplayFast.packedGroup 6 0x3424d846d03be016c02b8055005a1e7446f860b0f5a1ec47d787650df61a941bb806507061efc3db883708d60f1c25c805388263fb2016c8df0136006c006802d079e11b40ef80b10936014c42688511f2e02ac25c8099000618d42cf863905ee3c7491b8439093618bc07480af06aa0aac068913d08aa18542bf86ff0bce217439d85891bad03a63178003246e0bdc31c8347015e0aa40a58243102102be00b8247056219540e090ef1dd62152055c4e909d623dc8ce88590c12040c30a40539f5e1db438f80530133126c001817f028e13ac25c82f70c720d2415640539f5e1dac39b860b00a6019446b919d1d62233c1ca859f0b5e152c28688d280cb1db438f876b0c96025a029cfaf0eda1c7c3b186b30ed6192c39b87650df6014c03288e1233a239404bce231b9a3d1a032c60b0936000c0f083610a96167c31b83130642071c43640539f5e1dac32587650e0e1bec3b1860b0c06000c30e8d9508721a940688053052648dc7f184b922d9014e35986fb093618bc04b8017203a053432a80530d92506414590ef070621d2029c3770a0a0d841c18053063e23f2029c05b00b246742af88570b3e3d1c485402d88da12dc006c05308da077c04b81691e3a067c11a800d005a4694032809900b201546bb8d6f1b51026602c805700aa062407b8d6b03c235dc3ee40658f9206243ce402d801a014c0b4805b00ae08d423681df075e00b404c80af0156139407e84e70f821e4c3d6879d00ca06047d786510eca1b7433586fb265e092c75440ab80a605a411a800d013211b404b819f00b202ac0748ee48157014c0b48235001a11b404b819f1e3a02aa074c05b00b2015c73d8ee302ce02dc07c80e91fbe195a04cc46d012e067c78e8099029202ae6bb81f71add02660168f1d00b6015c23681df075e016405580fd0f821e4c3ce80650952060430586511fda1b74335932f01320e6c74583c107f60d6474440999aee35ba006c05302d208d400b800d01be0bdc158846d012e067c0ef805900aa02641f5835f1cb239042728e5687d7356c6b184e51ac1026604c805900aa4e74318908122cd0d7e2368017001a037c04b819f1e3a016c02c8e551056156c72342f780b6015c77b42359e3a08d20b4c0530006005c00682f702d1079e04d801b0b2a0f420b4c4b900a611b409a88df03be025c0cf81690626079c3c987ad0f421e741f587b083cf18c42c181e706be1f9c46d888311d20fae18684be86bf35a43058faf06be1d8c47686b303121f343eb828d0c2a03dc15f41e78f922114426886510a203541f5416991be000c04c86370b3e18c41a9858304d25044141919b02d20fcc80d81e70f910fce6b487e711b6220c47486e101aa1a0a0f3c60b2036449c3f141698f821e743a487be826b025c00b88df024a04d4001405388da077c001805302fe05a40f38ef1246e213443284b9110d08d6001805900ae0b6c6c9932483cf05a4029817f08da077c00181e70c163ebc3b6871f046a4a0c476423580060c841f941e7800605fc46d84a50642237c0f3863911d24cd425c8107228905a6029846d03be05a446d841703cf000c252817f11be23a40f3834b0c7212e427587190df6365406882350565105e0b4846d03be236c252800300a605fc04d809700b6015400b800d0692237c31c88e9203a12e427587190df600646ca837701a218c40a9911b078d05a6001805302fe11b40b48349082e077c252863909723e5c2754417882e02c4426441783be3ebc3b6871f07e7237c31c88c5097243d20b4c00302fe077c02c80550dc605a44268faf0eda1c7c46f88c5093a13ac25c863906964c220b4c1df02d2079c11ac0030c6202641a582350c6e50441414169894a000c0bf805900aa3664159834b01a220bc31c4053816211b40ef8631082e014c3e087ad0c161e6c2cd88890f6d014e23680030c62160c0ef8097002e0fcc02988db094a237c474843902d2465480e814f01a221042ca859b125243ac4884169800618c404c8097002e0d1c31b9411050608ac11b90e12691014e23680030c620fcc05884170b06077c1d78faf0c161d8c35988df00a605a413483470c6e167ca08912711ad05a646280030136025c02a801b002e0d4c8ca8313203a21ac0a7828d038e0aa415e88cf24420f446ce88d280a7237c7d787630d661d9438386fb0c16000c3188583012e016c02c805700aa005c252842b06a64654189901d029e216c06882a91b2a11546c481690f1621b447284370bee10ec0c681850632071c23582bd1c0a014c31980fb224e07d46d0442b800618c42c18269068e18e431b84b90b3e50446b3912711c9105e432884d000618c404c8097002e237c4288417203a4b848ca93910109105e0a780d11e6a36521f9c0030132025c00b924706aa237c80e815110b608dc141439b80b2015c74784e51d190e5602d805900ae01546d48e9101f63c221b0c05900aa17cc2fa8455058203dc07c8d8a86330a340ee83190579092e807824b06c2114a1afc7d3275e21aa17bc0df254909de2c6881883cf016402a930882d3016c02c8055082e3c346d881f51b3504d61908d8481634bd400140858526451a033c50500b6016446f8f1d11d212e421c83cb2362167c703401991b61a9444c4005896e18c2001c01900aa026400180670502016405881630552))) (q (q (ReplayFast.packedGroup 6 0x11e41f5838303be0e6e1f98cbc83bf0e0c21c84ab0156460c1cd91f70d4a043437f86f90e561bc43828ebd03be0f9c2408a4d1956104c25c8e2088f302ac20b8c1088ef0e0c1f9443b80a6380a215c6310b2a2d5220bc38307f7304c1f9cebd07e34b4439643eba3062d6a11ac235073b460c5ab87e516b62d5405583830d4a1bfc3958ebd16b90e6e598839500a6209c5ae439586162d0a1b0d1ab18a90d7e2cf877886b33064609860911121334607434b8616209a17bc5710c6108d611a82f6863f16dc31b42f78c6215c431b42ed80a6305c6628cbd05da182416bc5070dc90a663048e02846b097c31885952729059e7c88f8b08fa3b3a081c383207102ae2c6858f196d014e0298103046a059c05586370c72131c47c90e11b0a122c8cf83008157189430d80ab046a31641898299195a014c081816711f2293c0c5833f0dae1c7c16b86450c690b5e029861b046a0a64656832b17820c4c081816709b602ac62c85f10bca189431985b1197639b4527818b20160784572429988de0a620b3c10302ce135c31c42998c3608d4081829905ae32ec2d88eca85af0a6430d82351986325c0558c590206179416b84b9098e32b417b8cb5219a209438d84b326ca293a17bc38303ed0b5e30d82351986325c02986230bde43dc5e08faf0eca1bec22a80d105ae32d414990ef16bd0b5e06880530c42224c8f04299820608d430d8c9705320b5c28b8053088a0a4c30042d7846a186c6618c970156316408180530c4632ec80c876d01321c7c06882d70972131c6569365073a293c0bf91a685af186c11a8cc3192e188c04c80d102060a640298445052643bc0b392348533186c66180530c4617943108625196a456404c825183820344876424b99360e0c65c42358206135c081924f02ce18e20fbc6210bda420c80c41e782d218020efc753197906060c589b282d3000c830416780a60cac081829302ce11140b48ecb1df64f0c1844169888a135c765846b0c0216e41b7416782063b2c30d8cc101563164189859f02cd015e9f4805682cf186c310862515ca09bc3854113a00e4d92081c1130c6a187430d8ca30206014a089c61d0156314430d8ca300a6167c2db85af194232940b3832b0225059e30e861b1946014c0b3821716ad059e30e861b194616bc65285b71942167c0558c5100a60c0c14c81128293134484641358b7618da089cbbd15ba18842f6826f0e96271a081cb570b2a085c3a1857d01d314949a740ab8006014c30d861d0642493405580e9098e134c2688ca30c6e16ec05140e98c3a03a40818ca70c36328c64e80ab0972014c19086230bca188431b93fb0b3e3294893861104d21db41a9871f02fe13aa081c0030b56014a074c4d7015502ce00185aa8163164471a40aba46e014a04dd1091df62462029c0030c3e026c5fd861d181a014c60784c70c363054434887b285d014e30f88690c3a303430d8c1501362fec05580b11832000c2c885af0c461794a1693fb0c6a0ca425c827d00a61772058c61f0c36305441680ab8c3e305c05586390c6e12e42cf80af1c4502ae30f80ab0c3e026c5fd8325173a305c30d8c150bda18d478b859f18263d1c3a79415156d02be9548f468157187426b8c0c8137187c605861f0156303c30d8c150c3a303405784b321b2026a057c61f132602ac19b91b5034a34d2055c61f0c36305430e8c0d0962460c598409b8c3e3044271861b182a440ca448435071a0e0c6a3405b9bca501202cd01309e1015e0018e65122e084c22540558c7218d4189859f05e617d42b4404ba6b20552016c61d1f8d006600180dd2639003628f859526be1602003cdbf1a9d000e00191ab000e203405887ed0c160034068802d0fed00360038113000e203498b83af0f2e003400181df0fee00641a380b10fda3ebc3b286fb0c161e1c04d8e73094a016c02c805700aa012c7f688ed01fa03dc6b58d751ae2092c1f882510165026e305802d8c2a00b200cc1df000e203400687970fee000c02c80571abe05fc1a582d70fda182c00c40998bca17bc3c6406783a2166c7374017895a4e0a006c01708da003200dc3cb20b9005e00387f70036001c00b8439005b237c3fc401783be1294058802d0c221d9437d8003002e0d540bf914109720bdc820402d8c161fb200bc8df094a02c430b87ed0f2e1fe43b2860b0c2a035437d870701a21f142298017097212041ec8fec802f000c00b8639246e0bdc1a482470caa43bc8f587fe8037001c406400da62e001e00688c3001a006c00380b11096182c7a78faf0eca1bec03381df01323d5c25a8631005a16542cd88bb0fe244c445a4099a3e222b485b84b10c62079c40f4067801a1e02016c00d25d5006e00687a8803323b425c82f70559003601687c108da077c46f88db11d200343f381352002220a006c02d11b6237c47484390f8211b40ef80b110ca003424d862f00b2015c02a80190dfe1be437d864b0e0a1acc38c80990036467449081e11b46026c30684b900cd026e001848109d20f2c49493fb0b5e0d1c7c64067800648dc31c943f1105006e0ef80971259006601687c108da077c46d88df11d202c4432800d093618bc04d805900ae015400c8d9506ee0e0c48888571242078400d8431125a107c6d380f91d19006e04d801b11be0f3c46d91df1bea019c494402d8162) (ReplayFast.packedGroup 6 0xdce60a8c1118160d8460642e9a83220ca0a1c003082103b62d084391016484c39f82e90e81020e05b8083191e302c64b8c9309420f2c07691810b3e0e6a076c0532852353464788a9192e32644528c93193603b46278509061a29141cd859f02860dca1cdcc99191e325c1e586350ef24ad421a8c91083e3e721b9c3cb193240ac8448413254e12e47108c908287000c4558c4f08222eec1e582eb2192432c39f40ed87961284185946b257a3c8c8c08705206e0de41c38209040e167c2d180ed0272474c24285f70972470c17a4139821e044434540ed884209cc87e4083816e50a40768143010604e46528cc106c30f2c1c1839a8273000ca1480b701da050c04183830956353409c88af194e328c95e8f7b06160c343938c51148e1d342088bbd0c16222464e82ed899a052209cd429016e03b40a1808309563534029836105da04e4186838306e60e761e5839b8f0637347b64373800622f46618a4f08222f043058889195a50340b29369014605dc71f4361895650a4029830b02731bdc37a872b0ece0e0c7bd93f50272330a176c43909562c7462c4083895635340298c9f196a32e421c808318aa0bb437a8fc90ece12e44918faf177d0bb665b8cb9000622e42088bbf0c163d8400188b908222efc305830d14960f2c21c810705d60594654841f209a184425c8765247618d20dcc59f1f790596001940d096a18c40cd917f1b024dac84e8352810732dc64f83cb087212ac029830b23a61bdc37a87751f92041c08686f10dfa1c7c25c8a4b02b232a46ca868707d203440bf80830299056600188b90c6a503431c8267085e461a0a4c0030c6a503431c859f04ce43548c34143895630546088c0d08722c72076cd4d02860e0c0a48ca701da32820a4c4ab087211dc58e8cba8287327c65a8cb9196e006c65940b7816e059423c8165029202dc0a1815906c210aa0b2c0b7071a05941c181b90a8e32920dcc165070612ac0a481430256041c21c86a50df21c1424184b90c6a18e42dc9333004a03343ae4165815605640a480b7020e50a464f8cb708fe12ac029875925622d9438284b91d9a18d41ec93b082b3052417681439e2e147c33881772232180205bc167029204ac1c680ab02ca06e46478c991926326c64a84a106e60c2c186842b148a12d40a08143027a10d4648841f1f1e3abc7358e251e0a0e1c05b80f7014e056481643738c1210ea0dcc1650156014c25581b907060e6c1b98ca1197e0fc49fa85e7111232ac25a93ad14990e6e1b986310b2a2d721b9c3831d7a1cac3b583f12032329a11ac4351f1d0796185915a8373059411a83ea82cb02ac6088c0b183246fc609414983720d640a4800d9e2e16dc0c9831f0fca00342ca81e482930524176837302ca11e41b0cc951932126ca148adb09e618620b2c1b902920d641b9849b05da02ac21b942906c20e0c0b28cbd0f12114a0b2d1ab0706126c176805302ca0e6a1b9c1b906b20dcc1ce439b99420d2c628437385ee497a176cc1109d2302a0a4c1670291077e8f587e882cf4c343578fd123f505260dc9429015605240b38c8f1926326c64a81df08560d6420b41df8c12128421d4167837202ac0a485fb086e0e34a1481df0c5e08d41c18ecf06b211f42bc8ca505da399c0b34359a656102c84642358956014c27f41df895606e40558149086e0e341f5838303be014c8ad41df895602aca1481df0c6216545ad8b6116ba0e0c11a8ece83bf0c2c62a8c5d237e315a0a4c38d1822302c6068c1918260e0c30483591112059c6078149265506e60dc862f06e6077c0dc849b28520e6c6058c99192a2b6c30c937109e71344029946b0d663aec16e8bba89a30c2c9b8439b815613441c184f307363292279c1df09a20e0c1c684f30a8f11bc21a84e5193913ce26884f3070602ac5b244f3887206e424d84d109d20e0c1c6816507923b3c17586a51e9a1be42bb870509df4a1c31a4165870602ac1c6816702ca13cc3528f8f0dfe107c3958ebd195513a61c180ab07f70fec60644d18372077c608942906c311fc24d8361196632dc029946b0d662b8430c8ebb05ba2efa23fc30b06c1077e0dc862f03be0dce28f85b7032618dc7e882cc83bf06e424d942900a602ac1b98c0b1926326c64a860903be313c23f8fd11c06325464c830d148a12d421a8c91083e3b547cc82eb05ce3d4c7c18577064a3e847d385471e8511fe64d8609191e126c0298e03082f141c3048c9900a60c3452284b5086a324420f8f9d1daa11fc17491b683bf182424d81de86e702ac24d838d2852014c2b483831d9e0dcc60684d119490dce27784390706105c08684e9093608d41b945698936014c60884ff997232dc6598db3196632dc65c830d149612d46548065203113be60b8cc5197a04343048a51111212d4657447d8706126c029847d181a13466538ca10c12209c444830d193a12d4523447d87063b3c7c5849b0872059c23e8359021a134411a84e9949a12d421a8cab09cb107c7c7423580a6141c75e8827046a1c92268c3830936014c1b98cbf149a315c25a830b0ee632aa1b9c49b00a63af41a5872b18ba1dac80c423580a60ba417386c91efa182430683251789077e0299432837308d47e891e9079e0dcc0ef86010b6e157c0dc863683bf077c2154479a356313a0efc1df23062d5a0efc0ab0792)) (q (ReplayFast.packedGroup 6 0xc2c1ca830d0c6228d41c1859518b23dec39287270e621d340a48c570dd642da088d429005a077c649811118aa32e465b88b902862efc305837319520196032861086e750a401681df1926044462a84ab015632dc65c802d0962131c45c8143177e182c0ef80530c22380c3b5830d0c96292c179c1490135044665b84ab0156014c18587210e321bdc325811119521a1c0c789b4822302ac65b8e950b3e04420efcc1105e6077c0168c0b23d61ccc55b84d706e64b2c5ce43738c6a41d42cf943518250bce0ef8c11182e302c2378c0f05e312ac1c1858b05d343c4142c7190e9a025a139c4ab070622242f385e910520a12112d1eb106508860bf936683bf304460c81df1815081e3048fec83cb08947ca825f0c6d05ce08691f121ba35b20b2ccc11e2e32f20acc10d288504e601981388223172c076c26f15c102de1028f8480ab014c87d402d805a46ac02a40a98382508a041c25f04420d649c94055805a0154a148083191e302c6498c4f0942163c0548c9701da10dc05b93a9192902de6058c4f07960c2c2c784a100a626c405b84cd1922063c37b87591f0e1dfc39d870505de4a8a076c30b28ce0f2c18584a1016f081c31a40a99816313c2d780b727f618d40bd80e9040a097c8a983350b5e18d49fd831302220c2c029914a810700b402a94290152020c076815918a20c2c6518383095645ca0acc3830b1e12ac029843906c2079462c40ed981a0d8460a40838706163c25585af0b2202dc9fd8635062605ec074820504be0cd41fd80830e4a1cb41f890370e02314418582f30bee114a041d3f50a0a020c2bc40a9993e304462a8439061602a483a80b709723f2465a40a9982231541858c9f087212ac65980a9196a143407694670c6903b61e585890616014c8bb40a9982231541858c9f0b5e4fec31a8313097203a41029153015217ac17986c30ef21c7c4da943b195102a62d7863509724fec0bd83130b22304462a830b0872014c076811101520bcc28286c30af21c347dd411185160b7423182d481d342140748e3281db0c4c6088c550616014c5df8335051a097c05485051c6502de35c85b10a3e05640b940a98e82426c35f83c905e60814842402d80aa02a401680b702ca16c483a86b91b920c9c0768111191e329c5de860b11124b7c64e4111800609cc455811084e7000c35c8327065216c483a8361117a10142f18b5e81db164428f81731d063f4407683ce82cb000c0b288af0221059605b942902ca09cc17488b116a90ba600188ab0b6643fa139c27306c2330a139c43909422c741c1858f00a632ec28386090dca22241468cad27ce2f020b2c0031076044684a90fe816f50a464f8c931972128421c80b7196a0f2c0888cb30b6241d46e484b9177e12048658708822310e465c850d0c1204442cf8dc905d22efa088c3cb0b12128402991b10ace12e439f89230e820a345df40ed804e47d205bc5af11622d6a016c0a900aa50a40168c9f191e329c1c18c510b1e12ac18580b722e6328a05bc38300a616bc3bc926f193900b605480552852014c25080b70b1e00b40768c971936313c1e5830b0eea1c340b28c9520ea12e424085e91c0503b60889075097203b43c18c5882230e0ca14811118ba31647c98c56840f167c8c0411186160e0c2c784a1073a014c8e48cba805b02dc2c784a101520154a1480530222326c627830b0c5a1b140b28c9520ea05cc35c924b09720f241898205005a17dc179416580a60c2c90a86f4822301542d781110a3e05cc35c81599fa20d641664111816e01542d7811118ba315c30488890ef2314a088c0ed0151043e00185910b5e1764058883b0c6a41e49fd40ed86160e0c2c78b64816f128405480552852014c6498cb918aa10e418580b7196a16241e591d31f9212e483a8cb30c1214341788f86816f32e41858439094216bc2c880b7196641d40b986b909720f2418984812312433a05bc4a10c1202dc2d78439094240643b286fb0e0e1a941ee84ee816f0c2c0298612815301546088c19181a302c21c8383015230547438c0a8153303460586a50e021db480c8faf18262e7428f817301070a4403bc3590c01015605b808328520dcc02a8077191e0e0c65184ab22e60c2c8d58c5080ef015405b8d4d06e6495ca1480a901da0d8464c8077189e22ac45483cb0942014c37b87590eea460439d864b0e0a1c7c2cf85a30b424a8c31b86351b923254083810d021e0c9c25c8a450902059421b84351922246c837841f104613b434b8f3e80ef0d8445288a907961284029946b0dee460479187050e62192c2cf85a304124a8c31a810f022212e4240843f0ef232443b88823070e09cc321807681db020c02a80a906c202dc1b984d10c3102a62508055016e35340418373071a014c64b83830872456c0018c97070622f492b830b061a316452782df1dd61a940e086ff05660aac39580dd0bfe17f475e829d200632ea02ac0b71a9a020c1b992572852324c65a80ed193e0f2c21c84a1196e22dc459805328d61bdc8e98fc9206e1cc4378864b021a043c08884b91016292c31a8cb30b3e01540ac85670412081c65485130ee212ec1f48823070a02a434540ed8006327c1e58cb71172014c1858c5505be050ca0e8bbf06520c9c0768cb307365034051439b996e10d4654841f1ee903b6286860d01d9) (q (ReplayFast.packedGroup 6 0x38fa23cc003227d11de00192c088a3000c4a0444d800637a213cc00304f110fe001903c8877000c874442b80064c7a20bc0032641104600187e0863b000c18e4409800649f214ec00305391016001880887f7000c89043f1800644aa1f5c00309e90f0e00183c284fb000c13e43e980063f2a1cec0031f9d028e00180a28053000c014427580063ec20b2c733138d01de39e873280b7016c62780771932324c64889b1031e2b6c20f858b04de173c3aa81378e3e1a1a03bc05b1926313ca1480771362291464c858b095e0c3c02987210da20dcc56d407788de01da088c2930656441203bc00300b600b425a8293022e18c464d8c4f193222ac5aa8595192e2b6c13788a7192a503493a80a280b7016c0b28c5b0222315202dc07702ca016c09b8cb714a226ec18780d500a6163ca098408826f09d42c5807702ca016c1c68435073a014ca14830f0e421d3409b89b312aa09bc411413780a650a4187802d030e035409b810722d236121cec1a5277a29241c1841f1df10e6e149832f865e23d431c427580ee059402d942904e90dce13780ab861e061c1a24077805a0594055837316c2000c14988c127d201dc6608361194a047c25984970612084c7564373805a0594055837305e22d621cac52525650dce03b926705e232b41b08c9c80ef000c9f490630526165410b90e511e2046c0b480770afd02ae65b8ca90156107c4da818f0d0e1c74391864b0db22b8413792b682cb11bc23a8165095650a41b98c5518b60e6c62e4373a1260c4ca14805306e6331465c8a53137a162c1c3c30f27dd0dce2559093062650a402983730b1e0e1c3608a51061e380a1c3c4ab07350dce0298a4b136a0c3c05593ee82cb0dcc25a839506e612d40b2942907d2126c1cd4373805a499c1b98387093e129464e438786e60e3421a8165070e0faa1cac38d086a0faa1c3d42907360fa20b2ccb9196e31540b28ca886e712ac3bc859f005a133487b926728520dcc1c3824b194e1a9437f863116c61cec2ca8cc3079647b21c3c58f070e504c652928517850dce01684cd21ee32e464f8bbf0c16185406882cf85c24cda13ac053196e31546548a4b03160c3c05592c682cb02ac20f883d15c101560c78686805b059402a802d09b6111426b924f1d9618e483a8373093246341b583d104ea11ac01282cf0cc10dce0ba8123089a51320e3c4c727124bc424a4165805a071c26b816485eb097c9fd42af8966440a0efc36b0931071e016844509ae3b2c8868de5231a4c94a024149800618e4199927c81db111484984c90ef5016e25684a51491015601684d700b632640768c91254e324c935805503be50a431a859f0c32162c02984d12309016e01684d7005a016c0b281c701da49ac0558383055e0bc44dd8a5101aa51bc22c85f302910abe4d98a4901aa51bc2848507055d059622286390652248c0b28634855f32ac78b8cac838f016c31c8329124618d4076926b03be00b4a148cb7195202ac20f89b50cca11145258165a5fa12cc713863101ea15bc1b5846a81db11bc02a4079a166125202dc05503be00b4a14805301da01e464c941318b602ac255830b08de32bc37a872900b6217c8ad80d108a20b740e082ae80b7135c2228c5b195e014c02d947b2151052637f872b09562c7475e816480f3015403c846f24d504be001809f1c5a461a03cc02d09ae01e2088c2f118a501e6076858b00aa077c016942900a618d42cf846f02221c843a6812f189e324403c8822825f50a401681df00aa03b423780530b1618d42cf81110e421d340978f4718a504be01681df00aa03b431a859f285211bc088858b00a61bdc3788759206e1bd437e863906260e0c8ad8459086e17dc17a81070932124c1e484b30efe1d4c0978a488223162c1858395061a313c6298a35070612cc318859518b214242968e751e8d03b602a81df2852324c62a805309560c2c0558cb70e421d342378ca901da208a032c5092831015602a83731932326c0888c911156050c5dd860b00c904461b98c9b193204442c588ab00aa077c0168053098e12c44918bbb0c1618443b2876b0ec61c9c32586b3073a380ca38819b1c4205242098c950b9e3af413483530626071c8a6439d8c221dac32587650e7a162c455830d0856291464b81490a1244c4a3b8c9486e70e341b98435073a0fae662824b09ca32c21cec373022250a41ce83e984e632ba1ced26b0737162c1c3c2f3070d0dce0888373198a1b041124373822250a41b9839b049612ac2c5805322b61bd42f9872927e90e1e02986f51c061ca42f393f486e700b425884c700aa04440ef862b061a0bcc5b18a530c6216546618e2109622c7421b844309210bce3158383044a179c2f488291b79015608881df005a50a402983731932326c627858b0616015493587ee80ab326464d830b00aa51c42c584b1098e326c455838717763ebc3b5864b05e50dce08881df00a60dcc935839d06160fa4662941301563efa1f4c1df061600b4a1480530b160fa41258cb10ee2107c1e4910d1f02294a1f4d42924d601521cecc5d04e6314a1b9c1df00a60dcc6628c5b0d8202ac255943286e700b408881df28520dcc1cd858b005a131c0ef942900a6092c62e84ab06961bd465f87291e2e3dec661439b895601521c3ce95088a42dc8c6932486e7162c2588df7098e) (ReplayFast.packedGroup 6 0x390a4d8c4e107b5264681883b31b7525a6497859b0a7a17f42154945a3d62c92215d2af08552506187830b142924b61878a009253180c35f463b8b3e0c4c31d49159482063c5384905920a46647ae8c7286df0b0c1b7489b8616226a02bcded00ad1356148891480eb009426a407380ea01ca370c6030dc10bee17d8dca86030bfc18046658952199219dc62b0675249e18593f8924b1294701492185224c8a48cc58520550a8615093d4922f186c794408b8b2a022a20bc4170fcd24468cb858b0b0a2fa2485ca6f0b0e24148cc8f5d1fd5241651d8943031e29aa47ec04720ed23e6503830d166523de1868a0091eb2cf41868a0e91e30c2c4b448ed968a23a61858b3291bf237c187830b126d23961858c3504e6233a470cb9b061a285a46fc939061a264246dca39061a300246bcb4f11a70c2c59e48cf98420c2c63348cd98460c2c63448c58c221d9439392ec91870c3c1858a2e917f089452e48bd9032026493048bb9f223e6c1d98dd2917342dc1b584c4916f30ac9388818914b229440c47f786d22202250c4ab0fee499c250444f8c061424898844f0d91214e6348853148122d66408ce10cd629e2459d161088a1322458c97527da282a457cbc9094a2f72456d0e11b0a18e4455c3010c6d22a6a308638914b187c2f285ef0c3628bc610943713351e4e3c98a88818718bc30080c3290917e621c85f8913b2ce41868a0a90d721ac516830f1805220e17092e9055a0724441489999c236549338cf8912731e41858c36910f082c3d048838932198243dc20b0f1d21d6508830d167d21b6535830f18e521ae185830d147521a64e784a912852196a0684c71cda071c08c940490c32704256894290bb07342b448598956129c5764855a7d64a4c94c44c5898a1fa2428c4ab08b10db6013836d04e921361d384450bd6135c2359059109703d401283d0871707541c548458aae0e8c14e48419d4e180241bc5bf0ab11b0e25784ab0d8520ce1d3929b20b120be0c586869057424c869877890530e9c0e58517252a4faa3e0c5ff123651b211fc30b100902962cc823f014905c69238171033d1efe5a6830b1675056e3e087bf1c0504ce6ec815b02663aca411c61f0c362b0a40fc4ab0943128466448118956307a3c7c78f169505f60be84d72809201670185e90c1618244028bca901b1e5c904935d24d120260d78568900b47cc5f347ff8bfa0a5414b87f9880a477a26cc4a709b11fde2578a588dd71bac5a547f3941a0c3459d47f1819605d488382ac8fdf129c2558bc68fdb2f842528bcc8fd305f42228e2724311f9e15582b301ba0a723f1c01905611f8600c829d05591f7680f855c8faf2c6c1858b188fa712ac51b47d1930212b449a47978f2e2f1c2548a188f9b50c49068c7e8f970aac15693ff1cd115a614a85688f934a7413a47c5895612bc50c47c18c3e186c62147bf8b122e3a3c3c4b10f0d1eee11f823c8f6f0c741a947b3a73600b23d8c4af0942299a3d6c4af1481151e0bb85468f530a4c9fe90a08f432d441858b3e8f3b11241f4479b8c3e186c6244797895a47923c9c30d13cd1e3e1858b3881db499c076478b89a215623c3c5fb098e4e2c74a4037834600dc0aa4783a586480424f8b728f0302346c04773a0be09023b8ce5320e21d762dc83ce8eab030c06f4753808201140aa47418c121d045c8474b859218e20dfc2c7037d0996322863704ca0b623a1c743231a3b2a3a4c33124fd1d0e26b90c08e8316145c7473f894e12ac66a473b8956129c66c472d81823f9a38ec59b26051c6e05084308e1b518c2a1470b8df61c8422c92808e1325140c3818b13a11c160c59310847f473c11f470380da00f42a146f987d2146c20846f19fea030a269c33309a51bae1878a0a8dc73fd498246dd8b120f2c0869212848f280c123830d165d1b5e013801503ad19c630f867089b312ac669417d888a1362079c0f302f91b0e2508a548d7f0c3c9734427884e028a356d2712452380a34bc0152271091e1878a02810f004404382468d2717447b4469180320552342c5fb0aa611aa340c62f0bb504a606081288cfb3fbc26846718c3630f2335c30f1c6d198606286008cb7111c26446578182037a031c0f70c2900be0178062822343dc23181108cab181475a40838b5e164404193fa8ca7097c0744651831e448a041c08301d119167cf86368c7f16dc3e546239f122082309c5b70c7917d670c8f7907ca3dba1efc09f03390f6e26f80a287b30f7c2fa83db07b2384a2facf6b07ca3852003c0071aaa0f641f28d528be34ccc80e84d389a618e22f5c4df1b81012e02581528bbb44342b78eca8b574ccc2c0cf0f20390546046933302a115de2dc80a28ae351dc7bd452386624de2097d40526ae18e2059c091013a04ba02dc17524a100b6016805b0166148a2b4c0130561159e0928f7127fe43b2249d0950925148e29184748a8f3a9c09282a12471148e01692e300b513fe84a80a280b7016c84a802d0736418c19680a28007000c756444b8006112a27ac003281d13ce0018dea8537000c14d44ef800640420e9c00303a513b6001941c89d3000c84744e580064fda062c0030189136e001918689a3000c29144c9800644d224cc003281512560018f108927000c87f436580060d92248c003277d120e001868488ff000c80b447d8006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b6430d82e10b120be4137883d2352182c3078899083e23bc618829327d2220a188c41f19a50be630586110eca1bec39d8819061630fc35693368017183c05e860b0c221d9439e87270c36180c2c38509235e3dec86d81c1038a4ba496c828b0eb60d6c0ad826f107a089430182cd062a002c0fe42cd883e30720adc73b10320894466408f80c602f430586110eda1c7c0478b0d00aa2bfa047c6110eca1c9c30d860f0b0e46bc0e0885925b2380c18582251571018e3058063135208944d140638c1e11d405e860b02b604b430d82cd190231cc6318585124a224444a860b0c221db438f87630d661dac3258f471c461a1c2cf85a50b4612e40ae818d0cba023c1888711051a18f418982bf00c6130a166c60f0c1618443b587370eca1c9c8d781c125d217fc2fe82bd255a0894630876d0e3e1dac3258c651e8e388c1d3859f09720b3431e42bd844a31a20adca4b15a102f630586110eca183c1708603017a056c15e82f90d7e182c308860f0bee279c3b5873725be294450642f9857a0be4305861112521d9217cc15b034a0af430782e1017a17dc5048933031e3bd215ec60f05c202f40ad85f712d602f40ad860f05c222d430586111382158c3b286fb25be1de49c390950b2e0be441284b107a60af406a91f124e611622b1c597146a27b449c80610ac52946286835f138d293e123870b90ba0a4c7ee93370e1648424e0c60f08e922d630782e1017a056c2fb88b508da183c17081a51dea27040c389c9831625ca4e0ca09031e24ca4dec49b104922d623680bd0c1e0b840ad85f7140a25ac30782e1034a3bd4458c18916911c2e0ea86568bef074452845638e0636ea250c5891031056e05e85970c1e093c05e859725ae183c17080bd0b2e0e1c96e861b0c16128499c81cd1e9621546e18f330bee158c76287bf0e7e056a2b1c59725ba1bac2cb861b104a4a5c42c84b31c860f4c2b146eb86162a222fbcb4d03c22a2a250c5970c1e0e1c96e82e10c06463c987837701a2209424d86110eca1bec385845911d90e1e170892f03a20e4c20b92d9104a009c0a591f8857b2b2c63288e903c23cc205ec60f05c202f415e838709422d2c4ba8a0b124e2ce2250c6eb1fba4cdc022876121c20c4c4588b4a870f0af4305860f017a18443b286fb0c360b842fb84a1070e21ac8cf849b0b12390a1c3c6031fba4cdc8cf81cf01a212c406f80c11b0a0c4c1c38d9514ca272434dc30f27d90e1e30d89c114b216241c344a1817a0af4250463ba0424e3c87045f78c1618443b286fb147626a42508c6323e231b4258919e8943183c17081a5120a3bd215ec60f017a0b8445a82bd074212843c7861b25ae160c72184ab16d11286305860f0c221d9437d92d905264cdc7f380d1023e2da46ca8b748743082c43d8975137a2ce215ec675017a182c3078611116a0af43b286bd0df61db438f876f0db212840e781c905c218ec15685ff052e467c24d84b30bee3f841d0807d0d350e862fe85ff0fc2182c30887650df6183c23a83a106ea0ddc03586a508b236ec61489c901fa4c2a34dc07b0122024c777869b029918ee3058611057a1d9437d80d1233e126c25985f71b2a30a46788a39139117de30d8589183e0c2c72144a18b324ba498781b5052a034460f8999186247e46ca943b027e052c61484b922110af69f4860f05c2418c96c81c90fc24cdc06d80d10b324b5c149860b0c221db438f87630d661dac39b87650df6128422384c924ce370c5278d9508aa33c44e48af919ea17cc2fb943b03c2271c31d82bc949f166496b933713822bbc6698cdd031e07847708147233d22d630580bd0c36293c45a8c62949f02f430782e10c1618443b286fb14a6300c1468c63112e180c52781c9039e1f840128447233e12cc63684390d4a506486883770a0a31f47f09002949f183c1708a5325d2293c9874a5398c64cdc0688d9524ce31b205ec60b0c36161c05e8a5314ba44c4899878494cf3ebc3b786d90ec61acc30583152616152419e81f52749297652980bd0c1618443b28727235e183c17081c11fba182c3088765048e281430192e694a702f4305860f05c218443b28727235e0704528d30f05563f7414a905f23f102f63058a5314a2089405e4a558c1644c47d787650c06186c284875b06b608947d787650e7a436c3059131208a00d428485870c3623b4721800b1665294e3058a51044a2d12528c60f0c1618443b28727235e0704974930f25b2293e14a91f90296467a526c4a91031292e1128aca949318244924a4784da44c22b1c5631eed291653b89d9124e30f251cc18f261528de2538cd6917f22fc53b46f18de2037a50ac4d7096d281e1128c3c91cb239461e4a038b0a2d424d9c047222523a61e58c5e87bf1de4415840707be4dfa328c20b170a25e43288b3e91a3186c305820b11a22d145a88585124a2d22468c60b0c061e8447687bf0a1a41741e4910d165e2d1c21c9418916b48a484a8897095622d48498779099a4b5c13385d109b522d643d8e0290db3ebc3b6871f0eca35344d988b50d0e21b244cc555114e107c68246ad81a22262104d0ed22920ac205ec60b226202f41bf802c817b2344474861b08da05f4356400b9f5e1d8c35987650d7a182c301828d10923fec1049419063602f400549bd862a21fc5bf49b59ce2269a4d9d2051a9a) (ReplayFast.packedGroup 6 0x1c9c0318fdd11c24b9a031c1c103a246bc5d940578c1e0b8402b859b125e464420b8389049d015e03186170ed6192c00580bd057a244402b82ed03b22faa176c6170eca1c9c30d860f05c2142488a8f7b03823f7430191eb179e2e7c41e830b07c21c8202bc60f05c2015a15ec60f05c2166496b858900af185c3b6871f0eca1bec30d81c5115e2f245ee881928760c2c25c8ba500ae4cdc3d28bd4838b185c3b2861b0a1244540e08fdd0fde206418591eb173d02f63078aab0b0e142488a81c1261e0344a378aa480c7002c30782e10c2e018c3b28bb30df60e4c8c88baf011f03441bb885080c714242c3860f222a070498780d128de2eba005c61b017a018c00581c512d625e42c291331265002e03180bd0c1618443b5864b0c1e0b8415e85850016071404781d905d9023e14485850c36508404742ed8b0a186c89989e6811f279c0478a9281c7215c8d6942107761f72005c2bd00c6002c305860f05c2071452780e2857b018c00580bd0c1e0b840e282bd0e1628444938b3e857b018c05e81c50e8a182c30d8a0310a50a2e855846a838b018c005860f036f0b8407fc1d1072623f48c840ed830e2452031c00b0c1618443b5864b00c603b42c280ff036e2534137883d0b96167c3bc860b0c221dbc36c820b11e2480c19e8345062a139c4cb41b78b0a182c308876b0e6e166c0db92ad107a4b5c0e2828b083e00c20e2c82903890a2e4e88423136d071620f89d0836f166c2c2860b0c221dac325861b25ae256c20f85cf067624944ab40ff80c625ac005859b25ae03fa076c063001602f430782e112f226b430586110ede1b643b286bd0b3607447ee81b51339018e30586110ed6192c03181c501da16140ec81b683070c5c0c18342836f06dc076858500c6182c308876b0c960a2c15e87eb05d90af654b8a8d083a1712145c46d00c503b6031800b017a182c30887650df6183c170828b15360af4076851716de20fc5b08417073a018400a83ab1fa613146dc8b7b0d4a0ddc1d8837508863de215ec83f1722105c762802703dd0a2e0e2800b017a182c308876f0db21d9437d86bd0c1e0b842cd81d1072646447ee81b501a20ddc4288c22838b018c00580bd0c1618443b5864b0e6e1d940db8a0316a20714956846d169a186c30782e10c06205c5a2881b103a2d0c20b841900c2009400a835707563f4c2628db9168e196c1cf84390c2a0a2c36f80d701a61d6c28a8640838b2a2c0dbc063113e002a031c00b017a183c17080ff00c60a240db942101fe002c031820b036e182c3758859240506de05e88870ca103fe00580bd0c1618443b2860f00c6234423a80eda7d621540db81cd25d1018e30782e1125e464420b838908e9002e05e860b0c221d9c30d860f05c2180c005806301fe03b44f089431352218448040ed8c1618443b5864b0eca186c0e280ed0b0a0764577866b13ed071630586110eca1bec30d8a3b18c6320444b80d523e212b42c2845518da380c21b9157216e21ac1498fdd266e048447384ee81db182c30887650c061afc53c40e38fa6480a031c1c501fe018c005860b0c221d9435e80ed01c6480c408881f1092041c8ab40e38b0a03fc031800b06162afc41e841d01c503b630782e1266e034403181c50b0a03fc005860b0c221dac32587650df603b40ecc26f06be172a076caef1b2a03b457c41c581fe018c00580bd0c1618443b286fb0c1e0b84670861b0b1212ac701830b187e4cdc0688d9511e633e2080c22512ad03fe305800b118a038e236802c80c7002c05e860b0c221dac39b806319022b442c292ad18fa182c308876b0c96225c17640638c1618443b28727235e07042c3800b096a02f43b587370ec6186c30782e10c060aac1458a4b057a4ab40318721089e3194432935a80c7182c30887650e4e46bc0e0860f05c24b64155828b14961dac39b82bd255a0a542fe85ff261e182c30887650ec61acc3938f7b06ee1cf4462802d044a222c5fe8c6500320e8c1ba83c923da43242cf82e503b2157a005c0bd0c1618443b287270ece186c30782e10c06002c03189e101c603fc8d7894310d2240207fc1c11fba237c7218a67126e12a44cb40e38c3624e44d489b5235e3e2446f4063817a002c30d810100c6241443640638c1e0b84031860b0c221dbc36c876d0cf21dac32587650e7a1c9c30d8587235e3dec86d81c3038207147ee82f904de20f405585cb0b4a168c071880d1c85038e1858d59261e50ac515837b01a2109407180fe85f33eb4a2b8e42820302f4005860b0c221db438f8101190231cc482868682b7090488782428203183c17080bd0016018c30586110c36161c3b28727235e07047ee815b038a070c39e90db1ef6142408085870c36180c9048720820307047ee860b0c221db438f86790ed6192c3b2861b0c1e180c46d930f05560344145875b06b63d1c20f86870b4a168c2e7818d01c607ec080415b98f23eb45268a40811f0c3c5264063834a4e9477a400b817a182c30887650e4e018c00589e1011e056c17c83a082b7183c30586110eca1c9c30d91af03824b6430586110ede1b640ad826f107a46a420f8996811f186c307895d12b6255c8d7892503820c2c96c89508017183c031860b0c221d94393800b04160e848d781c125d20a2c52a400b817a023c031800b05f3183c30586110ede)) (q (ReplayFast.packedGroup 6 0x1086023865688331d9437d876708b2106214fc0d1054a0a7a20cc8f90de9105674d9360833f02740cf43e1a0c60a4c00143bb872200b21d0d0b10a020d521cfcdaf076236c21c9c04700920aca1c3c2db20c61ef21bdc5fb0f910dd67bc8dbb076e3dba1b9c3cb15f90d7e1c091c71e290d5e256849f14d10d1695f85ce8687181497743198d6e0b0217cc2ab055a01147ec41718aa60b52082c25b0b8101762388a8313c605c402e8b151a460b6c5fb81e108da344c0c48ced21ae312c8008d01088a135c796863906923b9a02ec47102e20b6c23683450bd62c544f18a831a26062467680d51a4e24ac68e8f210632041402e82f918960a4c91b8321010a0cbc7f184d7115a4e3c7b8827927390be64f18d13031233b430382f882e311c4495814308e211b46768bf706862a0c4f1892b02e213b46258313064e1fc418681731a02135c765905320b10d0e2368471068633b21a2c85d10a90d0e5fb8a8313c624ac0b884ed18960c4c19487f1061a05cc4268d008677062417cc61f05f10c6625486770cf64244391941f18950c5e1898847138d0be6186934685db27ec1868ac2857f46440e888fd05650af630386f70e560e0429685f322b5093ea0b8f46844303540e3c50728dd0526266814880f3134c2588221098e3a5403c840d07a2071c0128122849b27cc24f89f084430caca34417da4ce05f2106c94111c107fe5cf8ba304e62e920eec18b2245076e2558a3683b301ec8bd41c58e4e1bec29685f308ad06462cc8fb8817302e40ff4183883e16347a386871c46173c1ff824d02ba06420b0c07f00f6090207fcd950d4a03441bb8ede81c72d241858b3680c718a403140bda0f6028a05dc10d109102ae7ca82fb0c6d023e1128c1c80c7107c19d855480bf0c247078f7080af24bc0e893dd21de17f414a840527b100ae1878a088017002c02b8b290016015c4c58aaf176e185c3b786d90c1e0b840318ba90c3e0c2c02f8a23015609bc5fa85f7233e2fa424d802a80bf002c02b8bb700c62ea4185861f1316185c3b786d90eda1c7c3b2860f179a065c5f087ed031e206427883450b8e2fd41c3805e80c7002c02b86170eca183c1708fdd03a22f3402fd1eb17d1015e005805712ee183c170800b00ae26ac4b0860b0c221d8c35987650d7a017c4cd830b051a0c5442485491ff60c6415f816103b6083405d86a880bf182c308876513863f740e891eb13b1015e005860f05c2015c02f8063011e0c4c18a8b3d0e16183c1708fdd266e43840228760811f1a6c507406380162d3c02fc0570c1618443b786d90eca002c30782e100be018c04780bd0bee29140718927117d038e8f58c20817b230c05e8315124e0cf41378a80817b28bc1b98c48811f2b0c49389fa80c7017c02b860b0016183c1708fdd266e07440e780df01823614189869b117d017e02b860b0c221d9437d800b0c1e0b8451f8c67095a035422c8377232247ac63f40578c1618443b786d90016015c02f808f01c6234c54c80ff00c602f418a8b3c81ff2cf451c8b8281c7183c170805f0c16002c1498fdd266e3f9c068811f16da18545bc40bda5720cf2047c00b0c1618443b2805f16da47ac5c4405f80ae182c308876f0db21d9437d86bd0016183c170805f0b3607441c991911fba06d4068837710a2308202fc00b00ae023c02f860b0c221dbc36c87670c06353405e8b0b19be346c45084ab04de33dc72181c5067902f630586110eca02f48f5860b0c221d9c30180e319d609bc41e88a1209e104c1108ccc80bf183c170800b0c161844047862900ae0c2c315876f0db21dac35080ff1616241c4818cdf1212346c61e826f107a3f7499b8183084210540e081c901a2006482582030f1a0d5c0ed81dd00be10f434540ff8c1618443b291eb0016182c3088765017a015c3b586a10c1e0b8446a88cf19d60a4c7ee93e904de07047d1888319c9023e00580570c1e0b8433a808f01fe163c683818f10fe4c2c1898c3d1b0a4cdc0a0919e81ff023c005867500ae182c30887670c06038c07f8d07114221fc4928cf7038b0c4c3fd867081ff182c11240e38c06335c450818f10fe333498583130ff6308205ed1eb15e1023e33a8057061618a4005860b0c221d94393860f05c2239483182931fba4cdc0e081c901a20064047852f19be18544d2408f8a0a4aca02bc00b00ae2d3a031c59725ad015e005860b0c221d9437d860f05c2015c1c99191011e319a02bc60b0c221d9463f91eb18cd002e005805712ce002c02b897d0c2e1dbc36c8767129e186c30782e10c06018c4c6858504de20f420980bd126a0c3c4808a4d068a128c4c2817f26ce260a05ec6170ed6192c13785850b96167c4538989107a02f44c3859b25ae038c4c2842312fd018e005805712fa183c1708063126a0c3c07f85f7130d03fe30d85870fa22062031c00b00ae186c03180bd130e26f425040bd8c2e1d948f5898080c71664005805712fa183c1708629070e4b5c0e2898680af002c02b8063017a24b430b87650c064b9c500406380ae002c30782e1017a2a1c031828928422caa031c5890c36018c30b8765128a2c7a05ec05700162c6a031c59725ba1f5c4de881880af183c170805701fe183c170800b00ae018c05e861b0f8a128205ec629061e25043118a1e80c7015c005860f05c2180c50b86170eca) (ReplayFast.packedGroup 6 0x1fc42ff9157277203241618fd123ae10bc1ec422b8002038405682a7008a131c3e580df26e600940608df522ae0f541d083d8828b00b41ba8133a6f610ba056c00105660aac056813306aa0514121859505f504ce0568001057e00041c6813328e502b600082ab0bfe3f74070819b069e13b418987f122ae3c64056419b833608a612c82828337424c0704173932a06245144171954e27a45548aa5129e400454f4073900e01ca0b6c2910f9505ae8318eef0f8d0576148875505f205c20a8c38d077504ce1558f19052a410a07ec3ab0aad0386000861908e903261c98dac814f09fc273849280b705b40644001870e000402d80a709260d3416d80b52162171c71084b525ae116c267859301b243140a7909d0ea6038206cc0db01ba0a942418600816b07444b440a7871a016c1a3834d00020e1c2e384b525ae029405390c5029e08dc114909d21620a0c710809d21c200449e040a7870e000402d85c7014a0d3496b834701b60374152909d014e08ac870802d016a17cc71040b5896a10bc2008e2d21863c6a053d2d72162167471081692091029625a9081014a388202dc00105b602d402d85c7033612d481f92d7104a02cc29c85350b26029c070814e814f0a949598bee80b702d400082db01b2171c0cd84b5207e4b5c0a7919b00b6164c05380e1a1da0ac445c911881b3000405a838701b6037415484e8816b0e3400082df08ea02d40cd9240816b000416f8475207e066c1c38f69016a0364070859d01fa43140438239088610bc27282b10bfa100c9aa40fd85be000423a8f69016a40fc06c80e10b3a38b40cd82db066e0aa415c8027238242dc78d82310ca210bc13185eb03e1038671684b50336165405385dd01c24cec0a740e181b603740a840d985be11d4000819b232902d61c38492814f0aa43af90c4814b133c265827c800300041a382df212611d2044cf05076a3c02017d1a328a1005e30092b30f3900062e38673005e0aa42e382a3070e0b7c16d8353204200040ea81cd03a2022420a8017014a0e5c0538efb2076455c9088fe918564dfc232849b072202d49ce8d5717b2036407e816a816b2ba45718ae70f2636ca053c001014a0e5c01782a30b8e07541c381cd082a005c266937f105618bc161836708d502962e3802f00020a8c0ea8387039a105400b849300a31de4203882a802f14642c9921e800300bc151838d005a171416f83870b8e0d4c00080b5005e072405282db05524084016838d09c60a8c0e091cf09ee005c070845f08ca3bec45d860122ae04c47a2831d1aae2f6403080a702ba36d46d48d871b9e092402883f8802f128406c92e3002d02960528688816b000401782a90b8e0e3416d835320420a8c0e0838727fe1b5c8eb8fe5207604cc2ce80b482670d4c700862f0266177c1e185028267380431783532382174429690b726660e3407084230aca45349ce8d571d8625d449e8eeb127d03861c6857d229a4e740b98548800300bc2e3838d054600042ca80b5805a3da42e240738a3e0d22000c02f0552171c1c682db06a6408415181c105be4ffc36b91d720761974214802d016a0e442309101075a42dc04f83ef024a01cc6f780e1076e12840998e17000235221dbc5f70afa21bc1db8d64816b00bc36b82a305b6171c1a9902105be070415493ff23ae40ec32e8429213e13dc27d8f69071a22ec971877901364ccc2b78131094215f48a6939d17b205cc05a40d981b24e72080c95d02022592214c51f1cc2156a18ed14d13ee27c44fd90b913e5029621480a5063a4cb2227c1cd082b145c1a4416b9ba20f946e241319afe35241d98dfb1bce05ac0988e3c86933ff4122c65b005103f607e893a83f70edc1da8f58834f378c6ef8e5e82e705cc07c80fd1cf607e473e417382e639140fc8e4082e7357407d81f91c5505ae72583b31c9903ae21a83ba816b361c6e786951af500be01785c705b636ac05a82b121da15a42fe84150ce60d4c22783130196058c8ab80ac816b00bc2e393730a864a4429f862f0bf6146c339835320a202d4230909f0a0502d6266846a815b25345488a8f13ce2a1c3c981731511013e81d846a805f171c27182db066e15a41c68659056243b42ff8297005a00bc1a484f91c9e140427e816b277239e49a98fd101d64e3c48d80ad048a45340fd83b71b6a361c6e78d7b1ba602d402783f881d70e340b1914d1b8a3c7c7528f391cc63df40d380f901d500be1c68353089e40ec0658163229a371478f8ea51dfa37fc01746598b8e15a416f82db0ce60ae61c68353089e41440b1914d1b8a3d6c7528f391dfa03ec32c895d12ca0ae4080465182c6194232ec5911c0119468a680ad9b8a3c7c7ad80ad1e9907ee6e88f2503f63d92311c46120e9185620d841d160917de6e88e311e0917ce23083908b8f0b7c23a45c5872216961b78e608afb3bf46e280fb1d4902ce0bd80b28ac714fc8b8851d0a3600622a9ccc5083e32c22a4c86f1af514b6214850121021eda276d3a310260d3a273d0630f8d131e353902285f70d3c1aa814505f608ea262c4350721005e4b289511262255c4b1895d061a005a250c9491286252c49a893d0c163b5a22bc57b0afa02040b4444fa086447c1a9443d808e1d52212c04503621804277851b03ad108e4e189d91dd6272a113cfb3044d10569ec859b0829))) (q (q (ReplayFast.packedGroup 6 0x2cfa057c0af0d0d1e0691e913a8edf0e0c66d475fa59a245c676428b8ef21334145475d87963bca353d21703da1a9c64144e7a126455c0ba877a832f139c02540b3a12611b405940bb832e2a0c05d8d008cf719ec521830d181105664358158893f2dc424f8b7c873f31a460389ad148231bc8008c7883f707ec1cf47459e42161c7bf472b80a211b4415802d20e60b0c81883908d07482c3418a4281e7028c4d8833301e50ede37083b7048e07b415c80ad07b22e4c96786f48e473dcc4c88f6e8ba3322c5418c4b1a0233b482389e285eb1a5417a8646857f1de484984cd212a16d42e886e709b5092e15f824a880f17b42034711a2024162323c5af0c8e4fea0acc1ed1906310468f8a7b17da33ec388815928d51c46620831517d914c6370869b24521bdc3958b8d0a624edc89b8d271aa233ba2f7c61d0c3e2ffa2bfc57f0af216ec89d44078c3a187c2f7816d080e306a22bc4570eba15fa385c79f0f2a21e43d146ed86d61fa236fcc4b185e0d84612405993ba2fb46858c411a3e107c18a818f061601621a5c9df138a267c1c1834a8d9b0d446778ff31a051a9e67d8c4119c610e4353466b933e311c6128c41044228ca250c67b0cd61c8425092228887004c22146c38bf61de484984cd0aea1ac4235846d06dd17e60f6934d19062ee46438c6b181231c41c185070c1a0a342fc46bf88923fda356c3830c1a141c2fc4673870e19ca081c6e1020632320efc4d7088a501431c846b02ea077a354c463280919de6d58969041514c62988f070a0e348a27cc4f9115102960528676838f467c2cc814b0485029696a92430dc202940e3850906161c843ac83570e9a1cc4a3b93b68d4f0c2c96641c7988e071c6124357904e0d5a34cc6990d37187c30d8c4a8d330e1c9a686e1245e1bdc339872b031e342c68983f519b51a567e090270c6d19ae4eb894b0cd6472a346cd0b1a26336c92e8e868d1740eca00409f9056424c266809f1f691a0e638868318d51a2661c831517c919ee187830b1465087620f868c826b08747f881348207320c0818c6a8cf34e4c83486368cef320c64381c718d519ce3bf8b41062a2cb2338c44908d240ec31c4177824e05d40bb86388cd7267c18a898e8cbb0a4c87690e5027e40ba32dc08b007e40ba32cc02f0ca2187c4ca8225133119463018617005e1d9446f82790e41191e83e86348bef35747228d8d01f239f22f3c58f1a110c8e615927124520c8c40c45c7a69e18d22e2c6cd0eb116e60b4802911ce15e42bf85bb043912fe0c784be8afb185c30184fc8adf154c2b791e1103d154e2a9878f02da20622a9c5530bce179430487bf0491154e30891590eca1c9c2a9456f8956332a2b2d341238a44322a9c7a10f1e44dc3df454ba0b648ac09089208a5b14b430b45498a0e152a263c5e50c3e131c61f45358c2e180c296c2470d8613f63b384fd0de90b5e21c838305ad14062db8f17280e18da27ec61f0c3a2cd227bc61d0c3e17940b68c1b1112309a276c41f1f0113a67018e430c122e9a273c0430769020e2d7924f0105139630e85ef08aa306a11fc61f047d138e2d78083810618d2267c0e30f1e09cc47644cb89563072263cc371112308a25fc187141112860c7818714e512563018439237111661c18458863b0c745a9444b8c0a4722221d21108863dc2141c9af0506290a221c09d043e383a214cc25036a2f42211cc7d180a28f42c593ac882b0c2c390862d0da21b140da4407870642f49fa41038206321a201cc25061631aa1e6cc8b0616312a0d3c3cd1f59055e7e681fd061e28ca003c1a7000e03e40ab4401a59a1c846e38cee87f34404814857887df39841c843d993ba338c67d8c4114f6411c64143cd9ab20bcc43543c39462308c06a899c876f2e642c58b8c805f00bc2a48d6483371dfc6c18c7a8333066c0cc43b5811a012a1d4c5010f010e864d7830b133d08de07d823685ef0c14181814105ed0e1e5a0830b16a50d5e35d8d2286ab407488b4351991a0c2c626434f8b1a163c68f434d91f623aa1a4c241029618c2191c87b11da1bb446b431d861e284a17dccdb083e33ba15fc37f06fa338a15cc35719a2128c53041df88c2077a153c41d0aa50a0e0c4818718f509e62c6858f13b506060c089a0849318148d942399df61a641824237939a271477589dc846316e44b7422b97ca29cc25f8cf28453135c765844b20b20f342b9849483db187430f8c2e8337162c4ba8b3916d22dd45bf9001141506664bc8a11167e2dbc5c2900116f505b630e861f185105ae30e861f18590546693906f1a3d05166708d9519f104ce68f8d25038e33ba07dcdbb1dea03ec74c40e1883e43f2064c58d0b1e2e2a056ca8519de340c62689e520023452052cced1a46071c68e400180de000202dd0310561000602d80e10002247432384b51bf2029405980ad014e466c13c83a902660542056cdf90c8e0294114891c8103020403d83d8814f1f9c0e481cf0fc1016e070800100b64a949c680a706aa0a4449082f908924ee40ae81ec814f016c0708001015a066405340ad80b6038400083510646029e148938d254a457c490875505f2007416a914f0a2e1a140b684cb04f1016e02d80a702d6124a053c0a700b7000407080ad00b607441c6814480b702b4070800109ce066c1a783550332016c1159337055a) (ReplayFast.packedGroup 6 0x2e6205dc0e1043a06d4106867b0176290c6458c83095e1aec1c18c6a81770874106858d01c206d434d867b0176482c43c86e10dea21bc394815904de1edc40b8bed07ea2f420acc9ff09da2c1a05dc58d0cf61de4273859f0b6e47343708c2b02b21c8431687590e9a1b1439880bb23da4b141b9421d841a0874070939b16a508761a0826f041a087434d80e10cf64d8c250920b0d1220a42cd81d1054e173c87e874d0eae181c35e86d9085112869b180e10cf6424c18991cd27361a6c7e683ab8c0e2dc21a0c21d01c24e6c3e4421d81c205ae28b85b70a023aac0b5855e841b03840eec00b036b147c2db85010ab105ae1d585b7270103860b5867b01c23a7c6928bf9189a2a1458b8c8d03c2183444d828d021a340c2738f3b201503860b581dd01c22ee456c820d0b360744293809f036908360b580e1148612bc604861f0cf6040a070c16b0cf60774106826f043a166c0e88527013e1a6c9b1920b036a2f445f2860701c108762c6826f043a482c37082e11a8a128210ec58d2126139c18991cd0dc207b40ab420d82d619ec0ee8b1315662b1c4ff8315051a12bc2c6820d0b360744293809f162a2c1c28685a120da062c102823d04d23f54143834104b634da106c9ff095e2b1c30f8b130cf62c3c30282b715e905ae10e820d1f5a002c0ee852702d632146038c810f5a182430f879082d73eb40b59457098e17bc5f88beb0c121e422f7c60b1c8618448b18fff1d76098e2c78d1682d73eb400585950ef2139c360859f0b761ec40b586111c061d943b582870f761af439b820504c6108e2c78bea84c73ea46229435187d08761068ac50c3e27f45588b111f5a002c2938b0d095e163c8ed420d843a098c0058527041a187c2f28bfd18022224601420da412108c106858d0c061bd43b38faf20322ed210ec21d04de098c00591d10a4e16340d388190bca13dca0d91268a4f206c0ee44e9a8b613a45d0421d84c608745508acf156a27b4254861f061a1634721421d843a098c90385ef155a149c54f45ef8b1a08743058faf1c061db430f871f157a20bc4f5426383ba002c2ca86030ef2139c31885bb1036126c14382630d6e17bc211820d17662ebc15b8bb4884716343058e03084621ac8de8d588d6f09bc1708f5484c7180c2c6826315962b4c55a89ed0bde2b4413bc30d056d098e301821d0f7a2ab45528aa71556187415b421d86160c3c4f541dd848e21ec0ee821d1d3e34945fc8c4d162e323479d8c88843b07745a9887b03ba2a74137879d241608743db41dd90f609dc0ee8603048e515c3ee82630dea187c59f42638d6e098a3eec87b04ee0774595860b0fd907761238ad7158a2c1455881dd13f909de43d824710fe474413b861f165e0a2417087dc90ff21ec43f48838dea1d9c7219019155913a630e84e890ff091c54589e7150e2a240ee8a9290f721ec27386818d022a7243dc779270e0a2443d846d05c201bc984487b89ce2a3c5488a9713ce18247d5894c8913166413d825f0f75064e2ca85b70912064a43ccac7146630e4a2c8c4d188230240c5922490df2a0c58a881717ed21b604b8a568913122431847bd8c161ef2032c6030c16184445f80650ec904de6188ba5145a26647d78189026e1db2434cc37061a29c2422c38b108913ce2fe84f28afb091c2be4865957a27ac80d895090c32fa45e6827317c1215e55f8ab904e62af2429c5090a1a2c22405ca07184101de405807725590f0e1e181fe90a309cc61943178a1a0c5ca2045c59f5e478c95643c38c221d943b58737078647ac61d43c38a1a4ab41e1946f187d06d6005936324161a6c33d85c5036a181c6358a6119de336c17d826f206506d639087590da21ccc81b81b50f8917166258c25189a181c2c285c48fc3311c6258c39189a141c3f043539a3a347c6858d1906a62fb22e2c69b188e312ca2c8c4d0b8a4ab2285c1ef1b864e820b2c5090a160592176c6110ed6192c3b2873d0c3e180c390917d05da27e452389fc909b0624057484997a20adc5f94847954a09cc554483f979228648488bce82e7308c60e81730d0d207e67f8e0b1a0520762ca8004903707446d542218442263a40bc31526ed0ade1c182b69023163c112861f275a28623e8c7d1187120360c5867e8507062c14147d198f633cc5838a73021a1f42403d3fb0b5e178e1938329084e178a20cc95d15de2be48f889f686772c1c563833b13fd09b63018c2b14c618443b2876b0df61cf4325841904da380a20cd2331b2a4992136c8750fe623d413684188133187c30d809918411fe60e687d28d13482c5b88a130c0e1a223f8c59328fe07ba3f6c58d0c221d8c35982628fd3163454d46818d022d4a131cb51167e2e4475d8b2a833f095c0f88263033d093612684a3095a2baa3f3cb2d17260d4c5c347e18b42093a3eec26f1a791f5e57f822515d91f4e24187f88fa32f94687889b18711f260058a9c8f8b002c5dc8c87191a4ab4645468980161a6c91886731e76062c3449376843b09bc10e8b868f7b184470187650c3a17b430f816d0e4e4fd460d47b794c228cc513860703551a065968b931682284c3408b7c817702ec6254681821a226a244c4890c6909f621d827d0d010d4e2d0850d049d067e0cf83528f4b089453247a181aa04ca3cfc3cb19d51e762c68b988c4318843148b3b1b66)) (q (ReplayFast.packedGroup 6 0x9cc64041ff804602cc0d0817309ee0b8428581df24e220140ff821d17660bcc5d7421d8c163b14632822518f907fe11f883d03fe107c97d41df9e66163413181e10845068617080230a32494c0cfc39d0b26019c20b8261004e00946d583651be905ce01180b302e649c427b8193100a067c11f816b15720bcc55f419f95a62b2c8de8ad08327163c2c68b0c82e7180c01180b305c2019c3f4927102e6189427e861682e71fa454586eb103102ce84980b30ef505666388ebb19fd008e011815922ea124c01181591d9616d426b8639249e0cd40bc81de82b3008c0ac92df0342124c011815925be068423c86b920ea138419a825f2496002c1ec867b18561b8418984b9096e163c8cf821d16e205cc1154159804605643798023092605620b9c00b05c205dc0cf8a1282b30564005867b18560b840118177212a0f4c11481a50fa212dc0c9919f05ea48bc0b98a128453056401182e10ef208a40db859904ee1eec2ea846d005a0e34037837484ef20240f2422980161a02110cc47158e2eb46178c4b03c20f2c798415982b2008a0d0c00f0122024c8ae883b0de60684034800b05c20cd4451888510ce22343e1421d8cf6302451991cb1871067e0d282831d6e04345be4193981228cc6178c4b03161d720b9c1a505063adc7748d2f021a0bbc8e58c7082b3138c323848927f503d61939378817731145628ec5175501761a38644806712e418b40238176000401180e1006603d402e80ac82130cec4b240f58bd60e9c22284d70c723c5c419846b0652212a02ec0bb02ee00cc0f681590002008c1d380e100ca03d4986855700ba11ec084810b91024ed41584109821229a4530836114f504268e886e1061a042408586f50e523dec1c1841f0cca271209bc001074e4c32085c10919b633cc4eb876f0d1a043406a851f0b6e4fcc3aa8e3c8213342c67d8ce320022772032ca3318723094620899f031247ac38c8686806702ec0ac802301c203d4019806481eb160c6a680c90c62064c25b40658c2e1d940b591d10dc20194305821c80cb05ac30f91d11c064ebc4348a5f04e629e2019c0bb004617ac00083a7261a155c23d83d100ca00cc26b883280cb09d41bd8568806702ec07081590dc212dc31880f50b064744019861f0c2e20643b2830d107e47ac50f40338c3e160c8e8860b051a184470187650ed61d8c3b6830d0df6192c359871f10da1e9418d84391b2a1a94a0c80330f0a0d742ca88bf00ca14544a18a6b0fb2034c20f8f471c461a1c321855507fe12f49e640f581c207fc09b8faf0eda1c7c305822502e5008e0ac80f5004633bc54287a113c9008e05d880301c205640cf80f5021608a408484d71d96077431c859f06260ca4011829904ee289c5f6822117a10a664ef8a7f109a343a13bc1e10c1a111423583990a9a1ce43279440821305dc13b8109144e2f945e88bdb2002263a13bccff13be33a453f90011a1d0426146861f0dc20d3c905860d03c23b1c0848a6914c20b5c53d426787061b92084c61f061a042408682b719f5042e370920b16262b1c4ff8b0f15ea187c13b4109869e0c340858109021a33cc67d89cd083e207c8e48189230a40141ad86c70b4e1c3c2614229988e2eb461c8c4103c2107c3f081719e8608c421840f5817603840ac860323a203d426383410c2e1d943b186b302d605c426b8639062608a410e822923a2180ca20917d14f908a61319441084505c60ac80bb01c203d40b586170ec61acc3b284c70682067c8e88603096e05dc318858302e208768be8a2482e34744301880522fa099c53e416b986e30fc1398c2281eb02ec0ac80e102d6135c76586390b3e0c4c0b84023a17e03d40118011045105c68e881710b1a087430f8805061a0a645108a1f0c12204214ccfaf0ed61d8c32586b30b92510420f8a6c843b07fc09b8faf0ed61db439b871f286a21440b94171a3a216340b8861f100a0c344fb89f504e627c20b8c21d157905ae05d815901c212dc3188177033e05ac2c184f723a220140b8859505da07fc14c830d14410bb68e8860b1f5e1d943b1876d0e4e1acc38f82ed275e099c45f8a5b07ea29d2176c1730786202a0b8c89d05e623e20b5c0e1096e18c40b8860b0b0613dc8e888050c221e4c0b587650b2a087437d82ed08310d06a2b8ac5156227f4586830d0b1e390a14cc7970a9e0d0414c84e9061a286c1538a2285332874186829886832ea45d08ba3054f16841e5841f12310a665e98bdf0c3a0a62133c1e128820b9c763421d93d621944a884b9031218d42cf80ae82d727d41868abc82b302ec00080e110ba2154401815903ba12dc8cd816b041b2e6454e87e7172d01de1e5807682d702ec000885d10aa200c070815903ba12dc3188583233605aca2b879b10ea08345f88be314922f3a106c79b1c8505ae05d80e1100605640ee84b702d618c48cd8583041a1fcc47a85c511ee2c62106cc2b23a220620eec44509ae3b2c31c82670b820b0c20690ae82d702ec070880302b2208c2c691d10c0612dc8cd87931105056600085930a3218c425b844509ae180431c8295052e032c114840503aa4f2a070c46d000102ee05d80e102b20774646415981763eb40708159036a002c34d87451a4e3a7c6268a851a3e181428491cb1a2a1de4273859f19de1b746814159817603840b5800b2736) (q (ReplayFast.packedGroup 6 0x20847bd83cb283200d40e18379219247b4220864105ca0bac2d1870f22ca121407284c081af17ac30b876b0eda192c38f80d70c16040430b876b0c961db438f81370eca1c1c938809719f2346c4868439079606142404137812e3382087c137002904060b6927119a630c4678810f0c22380c21c87650e0e1cf409b8d0724f20f2c17584811b9a15aa031c0151006124c0314071838202f2031c015036a006c011812d00c601c430b876b0eda192c38f80d7020209cc0b3c097179d04065ef860902cd035e5f5809717b901c630586110ed61d8c3b687370c961acc38f807101ae03dc08082250305061625c847c8307025c6734101844a335207bd4410f9e50d206bc16b012e023e305808e80e31db438f87630d661dac32587650df6182c27b9271066e01c414680d7012e05144ed8d1703c25104160831301ee39da06bc7630d661d94383860b24e2334c6788d05021e10e4701944106260b9c946407182d6266461d887310ee30c42c68e031e8e1a1c32483ff0b5206340c2865e80c713dc0318071051a182c30887630d660c6c30892710fae040406b82250eda1c7c3b5864b012e2bca06bc6110eda1c7c3b5864b0eca1bec0c9880115de2c345848af9092a3d1c20f86871b2a1a941ae851107fe15540c293cd01ae034c3214167844a2f1a087c58d0bcd01c64238aaa80370054000802300364e6c28b87c70172059c4228c2b0c020db420b80e124e24a3c2cf80710c2e1d9437d87070e7a060c087860b1655043e90e8b6f16f62e145ca9279021e24920c1cc23053e04e600b82b080e30054000801b0a2e008c9cd87c7108a0384947859f02ce30ac05c921d00e204e430b876b0c963d1c5914139a4e2180421b860b1f5e380c3b2876b0e0e1cf43258f4717062dcc7db810f85d63ef2038cb191f5e1daca228b368037005400080231006006c9ee81d280cf107c66b401b80ce06d4011801510060cdc096801b017201c45c88b2b172a2dbc8dd8b7a80e3200c05c921d025a0cdc00d8071188902e600088250b2e1ffc94b842b255e09f43fc808d032a036c98340718c1249c46248c2d184614341e584390c221d94383873d2542120200dcc2b24e2180c2e1921d0036043c05c8071171e2dac4188b2716ee2e041e5860b051a3ebc21c841f11c61d943b1878d0d92155425d86ef0e0e144c28a826b04e20f9c09c9278817349c40ef818316462ca405c8b20830718241468faf03c217143b2876b0ec61db45bc8b83107220d437d864b0d661c7c6ca82c10d0e03dc0c141df96da171458f410f952e2a1c5478a9123762a6200dc0ff1676006c2e28b3c80372e8400d8ba881ff2b0c5608abd157602e628682a680cf06d40118015100649c400083af0b261fc402b810f03fe019c30f80b9043a077c5958b9116f603fc5c241df80020ebc2c9810f03fe019c05c927103bd03fe3048faf124a1d943b186fb0e0e1acc07f82e72881077e2b081df00e220c45938b771702182c7d7841f0aaa3fb43b5826b04e212f425d864b0cce1d1c7a341df8b26088459181df16410886304861f1f5e380c3b2876b0ec61db437d87070c961acc38f944106260b9c07f8b731e8e213c71140ff8b26146421c848701fe0f242bf421d804600540da88030fe2015c0878b6f16ce2c7c7d7876b0c963d1c2cf8e531d560d6433c40b98b1a2cac5c8821d24e2078480c87650ed61db437d87070d421c7c5bd8b85087236549e980ff07ba0f8c0e08487017213c210ec58d16dd019e08792710c422cec087927116662cfc03384391669019e80c87650ed61bec325845306ee4f2c3c08e530b3e172420f8b3680af1464000806727ba074402b93cb054a519420241ff952e043c5478a9b0b262a4c54881dfa0321d943b586fb0c9603fc7a3878127ad06d607080148343141c21c860d051a099a0cfc7210d6a3aea0b9cc25185e31041b08c4a813f027c5684063953e2afc305806282b30c2c33f40bb869e33bc68f838306a234942258d1e813f2b3c1398aca804f1db438f876b0c9622440138c8080c72ae44448abc80b30c2c0318c30804f31cc44a8182802b008c17080bb00160164013834d002a41d427081a31f72216c80e91191e15005605d800b00b20054059802705c230ac28585f9212a0f4c110809f06161b8496a87210dea1ad437e817310923aec0ac8ce9276e1a920b9cbed1d763462059c5891ecd027e18586e125aa2c4c5598af515fa2c54429860d051a10e47e240278046016433a82bf25ad005601182e100b202ec005859725ae0d3420b8027004a00543e9847480b3008c02c80bb00160b84059809f069a05cc0538b530d3225ea0b9c52106da18042ab83a306c6092c7b740b38046016405d800b05c2027c1a68417004e215423a409f8166008a02cc2e102e602ec0058d430e8a30ac04f92170bf201640cf86cd04de1b7c185835721fa352c15b82fa813f02ec04f41738176008c170800b00ce2dc4303838712f648c424f8c2b153a02cc39087330f8a19cc0c78b86817702ec9fd85af0c8e194c31a40bb836a008c05980bb02e61b8490b834d03da0b841a785f900b21b340cf826f1eaa0a242ca80a70a4a4cfc143419f96262b1c57a830b056d05ce01180b301760d341708519033d02ee17080230a1605cc0d081df016613dc938880503fe233405d8893047e) (ReplayFast.packedGroup 6 0x70400292a505224ed410e8229a682088626b816b1d960ccc8c6812320b1087606482890ade0edc54e8b5308da3b041258f5a841b0a441064139800a00541488139254a091c0ff91d1243a22940ee820f800a0a44421820d8df2049c2084139a4a604e20ffc1d5000a0a44266846d214237d4415809505863fbc37c4127a8be03c4093833305b107e604981f7850e1c4a0f7d0471425078e189811d8dc214b415c811d1539064e28f81930c01069e0d3867a83bf08f411d859b007e1bc20e9c519087a4f2a0e1c187031600c20dcc07f00f6024ca2a41b7a4a60fa49e541b582c60fda0d8c01f004214a20d0d06f0ba1065604e83330c89064e78b840b0fc9063631b931502d506161268819153903be19980ef05b1060e0d3881882e70da4085416d8e360a1a0b5d0ad05b103860d280b102c603249d29207153a34d440c4097952a2a6c4f38a91152e2a740fb84a3104d021642187db1031017e28f88410c25005600292a5261d002e0a682ff0c6d001600a800524ce0a4c831805f0472025c042830925d20b8409d81c101c2074405383950016415411b40e1802a00141498097010a4ba431d805f061204fc09d814105c208e406d9063084a0e74070820b220642ec170816b078a17d20b5c28901f64c244a640e1802a025c04282e120c6017c00280db05264ba4212839d088e17ec236802d05a639843914097802a0a4c02f8239000a037483180970426083c00c80c52146026e4d8846a812f017c0028015052605b417080e10642082c17b863680bf00540028293022e418c99b82e1228e48dc91e83da800b00541498005088a135c91b805f06120484149906305c23bec7ee933708d6428c277405f802a001426b9237088a025c04d821705260b847ee933703a208e423590a324b601da002c01505260014042805e800b00540b98097013605ac1708fdd045e00120b9c097002a4cdc107906305c226c491b417188ce157a09cc5190271025e00a829302e2021404b830882e30054149816d05c23f8c19088ab246d05b614990631fba4cdc02281af018a1d8430084250a321cb204dc09b002a418c070829305c20be40db8fdd266e07240e780c50cae037c1458101a1ca1afa04dc16d002a038426682930962111423686010202145c04d416d802a0384149816d00bf017c167416d802a0a4c83180e10ef23a8430082e1073a04020b5c2931fc60cbc7b84167883e258a09bc30f239504765cb8a1316a62e6430d9376821f0a240b140e5863a41bc3b48c8b0da20392080c2e10f9503de7608b5281eb0a1c3dd40e5867e284c0c58b8681af34fc7e640d385260c247078566817334ec6a081f91a5502ce1c883c70059025e17093371fba011432b408f860a419431c40778362429a02bd0f924f500d6259811d27a100ce03391ff0621008e0e481cf0546000a00dc5952325005601180150036008c00a84b30bba18c200dd10d09ae1bb200ac015006a00cc00d86f30321006e01181b5006a006c02b80b503da05cc05a80b3242e01dc047809706c21a348f582851a4d025e06b8d02811f1b846858cfb1a3a347c20f843907960a1482687070e7a1c8425c927905d606e431a40778dc202cc6688ce305f6336c6778ced0a120f2c48c859f0c6a12e41e582851bba1c5c39e82eb0ad900ce0118015003606d401a8057016a000440180b303da023c0b9807701721b840599217012e10e401983830efa114c3c48d2280672fb468c8d1d051a183428683cb0eb6426c35a8733006502e613f859917a2338c6748ced02ca167c2f1863680ef02cc047835302e602cc90b809700ee0e0c1b08d1305d2349a03bcbd119de33a403b8cec80af043c00a801b036a008c01a859500ae0004401880701720d3c04781ed01ca03d4069838307e6343c8f582851a49034e21c86e113ba342c5f68d191226243c68f828d03c2183420f8231050a1bec3ad86a51b2a14142878511070a034c320866d01ee167c2bc8185218d03de7a380af0e9e2f5c18c40f5802a006c0da8023006a015c0008803100e0d3c0478bd119c60bec66d8cef19d20784283824f0b3e078c0f7817081cb340c67d8cd101af0bc467940b9989a30e461282f11881023e37081ed15662b1c57a8afd161e06845894057925e4e6c3f88056806b006c01a808f16e22df45cb83611719025e67d8bdb19fe33448f586b50e6603da047c01b006a48bc0118015036a1f1c90b81ed000202e410685170716211434a928f0c020f5c21b8b4127ca2dc45be8b970796113c7fe8139252216ac06883c11da64b341758f5080c70eac3904035836a006c01a8015000237d46d583890f021dc201ac10f165a485c0f68b41051a2df45c68b710d5a2e4a00dc0150002008c03180f500361bcc35c85b106524a3c3e084270932177c1a382ac803706d400a801b00c6043c06b8035011e218430b87650ed61db4393864b0e3e3dec1c18166811f00d400d8063021e00540da80d70bd609cc30586110eda1c7c3b5864b0eca1cf438392711a9a30ac701809702d6333c67588d90f3e43241758185090900d600d8063021e30ac00a81b501ae3534938803517c62f1c1798818806b06d40318031002a006c08780d71a9a30ac30b808f0eca47ac30586170ec61acc146831b0eca1cf4383872724e2180c5768cd9198e232466b8e030a12))))) (q (q (q (ReplayFast.packedGroup 6 0x1491582910656011a02fd22724560cac1489153008f011c16c4051800a005483190ed244e0a44915832b00a20b648a9805f035e097410f81cf08f60ff423f4051a456011e06384d721ed00560028291008e005403980510d720b1c07a80650b320aac0e780df003a3ee2032c047002a03d408492c900c901ce1488dc91246135423493c480a300540028291008e07a40288065039e01cc07a82a920aa070408486e10eaa037c0ae82f90bf614147f7828b0972135c0d28a63185603ec46f803113c209244828d8280cb001402380150522020c84b4051808e005407a8109259203d400a8047000a0a4402893410aa2425c3bc806480a30014023801501ea04248a88e9d052211ec0289097058e424c04b41098a2e1d5421e81d5252103d600a80050522011c80a8083858e01e631b863908b64f12039c59500e5014628f8231081d00560238129002a00141488083002a01440e78047000a0a4407a83a700f24d0426b91750cf901e60238005254a014400a81c9039e0744357807903820a4423d8c2b024e298c8b58183034e06841ec40f5800a011c02880150392073c357847500f34a94148847b09a61334291940d04ee01e4093807b050e067407a8eb90a0611b49ef4051808e04a402840ada5a611d2028c015008e01449ff800522a202b44908109088a135c3a5925a82131abc04b40ad80a2011c357921b002a4ffc002915109a6424c091831322ae0472028c0050522005402381d5089e494c28b875522a245bc93684450a6a083a00ac047002a014496f9075142a467a028c005002a425c8af930f008e1abc09c877700a2019622284d702ad014600a800522be06e4028930f008e1abc09c8475074e05c42fd92ff0aba0a4423d80650922042c1e34065800a011c00a915f261e0144357813914c630ac0d280d10dc235340d381830eea1bdc1ec80ad02121c0438f864b00ca362422c8683038621b20b8c005008e00548af930f00a21abc09c8a63185615a40f280d10dc24c942ac8755086e167c01f82410476160c1348183034e100209cd15f0372425c2b482912126148c13b90510516031401f9454802b011c00a81298b624b4c96f8474802b00540098047000a1abc1118129088a135c84b813902af496c8288638825304a42fd804700a21abc00a8013044600148af8139012f298c90d8096827300148af80470522424c14586b1212d04a600a80050eaa003c02380510ab216f42df86af0252457c09c81a501e504e690d800522be078c849410f82e24c92028c0050522011c9368449002a037c00785eb010a0ccc19880a2808f011c08781ad0ea20142087c047002a004c070d32900a34c5431b4047800a0a440288083000a011ca2e8749212a0144070810f0de2003c051410f80a21a5c0708005008e5174883909507a2043c4129155096d043e34b89b3251103967768ee703ea3b72070c005008e42543a4945d1076028a023c051000a0a44041804680c707dc0b44047800a0a44028801301c21a5c087852926821bc401f804700c6457c98d82d9265a077c12080e50c5e0f7a087c0630b36038400280510522150c02386570b36004c0878773265a09549e3410fa0be1c72070c00500a20a44070934109ae3b2c31c85730666441c82c40e180c600148af81b9212e01440e980e105221fdc072905f279103960d380d114c6101c23a86e104d21ddc0b683c708ca0b6418980e5069e055c08140e594c62064724858d073d0386009800505220e5436187f71e6e11b4072802c80c70144002829100c6020e15482f905a9018e0029151048e0144148808300c6486c34b80130de214a401c9341021e30ac0c24063810607740288083000a4544070824701a2298c615813924622a7405685d1172603dc2d085cb00c61d3209cca630afa1d0413640e188da0f7c9b9862f0a85020e00291510512091c028829103a6020c23a81392682135c11080e1077e3fba09cc00522a2298c0cc80978afa07bc5a94083848e134c23691072062455c087914d012d01460028291010643bc15881cf0392014409c919f041a1afc11484b6841b0e5441d924f024d04e609c81dd0106001414882b100a243bc09c92a5034a070480a8a631856087419882c904564acc282820d0cf61d1412483d8841b4154106422b8d7e07240e780771fb6116c6f8421d800a0a440b5413980a211d400292a50522020c87781a5056207240e79015072a04e419882c903ee00a4093844909ae11ac8e883bf005e083433589e513ba26bc30f834a841b19642f28650824f00a4093829a82730b6423180f10c7a00a42dd81f680a3020c00282910562073c8778051233e4154002829108da083427d802d20e6428c1c84051800a405414882b121de4a940e78005052211b4036802d20e60394415805105860e42072c5950d863da41f740859e5619c416c4083800a04e400a81c1254a0a4404286d702d60c4c106808300ee1114531821d051e03941ec421d9856298c123821d0f9a206210ec21d10c507be0f78b7c841b42543bc846d00da00b48f783ad0d260e42042c01502724254002874928ba08ac04291750145021600292a5048e0834531887d010908ae09c85970fbe005409c87790b5e00149528247041a30ac3ea8084843b242c40c41ef96822dc40f7897a8273005409c86d727fe) (ReplayFast.packedGroup 6 0x73c0e4906b0e5612d4852815300a217c401280cd00ed01463c38002808f006c02c8005002a0a4402380db05521be404980952286170416a84630c69011e002805903a24544023801b002a0a449578051093612cc0ca8067003a0214982945f01e2112409e8265066230ac90e806908ea023420983bd08d612e4032881901c6081c3df4065851201942fb897a811b0f1c1d280a2810b001402c85372609019e002801b032a005402c81d122a21be402ac07b03461232028c015000a01640e89151008e073414892af00ae00dc08a808d03460552023c1ff00b100de02590a500a1006e02c8005002a0a4400d90632456045c91382170436050c08d915325ca0e5437c8019045a068c913832b0016021491c401b80b2005400d91030b5e12cc31a80b1227a03a2013c059088a419a00dc05900360aa400a8005004e165401b81f9064a444201bc059004e072400a801b01ba036c0b480ae804f001400a8059008e006c14880988037005401b801b002a0014952803703f201640e481cf00ce011c0e086e124e202bc282816928be0454013834f03da02ec02a80690171009e0348026817304ac05c83a080ab1c84124871900a9009e09580c109ee49c440c812b038204b430b9115017226641858026818309e405cc1a3005d02be00282910535015668589dd00aa320a01bc015000a405402c8067254a011c0e0829105124ffc06480af0966447402b8119006e4d0488684d70a0a05a42b987530c7a05fc18982c701720e1c032934d1a82035c08140b981920a24267911510c6136404f80b9021102be002801500b2011c06493ff254a0704148804b0c5e126c05785050aa60e1c0f68249171902be30083590afd012e02580410769011e14892af03a2073428c9253008e000c01281350ee1019e14892d70b2a164c9ff806701330374154905720ce117c16a406789a612d485280570be23a542dd857680b3001400a8291056201649159227028204ec09f92e500ce082c8cf8005052200541588059245604ec0a0813f244e4b94033821906561912033d06304360e543484059802a001414882b1013201643a4907b233e05040a3909501e5016606f801500b212cc06080c70132001414882b122be1fdc0948497027e019c3bb816d08ea44341b583c680cf08ec0de81e480b30304063800505220ac4068915f1a9a037c05292711a9a30ac40c92711a9a185c3b2876b0df6192c03384551b2a17a4112814500b231b2033c8cd00ce02bc1378c6711d2417463240df800a0a4406080c7002a0ac406e872a818f026400a800505220ac406e80db0b2a031c83d85af232605a406cc5790c020dc42e340c7802a026400282910562037406d915f037205a49a08015000a0a4415880db01ba02648af81b902d216541ca829b042a115a060c09912d20052033cda50b96019c16685a106163192057c0ff06162b2a04cc015000a0a4415880d122be037c08e8099015e031c06c80f5269a48bc34d838701821a9a06cc0050522180421b80df015e047415880d122be025e9a6922f0d36025a063c015000a0a4415880dd01b6457c2cb942723260d3424140af823a001400a80df05220ac4068915f015e031c28280d901eb12cc3a140d9a45230ac938881911da51bc3c740c7800a0a449a0800505220474057922901be0ac4155915f24e23cd406340af800a026400a82910562037406d915f284e120c04880f48133047406f8015000a0a44158915f0512036405784b30266026403284d7221242d4776897b170e063c5a940998a0a486c06886170eca1dac393873d0c9602640938139170a12945b741398c564d141378e490b960c4c2cf84d70c79049e54984a5151d026690d8099024d04ce0578129800a0a449a040af823a036490d8015000a0a44370915f01be0ac40688c2b015e14140948387242e1dd43808b711b2a2df2052c6a7014a04ca094c6170eca1dac32587830e7a1c9c615921b024f206444388d70f7e15c43c740d9800a457c06f801505220ac4155812709664d2c22280d8818f034404c80c6824f00148af80df023a005414882b101ba036c61580af09060d349a5916f093620649b68814815f001414880df24e2047490e8601086e30ac8af82b101a20aac0918387259a271466d8cef19d233b4635818f0b4202ba091c6170c9a048a08ec015023a440c25984e2818f031c40c411d802a001414880df023a0ac406d80dd22be12cc9a5816926810476002915f0512005414882b101ba03dc6d580050522005415880db01ba05a430084370239048e068829f11da206430f84e4823b0014148915f01be0ac406880c924e2101c0848097870e025a084c0c9099e206207bc09101ed037e00a800505220ac406e915f09a6037c07ad34301ed037e002814901be0014269801525ae0a4415880dd22be0a2407b80f50b3903de0498095211601a40da40f589a64b5c14882b101ba036c155816901ee40743bc84cd046216ec07a40f79d2a51a40018fc3037d03d61d484da81bf005496b800505220ac42cb859308da20ac98080950ac5031e14f88ec81831b845c982b716e1025e9668b70810705443a685cb00cb03dc54e405fa4da419a023c593008d01462418002808f494c2dc4015802a0014915829100a2030402f854b008e0b2c19781252682135c3424047802a)) (q (ReplayFast.packedGroup 6 0x15646f895912a20154086893080fb0a5414b82df053a3f6c04880931bc20674034844d066a01f2046c1790d51022e17e9118810b096414340838c6e501c31a408195962b4456a8361159901fe050828680fb00bc385407b8baa11da03bd1250c6d01d604e828680e74e3c12b823a80cf13e40d24065926212b44ab405f8c0a181c5774059a1de07442fe93d880af511c9c38636807b40c4036803d22e101564a7895312a224c4406895a80a323fc31a404b91ce0f52023c60509560ada021c58b0579010625384ab16cd00d62558c608067187c20a4027837602aa012c1110009008619b8708803f003c07b401d984e1a9460e401b8116010c81740158c1e0012006c5fd0a3614743f14005800a0a4400a801b003a0034831922b244e046c00f93e90426091200fc32b063e082a00cc9790b0a25da006c01922ea006400680150042036c00f4021800a050c00d8015202a4c3c01181cf09a2147c03a4019801a007400d8005002a4e6c00c8749287a425483a945d017a41544d88021069a068c154802508c603ea012c7b50f5e09cc3dc4019801a007400d8005002a006401282db064a01cc993402580fe4d2c31781d88043024403e92a500a1006600d801500421264002800d27360a4423d801903d215642cf80a7055251946a68c2b2872081406e80db099210dc068801d24e2050c01286a70ebe0f34201850928dd00966a69271116e185c3b2876b0df61cf4325829f119a00cc2e44021800a0a4400d800d02864c3c0e781c9003a11ec014844901e2496c26f939b021611d4230843120aa0f1a006c015001a00d400fc0150966007400d8005052222cc2229341221a135c06e918d0c7a496c1649014801b006c006801f001e00840eb8517000a005400e807d22a2024402882a9052203449a5862f00d2068c3ed853b06ee4c6c07d87b50f5e1e9c42f87a28043003400e80050522005403e915101220144068834d269618bc00d807f03261f6c93891ad008e22f2006c01b002a0014148847b0042003483a85b1004a126400c81e9021d009600d8021001a16c435c8005003a405416380ac804300148a8801b002a0a4400880db0892017c987400d803a00148a8801b052211ec00a800d01ba126400c84c903d210dc01286af0ab2167c7e0943903820082012c1e9052211ec1f493eb28724c040db8694801b0074002915100360a4423d8015202a4c3c37c80c90dc217ac2d583cf001a009431a863709720c4c163855909a201040a6817f004e011e2678386804f30ac93888b70335009600d800522a2005498786f9052211ec2f583cf001a16ac9da81c10b7e009c020814d02de10fc01d859f000a0a448a8801d0036009401bd0ab0165009e2cf801b000a454498786f9052211ec2f583cf001a070400e84c9004b10dc010cc2b0dc20324938804b0e4222dc041401d800a4b94012801525ae009c25a801d00365034002852309a60a440518021214a1ddc08582a908da00b49ef8374804f0054012867500365034002852309a6457c0dc80a2804b007400d801525ae009496f859c804b16dc3bc401d8036503400a92d7096a001414892af0a2e166c96f80c3003a073429c803705521984236842f0101007600a800505220ac406892d70b26166c34a801b0a2e50e41559151255e030c93684370b0612d445986611856231c0918387259a237200dc0050522006c195922722a605aa00dc01b00b2001400a8291004a1d248a1801d05520b4416a8333212a011c01381c9233e07940a58eb907d606c498d4027803a00540028291008e0164012874922860aa4168832501ba034400d80270382419c21b84450646025a023c0050522016401287492286007415482d1064a005406e80db03a21be49a1806926121faa00ec005003600743718005254a005402c801b004a009c3a480470966517484a85ab0146014603d92f88097235c4768e870f1d011e00e8005002a016400d80250522467c02586d7088a01da00ec00500b200943a491430522011c00e80ef09fd011e00a8025104a12cc02c81d1000a4a9400d8027008e024402a4047800a1be402c4027852212d42698675104a1b5c9ff8077004e03740eb801f0291009e25a90a500ae012c2478408804b006c02c8005002a0a44023802500a21fdc01381c900ce0194317814b03ca3ae482a81d902da006485180b280cb001400a8059008e0a4403380270392006c2b2806480cf248c23184d480cb0054028802524e2006c6158059004e0724023800505221fdc15480dd01a235349a58019015e428c2fd92ff00ca198c1198475014a0f1c40c871b22864c2442b830b013d019606d8354804f011c00a8051000a03740688025003601640e09151004e0c8c938806480a3011c00d8059000a4a9402881cf0392019c31781e503b202bc2fd8ff500b207240e78005202a0a4401490a3031a0cc4164809a80cf016402881c9039e00149528025008e006c00a934b00ce3fd40574067802a001401292a52696016402881c9039e0a4401488e7221a00540028025254a4d2c028805903920a440e78029214602bc2fd92ff203a4912028c015000a4a9400d80471a9a01640e08051093612cc2a98065870e14c2028c059000a011c148801b0dae01dc2fd93ff002a4d040254025808e006c02c8005002a0a4425a92d70b3a) (ReplayFast.packedGroup 6 0x16bc06c409b8c3e00d401986071c6e376c0fe401d9d2636d407c8e5c8037001423880e9003a006c55e89970136165c60780610e0603bc6cf401d81be30dc55e801b181e09bc4cb806104061a8c3ab9396803703540e0809b181e21c40008015001a2af46008c39284e508c61b8ba3003609bc61981e101ae15048c98377003a1bfc35080ce81af2af46078c37003630040198607006a026c2cd80e3086a035a06ac1c114560004600830f157a005461c80330c0e00d404d8c0f01aa165ca118435186e006c06b40d5945600046008abd006a00cc60780ed06ee265c06a806128564772076c5430135037e0008c0081af107455e8ba31866078413792f300ae34e204dcc0f18622af4000899700c200140768ba300660e0406b858f23d6037c34e86e9186a0ee404d8591082630cc0f080a723fa080206bc01b01ad03b616e8c0f186200cc1c08f6f05ba0a441c9907281bf1ccc0198ba301be30cc30681e10a92167c1b08ecb184d037e00a8c3901e2037a00dc0ed1862026c61a8587180230dc137801b0e4e1d349ba80de80370fd400d409b8b6e03d407985950a3e15ec108809a81eb16442d692f72756176a079c0e301da03cc61840ed980203b461b826f132e4e6c1448471181e00f40308db481e7300461b826f0b1600cc01a872f27ea162c30285ed0a123f3431f8c3481af035c60040f18c3214ac1d780f1006600d459b8055010603441af8c3481e3303c61880330702265c03682a3157a01848968dc481df186416e8471181e2af44cb806100da2e8c0768c331b86520a076c87108f1035e06b80e9802a30e206bcc3704de035c06fc471181d035e61b858d18662e8c0f093750e9e1a7c067c20100c2265a065cf011dfa0ecc6cb40a7a86a442c75e408f843e48fc79e40738c322592025c113210d00ce061801b800a46ac4658b67003633642cc8fb919aa012c6698b67014e00ca025cb6703a2006c66c8b670b322f1c8d693310e2a2d9c63080b5137e295c0d2807280372f1c6308b670096334c0e8801b06160c3c60e867714ad006e5b3859b15da09bc04781d1235a335419e8e3b0da6307439a801b255a335a047cb6706260c5460e919b03a20a4c04782b080972bb4630826f178e2d9c01a86050b1606ac60e804b062618dc2cf90e321c2172c66b820521cd012e01a8c61178e2bb4137858b0c0a06ac60e85c3009603268f3828680972d9c01a8c61178e2bb4137858b0c0a06ac60e88cb0192175c66b861b26ee295c9f4829300660ac466a8499015a331c02583cb1ec503260e08005019218645768c610186032c66c8b67119600d40e881cf0552334c06786af19ae247c837859f061e0c2c31a878b0ab2295c60e8463023613ca067d021019b4de470e40cb96ce232c0c840c98186029a063c6190009029e5e38dc326622d9c0e780a7017b11c400240a795da26fc6488fd300c236a2019cc61006a2bb405e8c1d0c3e0c2c0198cd9014e1acc75d8bc701874b2c00240338a8a00cc00240bd817a00945e380050a561974a248cd715da31842a2803319b203062d0826f290102f62a28a57052631840029275284607c45e389bf034a4cc4039c1871dcd00ce630859928462f1c9988033061e0c2c52b8c1d2326467c876865d198e052c66b83cb00e6495c7a0403398c2508c5e38605137e163c2cc8035017a00cc60e40bda33e00d414990ed011e0c4c05d8cd70c361dfc7e6818704d2071c52b40bba1da197432d40b99f72015a04fd22d1705017678c8dd5013e096c02e40b7830224ea058c46f000902be00a896481570034a1340a78c0a162c3ac409b8c6a41f431b40838b2a3c5c12985b71d0618dc76483fa806b00d4020d1ab000900d6002804124e2029c24d86270c561cec42c91832336076c26c8509006a09bc04187ef0e5e026a041c73b10b200d4137849b23a2466c26c918303b61424313862b056a4d2c397852f038202ac36786d30daa1cd432592ad0b961cfc2cf80550c6a18dc06e849909ba02b40418837066902b608f829327660f82055d1d106260c543fd80aa806b129c01a40ab894e132a054c16f0345029e24d919f0081027e6ea809f02c5025e04b9402814b0c4c31c86370972167c80283390b99028e331816281430aa4017409d8bf617f4067405980b2001200dc30700364f2a02cc8c1005a027460b829300b2186428b82dd2566005c02a8bef2521016604e8c17005a01640518fdc80b30004573809d182e479c01682dd00ae016431a803d0142028e0e88b60814336ac0b1807f0b8101662668caf09ae329424e800118b626ec0c784b9005a13ac64c871908721bec2298d9506ee034402c8b60813f01fc082409d805a02748cd8b60813b000462d802d06162b9c3178b6103a2508c8d68bc3197a38ec75d82690d6a02dc11e409b815214ba044c0891b2d025e48a818901da31e2046c463011a18e202ac2b10aae118487682b3000a0ac42ab807d00aa0b7c04b94048133063c854409785660ac414b868b02de00ba03ec3bf00dd0156158800521da0acc16f855700aa01f4043c16f08c2501202ac2b10bfa001487682b305be0a542ab80870ab216f435785b101fa11bc2308639010a032c0b183d120b20152043c1f3010501f600282b10aae43b415982970d1603f403e85ff05be118431c9075010a204c04381631299))) (q (q (ReplayFast.packedGroup 6 0x29c05f888e807f001406382dd2356001c237803f142a501201fc005235618bc237802f267a4c62017c005105a001c00180c705ba46ac2cc919f02c201942d985b5009a0fac1cd802f0ad2056a017c599000a000c0b08fb9105a003c003802f007e15a434b85290ea900be002919f000620b4063859902c246ac16e800f1f7201942da804d0cc616cc1f5839b011a05bc03d80b908de0204017804909c23c9a040c02f009501362cc8243047a3a8c104400f800e000c2cb800f0e1a003c001859702c211442d994270a3a150c768800707d63a6c1cd815a801f001406380030b2e150c03582dd2516015ca13851d0bfa46ac00380b1034a3b44047800f011a0204026815f005e01c2026c1a5005e0132044d3a5011102062cb854308e24dca038c933139225aa02fc4bf11622812007d0ed08420c22003c003000a46ac003800f01564a2c9a1801e801f001c0018005018e0b748d5807100be003c0488093012a4d0c034844d036901c60588007000a1644105807108e201ba038c0b1000a01c40b98471212a00b4053842d072101de00280c705ba46ac99e807680e3001406382dd054a0a5c31791ab010201c203bc5d300ed020e0458580810305f42d54071829e05bc922405f800a031c16e80b90006017c03893a70bc101c60028007235601ec334828080bf00148c9882d000e4b5c1058c2b245218c424d91ab0096017c04086eb01320042003c003018e16648cf81610156001c152814b0fee0d240e3807b0eee031c15280030b320584002882d0bb210ec1cd91f9037a009e73084710775001e00280030b32058405580c705ba02e47dc80830cea46ac87682b10c8e0a5414b802702b61a2c11e866300f6001a008c03315ee2bfc1b08b02800f001406391ab01520b7400190ed0c8e26c4017804b1e4e0122001c005017a4254237842d000a000c06382dd017a11bc8d5817d0546029c0368011055202dc1c88233000200b42cb81d1019e1b6c105808d000d012603889d08023031c151800506d211c404e4003818e0014008804905460da48d5809d08e60f049da81d1039a14dc412862f0bc212dc9a18002813b01241c74011813a473c00840b7818e0a8c0538391072e00b204ec005235602c40d24011813a02f400280c705ba3bec15180a7111e11bc0bb839b024a3ecc25b8011233e2094833409d813a031c1518d8507360cb484a83f0813b0014238809c815f3a046c880f91c95027606382a305520014036846f014e02bc09880c70552001416e91ab011a20b404e8035005e237c4a1893d0686251a04ec59703aa14ec04e8483005e1e52057c005018e01b415482dd23560004046802e814f425485186230759020e2cc827b0b6a176a038c9a7130a274c3da89cf289625cc03880c113a901c60f0854500ae14342cc80650b3e029c4e381650e66175439e94751e8501962cc86370c6a03548cf862f09e9013e185819e8003001402789b9000220b402c4001800a00044b6807112fe01940164071809e26e40388993005a074405d40719342012c137804f13720c2c71d8083136d013e4b68001009d01960e89422809f013c02c804b134209bc2c280050f6626dc2d086190b961d3c39a92ad05ba25fa027c02d0b2e1c0c058804b0f5611e44b681cb01c2000405481d1016a02dc0af404b800a11bc4ad804b00120134038895c8097001402584ab12ad012e0258065096a11cc026895d22062584284858701b2014c027804d12ba0dfc32a406592b6036425380af00ca257a06cc04b0c3a186c4ac82af12c102be026895d009e06cc039c47100a501963cc8fb90b322532025c00501b2014c0008953015e01944ab893100e601344ae8381009e1aec4b0924f0b5e256431a84390972012a06cc0af00ca013c026895d0c0a46ac4a9882d08e625844ad93a50c36161c85440cb8d5e4e3c0c940af809a257400480b112b601c61788956809f0014238862b0c5201344ae80530002254c187830b129a254400289570702013c37487190736479c038807388de256a038c3810c56106c90782f1077212e400486cb213201c41f6404f8e4e07141288532809b02bc237895b009a170c4ab8607015e183c0b3858d009e24c406589610c363e044a982df00e5032e6d581d11299013e027859b1299013e057847106ce014c4ad89570c32032c4ac92632012258425c8519290e37d41fc86391fd2013a065d10d1d964634407404d92ae181c057895b0012165c2388053105a258430d80cb12a61b6c20d858924c63e0402640cba35602ba026c959221a24c200ac1a5274a032a004c0b1160a037c56b80d913fa062c4b181a500120134579400981a2037c56b80d913fa005402c80b1160a2bcc254870506fa002206cc963002a01640588b0515e6037c56b80d926260df438c86fb0d4a05f457d4015802a11c458b40df802a46ac58b40d9802a4b2c58b408b82ea022a06bc5470d1d014e0168a8d000a036406b942315461fd40558059001a2b6c0008ac901be014c2cd93d90956163420a87a9156d037e3038ada81b300044f780b11592069406c80a580b22b7c0c5830f0952014c21a841f0b1a34cc09b8721014903664aa80b115be27bc564818b061e12a401680d90b2e150c8ea8377270a2b6a052c74d0149036601680d783a22a3206ac63302f644942ed40cf8a32) (ReplayFast.packedGroup 6 0xa9414b82930d16223c77b808309c200541c6401b82c600740254015800a031c16f80c300064e6429e82890c5e058c922804b00ce17da009c00500260dbc730845d1db20a9402a40138aae11ec009926d24ee09d2009d1ef05a60152008c00308c20b0c028400b8c02005c22d906300131b9c31c4007800a4b2c00291ab000a002c02b8009000e31cc4d38acf176231d40f08033002a01841c092aa801700240038005235600c46398acf0022031c01a803300160a8c238802d225a01b403086aa801700148d586af18ee31cc02a80d1001500460028619000a46ac6398025006a00cc02a80d1054a032c63b800b86be0052004c0050186002c70f85bf001238740f5929108e249da004c00b0a2e001430c800700822b3c0048d21017a00f473082a302c5002e02080c30012001c02b8acf00462d22004c003000a002c0618008801746ac9cf4009800e000c0028057018e0b7c14481d118ea0a245678c7922f236ac0358c770b420172003c003066e00a4061800b0012006c1858007066e000c002808d0022015c01086190046004c0138163055217dc8ec8e3b1309009e035877722e207540344011866e0024046800b0036001c01880350066009c69080870021009e70f85bf0006521c9cd809f0a2e0c2c30f8e1d123614fc21b929e8023001430c8d2100fa02840b1400b8012006c185861f066e000c00280c705ba023401a80110382002c01090550141009600282dd204a033402b4021866e02a2005c00b23b1004600280c705ba002419b8011004a009c33180a9004200fc14b82b08043001406382dd0022015c00383370152002401580e50066181c01a801b0616187c0018021120a025c2c5826f0136013c50e402b800600a6143808520fd009e00282dd00ae001c19b800302c601fc0428637020a16ec1434025800a031c16e801100ae00240038337054a02f401690312812003c0b14011800a031c16e8055002211c48184011818e00140048007066e004400ac4710059004600282dd00aa0a9400183af281217ac007816300f2204c2198014801f0ebc00282dd000601d4a3e85f32809002e4e789d50a0e162c1244009800a186400183370192001c013826f0022479c004800b004a07c419b80230092003c1e2806b0cc63d947ad83e51c21003e8f3802503e2058c154801d004a0a4c00740278022479c012800903e20cdc00180270052342438e80b503a2198c01740298006001c8f38025001207c46868be303c2009c797800b1a2227540198645062600a403594248053058c0d48da9055246bc72d872501f21acc15d40278006479c07340238e3a0744051400ba0c60a4c0058519002e36aa005c29300160c2483191e7066e000c00880bb039e017c0058011066e207405d81cf05260c2483191e7000643cc08d806303ce0d649e74011a3ce009400481f1000e0cdc001828900262e0479781e11645002e0038003042e002c008801384de2e12008c337034a000c144804d1dd9002e19b821b20c60a4c00580db01ba03140f3400b842e0e6c14990ed1c5e1b5c11693b50076004430085750c6a002c23090350165004600180050bf63984059847108690026012829301960e6c19b81a30022002401280130416008c002829302e617ec00184711cc200b481884c480474fa48318055054207241b68028802b17ec0138004802700442fd802523ce001c19b8003002a0a24011801303d611742ad40238bf6418c1cd8293266e01540118226802b17ec01291e7002a015422e837a802b1d540098045007207ac0b140118012001400380c708e2479c012891b0526180419b8003005a0dbc2ae801100aa01b489684c48023000ca0482a9206200dca3e81628013001c19b800327360a24105809f115a0c4c008803300560022008c337034a186c6888a6f04de34b2004c0350c0e0cdc026877e800f001c580800927362a4a004c033006a030c0038b01000600240028aff0086006c14980cb1606186c00a80071602030c00283370006002401a803315fe010c00d829301961ff418789f515264fa400880ad093225c2021c61f061600560218072800f001400392cb1551001e00a801b000a011c1498545000611c40298435000e2a4c9f48fd321420e42023c0150036012c2a28337274a27d4187804715ee0194189833f0da21bec8f8803280cb479c14980030c7218dc182864521c6035a023c0150036479c14985450006011c18986390c6e0c0c18286450602122c8c1404793ea0c3c19b93a5034a0cfc36a864b0006002400284711d9602942cf8e1a802b0ad42a28337000a0b8c046801515ee011c9d28159020e11c426b8711111d011e15a833702f9005600a830b0c3e2a4c05a8aff008e00ca00ac337274a00544fa405f80460484031403f82aa053409784b327c500be0d28009012e362200ac10d02b1003e3458efb02024ffa003c2c32775000e00785b1000a031c16e8007000615a435c911f0c461572007c005018e0b7402b91ab000e11bc017882d001e000c01f8631017a35cc1c6805f011a01dc00a806f071a06940b1804b274a45340574015801e00b400280c708de001c00191ab054a40c405381630029017e149844321d9013602f8070807f18bc0178005105a001c0018569011e11c4017800f000e000c00280c705ba00fc14990ed01a6)) (q (ReplayFast.packedGroup 4 0x31c16f80c3000e02340008269001200340358013281241cc02b93f102c60694040400d80121694001806f01d5002606180c70b4a0004134800505be000c01e80212522002429f400781860a4c87682390b4a223c0038dab0cee110c34b8bef22f1001e876903105261694001802d28121312000c003002a0004003829321da1694818800d01d5001e00080c3018e001416f8003011a001c230845d00fa169431c82a5010a204c00d40078002005406180c7000a0b7c006802d000e0a942ab82c5001e0f140158f651eb60ec47af400f800a031c16f80c3011a003c00d400d8002005400280c705be030c001803d22f24a4429f82890013015c00f843502c6003400e40078002016c00a80c3018e001416f8003016651e47eb94048003031c15185a5000201b400a800301d50006063806d004a0a8c15480150186001401a82df000e000c87781cd1bea0a2400490632422082c00b8efb034a17ec1b785f708d6012c000801909722f640fd8345012d002600280c705be000c15182a921de0a2400a806d0186023400485fb06de11ac0548fd70bee0e4400040098c02005c22d8008802b030c063800505be0054151912d0a6e005c300809120c6116ca024015802a00861b48bef056100760d2808900a5005606180c7002619bc02b806b0bfa) (q (ReplayFast.packedGroup 2 0xa8c2d2806d0002001416f800303a2002429b800a8013131402992bb00b1001e00082690186031c00282df0006001c04680090bfa0a9414b805500ae003401e8dab0a7e14f49cc843502c60044317801d111e065a006c38d0186031c00482a500aa000c0168057000209a40378163229a185411a4009800a) (ReplayFast.packedGroup 1 0xa11bc0028471018e000c00382a300da1694000912d01d5000606180c7000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32175 : (runProg 6 (evenMask 217) (s32175,get4 s32175 0) p32175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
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
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h22 h28 h38 h52 h64 h72 h76 h84 h90 h94 h106 h107 h108 h116 h127 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u102 := (R u38 Z1924 38)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32175 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4167 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4922 u22 22),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u71 Z2007 71),Z5514,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z6933,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4412,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1229 u72 72) u84 84),Z5051,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2316,Z5640,Z2316,Z2316⟩,⟨Z3452,Z7194,Z3452,Z3452⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4676,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1490,(R Z5173 u84 84),Z1490,Z1490⟩,⟨(R u108 Z2498 108),Z5833,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3713,(R (R Z7472 u52 52) u116 116),Z3713,Z3713⟩⟩,⟨⟨Z762,(R (R Z4803 u76 76) u106 106),Z762,Z762⟩,⟨Z1726,(R Z5293 u22 22),Z1726,Z1726⟩,⟨(R Z2771 u125 125),Z6766,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3879,(R (R Z7780 u52 52) u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4213 u22 22) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1073,Z4961,Z1073,Z1073⟩,⟨(R u38 Z2046 38),(R Z5547 u106 106),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u62 Z3181 62),Z7017,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4462,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),(R Z5089 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z5682,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3512,Z7267,Z3512,Z3512⟩⟩,⟨⟨Z644,Z4702,Z644,Z644⟩,⟨(R u127 Z1583 127),(R Z5214 u22 22),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u121 Z2547 121),Z5863,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3763,Z7547,Z3763,Z3763⟩⟩,⟨⟨(R Z808 u72 72),(R Z4826 u76 76),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨(R u107 Z1793 107),Z5423,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2826,Z6805,Z2826,Z2826⟩,⟨(R Z3994 u76 76),(R (R Z7848 u52 52) u116 116),(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4246 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1127 u94 94),Z4988,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2102 57),Z5575,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3319,Z7069,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z418 65),Z4504,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),(R Z5110 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2426 u43 43) u63 63),Z5702,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3594,Z7304,Z3594,Z3594⟩⟩,⟨⟨Z685,(R Z4744 u76 76),Z685,Z685⟩,⟨(R Z1630 u64 64),(R Z5233 u22 22),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2611 u122 122),(R (R Z6527 u52 52) u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3806,(R (R Z7621 u52 52) u116 116),Z3806,Z3806⟩⟩,⟨⟨Z864,(R (R Z4862 u76 76) u106 106),Z864,Z864⟩,⟨(R u108 Z1855 108),Z5450,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2874,Z6858,Z2874,Z2874⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨Z161,Z4358,Z161,Z161⟩,⟨(R u71 Z1171 71),(R Z5019 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5610 u106 106),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3385,Z7147,Z3385,Z3385⟩⟩,⟨⟨Z493,Z4630,Z493,Z493⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5132 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z5776 u106 106),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3645,(R Z7413 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4764 u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1674 1),(R Z5255 u22 22),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2719,Z6743,Z2719,Z2719⟩,⟨Z3854,Z7718,Z3854,Z3854⟩⟩,⟨⟨Z926,(R Z4898 u76 76),Z926,Z926⟩,⟨(R u38 Z1935 38),Z5490,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6894,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4176 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1041,(R Z4930 u22 22),Z1041,Z1041⟩,⟨(R u71 Z2016 71),Z5519,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),Z6939,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4430 u106 106),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1234 u72 72) u84 84),(R (R Z5059 u22 22) u84 84),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2323,Z5647,Z2323,Z2323⟩,⟨Z3458,Z7219,Z3458,Z3458⟩⟩,⟨⟨Z602,Z4680,Z602,Z602⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5178 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2512 57),Z5840,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3737,(R (R Z7488 u52 52) u116 116),Z3737,Z3737⟩⟩,⟨⟨Z771,(R Z4808 u76 76),Z771,Z771⟩,⟨Z1741,(R Z5299 u22 22),Z1741,Z1741⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6779,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨(R Z3935 u106 106),Z7803,(R Z3935 u106 106),(R Z3935 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4224 u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1105,(R Z4969 u106 106),Z1105,Z1105⟩,⟨Z2064,Z5560,Z2064,Z2064⟩,⟨(R u62 Z3192 62),Z7038,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4475 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1328 90),(R Z5095 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u62 Z2364 62),Z5687,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3521,Z7275,Z3521,Z3521⟩⟩,⟨⟨Z650,Z4714,Z650,Z650⟩,⟨(R u127 Z1589 127),(R Z5218 u22 22),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2556,Z5971,Z2556,Z2556⟩,⟨Z3778,(R (R Z7566 u52 52) u116 116),Z3778,Z3778⟩⟩,⟨⟨(R u1 Z817 1),(R Z4832 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1802 107),Z5427,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2832,(R (R Z6816 u52 52) u116 116),Z2832,Z2832⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4318,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),Z4995,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5581,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3327,Z7073,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z427 65),(R Z4563 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1373,(R Z5115 u84 84),Z1373,Z1373⟩,⟨Z2431,(R Z5762 u106 106),Z2431,Z2431⟩,⟨Z3599,(R (R Z7351 u52 52) u116 116),Z3599,Z3599⟩⟩,⟨⟨Z693,(R Z4748 u76 76),Z693,Z693⟩,⟨Z1638,(R Z5240 u22 22),Z1638,Z1638⟩,⟨(R Z2634 u52 52),Z6713,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3825,Z7636,Z3825,Z3825⟩⟩,⟨⟨(R u90 Z895 90),(R Z4877 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1871,(R Z5467 u106 106),Z1871,Z1871⟩,⟨(R (R Z2899 u52 52) u64 64),Z6866,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,Z4062⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4376,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1182,Z5034,Z1182,Z1182⟩,⟨(R u107 Z2228 107),(R Z5614 u106 106),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3413,Z7158,Z3413,Z3413⟩⟩,⟨⟨(R Z515 u43 43),Z4642,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1453,(R Z5136 u84 84),Z1453,Z1453⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5781 u106 106),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3653,(R Z7424 u28 28),Z3653,Z3653⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4770 u22 22) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),(R (R Z5271 u22 22) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2741,Z6749,Z2741,Z2741⟩,⟨Z3861,(R Z7741 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z958,(R Z4906 u84 84),Z958,Z958⟩,⟨(R u38 Z1948 38),Z5495,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u57 Z2940 57),Z6901,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4194 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1053,(R Z4934 u22 22),Z1053,Z1053⟩,⟨(R u71 Z2023 71),Z5526,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z6990 u52 52) u116 116),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4445,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5065 u22 22) u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2342 u125 125),(R Z5665 u106 106),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3488,(R (R Z7225 u52 52) u116 116),Z3488,Z3488⟩⟩,⟨⟨Z618,Z4686,Z618,Z618⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5184 u84 84),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u57 Z2522 57),Z5847,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3754,(R Z7512 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z779,(R Z4813 u76 76),Z779,Z779⟩,⟨(R Z1761 u102 102),(R Z5304 u22 22),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u126 Z2800 126),Z6785,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3967,(R (R Z7815 u52 52) u116 116),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4233 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1112,Z4976,Z1112,Z1112⟩,⟨(R (R Z2080 u72 72) u102 102),Z5566,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7048,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4486,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5099 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u126 Z2377 126),Z5691,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3550,(R (R Z7290 u52 52) u116 116),Z3550,Z3550⟩⟩,⟨⟨Z654,(R (R Z4733 u76 76) u84 84),Z654,Z654⟩,⟨(R u127 Z1597 127),(R Z5223 u22 22),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2585,Z6323,Z2585,Z2585⟩,⟨Z3784,(R Z7591 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4839 u76 76) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,Z5436,Z1819,Z1819⟩,⟨(R u127 Z2856 127),Z6832,(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4338,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),Z4999,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2145,Z5590,Z2145,Z2145⟩,⟨Z3351,Z7077,Z3351,Z3351⟩⟩,⟨⟨Z440,(R Z4571 u106 106),Z440,Z440⟩,⟨(R Z1389 u123 123),(R Z5121 u84 84),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u127 Z2435 127),(R Z5766 u106 106),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3615,Z7378,Z3615,Z3615⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4754 u76 76) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5244 u22 22),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2652,Z6724,Z2652,Z2652⟩,⟨Z3829,Z7673,Z3829,Z3829⟩⟩,⟨⟨(R u90 Z908 90),(R Z4884 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1920 u102 102),(R Z5471 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2907,(R (R Z6876 u52 52) u116 116),Z2907,Z2907⟩,Z4074⟩⟩,⟨⟨⟨Z194,Z4396,Z194,Z194⟩,⟨Z1201,Z5039,Z1201,Z1201⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5630,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3427,Z7174,Z3427,Z3427⟩⟩,⟨⟨(R u107 Z535 107),Z4654,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1464,(R (R Z5153 u84 84) u106 106),Z1464,Z1464⟩,⟨(R (R Z2480 u44 44) u64 64),Z5817,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3675,(R Z7446 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4776 u22 22) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),(R (R Z5275 u22 22) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2749,Z6755,Z2749,Z2749⟩,⟨Z3866,(R Z7749 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z4911 u84 84) u106 106),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1984 7),Z5500,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2944 57),Z6912,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4202 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1064,(R Z4956 u106 106),Z1064,Z1064⟩,⟨Z2036,Z5530,Z2036,Z2036⟩,⟨(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R (R (R Z6999 u28 28) u52 52) u116 116),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4450,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1274 121),(R (R Z5069 u22 22) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2347 u125 125),(R Z5669 u106 106),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3503,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z629,Z4696,Z629,Z629⟩,⟨Z1564,(R Z5208 u22 22),Z1564,Z1564⟩,⟨(R u121 Z2538 121),Z5855,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3759,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3759,Z3759⟩⟩,⟨⟨Z794,(R Z4820 u76 76),Z794,Z794⟩,⟨Z1765,(R Z5310 u22 22),Z1765,Z1765⟩,⟨(R u126 Z2813 126),(R Z6796 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R Z3980 u76 76) u84 84),(R (R Z7825 u52 52) u116 116),(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4239 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1121,Z4984,Z1121,Z1121⟩,⟨(R u57 Z2089 57),Z5570,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7056,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4492,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1361,(R (R Z5105 u84 84) u106 106),Z1361,Z1361⟩,⟨Z2401,Z5696,Z2401,Z2401⟩,⟨Z3579,Z7298,Z3579,Z3579⟩⟩,⟨⟨Z676,(R Z4738 u76 76),Z676,Z676⟩,⟨Z1614,(R Z5229 u22 22),Z1614,Z1614⟩,⟨Z2605,Z6431,Z2605,Z2605⟩,⟨Z3792,(R (R Z7610 u52 52) u116 116),Z3792,Z3792⟩⟩,⟨⟨(R u65 Z853 65),(R Z4845 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5441,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u127 Z2865 127),(R Z6841 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4350,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5015 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2162 u44 44),Z5594,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3357,Z7104,Z3357,Z3357⟩⟩,⟨⟨(R Z461 u26 26),(R Z4580 u106 106),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1393 u123 123),(R Z5125 u84 84),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u107 Z2440 107),(R Z5771 u106 106),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3619,Z7400,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4760 u76 76) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),(R Z5251 u22 22),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2661 u116 116) u123 123),Z6732,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3833,Z7705,Z3833,Z3833⟩⟩,⟨⟨Z917,(R Z4890 u76 76),Z917,Z917⟩,⟨(R u38 Z1925 38),Z5485,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6888,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩,Z4099⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4400,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1210,Z5044,Z1210,Z1210⟩,⟨Z2302,Z5635,Z2302,Z2302⟩,⟨Z3437,Z7185,Z3437,Z3437⟩⟩,⟨⟨Z548,Z4666,Z548,Z548⟩,⟨Z1472,(R Z5166 u84 84),Z1472,Z1472⟩,⟨(R u108 Z2487 108),Z5825,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3707,Z7463,Z3707,Z3707⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4781 u22 22) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u38 Z1718 38),(R Z5288 u22 22),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R Z2766 u125 125),Z6761,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3875,(R (R (R Z7761 u28 28) u52 52) u116 116),Z3875,Z3875⟩⟩,⟨⟨Z976,(R Z4916 u84 84),Z976,Z976⟩,⟨(R u7 Z1992 7),Z5506,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2948 57),Z6923,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4158 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4168 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4923 u22 22),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2010 71),Z5515,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6934,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z247,Z4414,Z247,Z247⟩,⟨(R (R Z1231 u72 72) u84 84),Z5052,(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z2318,Z5641,Z2318,Z2318⟩,⟨Z3454,Z7199,Z3454,Z3454⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4677,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5174 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2504 u128 128),Z5835,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3715,Z7474,Z3715,Z3715⟩⟩,⟨⟨Z764,(R Z4805 u76 76),Z764,Z764⟩,⟨(R u38 Z1729 38),(R Z5294 u22 22),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2772,Z6770,Z2772,Z2772⟩,⟨Z3881,(R (R Z7789 u52 52) u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4214 u22 22) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1074,Z4962,Z1074,Z1074⟩,⟨Z2047,(R Z5548 u106 106),Z2047,Z2047⟩,⟨(R u62 Z3182 62),(R (R Z7020 u52 52) u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z4464,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u90 Z1316 90),(R Z5090 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u62 Z2358 62),Z5683,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3515,Z7269,Z3515,Z3515⟩⟩,⟨⟨Z646,Z4704,Z646,Z646⟩,⟨Z1585,(R Z5215 u22 22),Z1585,Z1585⟩,⟨(R u121 Z2548 121),Z5864,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3764,(R (R Z7550 u52 52) u116 116),Z3764,Z3764⟩⟩,⟨⟨(R (R Z809 u72 72) u76 76),(R (R Z4828 u76 76) u106 106),(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,⟨Z1794,Z5424,Z1794,Z1794⟩,⟨Z2828,(R Z6808 u28 28),Z2828,Z2828⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4248 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1128 u94 94),Z4989,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2105 u43 43),Z5577,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3321,Z7070,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z421 65),Z4506,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1366 u28 28),(R Z5111 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2427 u43 43) u63 63),Z5703,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3595,(R (R Z7305 u52 52) u116 116),Z3595,Z3595⟩⟩,⟨⟨Z687,(R Z4745 u76 76),Z687,Z687⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5235 u22 22),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2612 u116 116) u122 122),(R (R (R Z6561 u28 28) u52 52) u116 116),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3808,(R (R Z7625 u52 52) u116 116),Z3808,Z3808⟩⟩,⟨⟨Z868,(R (R Z4864 u76 76) u106 106),Z868,Z868⟩,⟨(R u108 Z1859 108),Z5451,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2878,Z6860,Z2878,Z2878⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨Z162,Z4360,Z162,Z162⟩,⟨(R u71 Z1172 71),Z5029,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5611 u106 106),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3386,(R (R Z7150 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z496,Z4631,Z496,Z496⟩,⟨Z1447,(R Z5133 u84 84),Z1447,Z1447⟩,⟨Z2454,(R Z5777 u106 106),Z2454,Z2454⟩,⟨Z3647,Z7416,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4765 u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),(R Z5256 u22 22),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2729,Z6745,Z2729,Z2729⟩,⟨Z3858,(R (R Z7721 u52 52) u116 116),Z3858,Z3858⟩⟩,⟨⟨Z938,(R Z4899 u76 76),Z938,Z938⟩,⟨(R u38 Z1936 38),Z5491,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u57 Z2937 57),Z6895,(R u57 Z2937 57),(R u57 Z2937 57)⟩,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4180 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1044 u22 22),(R Z4931 u22 22),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u71 Z2018 71),(R Z5522 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),Z6940,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4432 u106 106),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1235,(R (R Z5060 u22 22) u84 84),Z1235,Z1235⟩,⟨Z2325,Z5648,Z2325,Z2325⟩,⟨Z3469,Z7220,Z3469,Z3469⟩⟩,⟨⟨Z605,Z4682,Z605,Z605⟩,⟨(R u62 Z1504 62),(R Z5179 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u57 Z2515 57),Z5841,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3738,(R Z7491 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z774,(R Z4809 u76 76),Z774,Z774⟩,⟨Z1754,(R Z5300 u22 22),Z1754,Z1754⟩,⟨(R u62 Z2783 62),Z6780,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3943,(R (R Z7806 u52 52) u116 116),Z3943,Z3943⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4226 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1106,Z4972,Z1106,Z1106⟩,⟨Z2073,Z5562,Z2073,Z2073⟩,⟨(R u62 Z3193 62),Z7040,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4476 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5096 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z5688,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3524,(R (R Z7276 u52 52) u116 116),Z3524,Z3524⟩⟩,⟨⟨Z651,Z4716,Z651,Z651⟩,⟨(R u127 Z1592 127),(R Z5219 u22 22),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2560,(R (R Z6023 u52 52) u116 116),Z2560,Z2560⟩,⟨Z3780,(R Z7578 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u1 Z823 1),(R Z4834 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1805 107),Z5428,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2851 u63 63),Z6822,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4004 u76 76)⟩⟩,⟨⟨⟨Z88,Z4322,Z88,Z88⟩,⟨(R u7 Z1137 7),Z4996,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),Z5582,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3335,Z7074,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z430 65),(R Z4564 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,(R (R Z5117 u84 84) u106 106),Z1375,Z1375⟩,⟨(R u107 Z2432 107),(R Z5763 u106 106),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3611,Z7365,Z3611,Z3611⟩⟩,⟨⟨Z696,(R Z4749 u76 76),Z696,Z696⟩,⟨Z1640,(R Z5241 u22 22),Z1640,Z1640⟩,⟨(R Z2635 u52 52),Z6715,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3826,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3826,Z3826⟩⟩,⟨⟨Z897,(R Z4879 u76 76),Z897,Z897⟩,⟨(R u38 Z1879 38),(R Z5468 u106 106),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R Z6867 u52 52) u116 116),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,Z4064⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4382 u106 106),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1189,Z5036,Z1189,Z1189⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z5615 u106 106),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3422,(R (R Z7165 u52 52) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R Z518 u43 43),Z4644,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1455,(R (R Z5149 u84 84) u106 106),Z1455,Z1455⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z5783 u106 106),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3656,Z7438,Z3656,Z3656⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4771 u22 22) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),(R (R Z5272 u22 22) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2743,Z6751,Z2743,Z2743⟩,⟨Z3862,(R Z7742 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R Z964 u84 84),(R Z4907 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1949 38),Z5496,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u57 Z2941 57),Z6902,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4124 u22 22) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4196 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1054,(R Z4935 u22 22),Z1054,Z1054⟩,⟨Z2030,Z5527,Z2030,Z2030⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6993 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4446,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5066 u22 22) u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2344 u125 125),(R Z5666 u106 106),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3489,(R (R Z7246 u52 52) u116 116),Z3489,Z3489⟩⟩,⟨⟨Z621,Z4687,Z621,Z621⟩,⟨Z1553,(R Z5185 u84 84),Z1553,Z1553⟩,⟨(R u57 Z2524 57),Z5848,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3756,Z7515,Z3756,Z3756⟩⟩,⟨⟨Z780,(R Z4814 u76 76),Z780,Z780⟩,⟨(R Z1762 u106 106),(R Z5305 u22 22),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 Z2803 126),Z6786,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨(R Z3974 u76 76),(R (R Z7817 u52 52) u116 116),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4235 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,Z4977,Z1114,Z1114⟩,⟨(R Z2081 u72 72),Z5567,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u127 Z3257 127),Z7050,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z343 7),Z4489,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5100 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u126 Z2384 126),Z5693,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3572,Z7294,Z3572,Z3572⟩⟩,⟨⟨Z657,(R (R Z4734 u22 22) u76 76),Z657,Z657⟩,⟨(R u127 Z1598 127),(R (R Z5225 u22 22) u106 106),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2586 u52 52),Z6329,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3786,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3786,Z3786⟩⟩,⟨⟨(R u65 Z847 65),(R Z4842 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,Z5437,Z1822,Z1822⟩,⟨(R u127 Z2859 127),Z6833,(R u127 Z2859 127),(R u127 Z2859 127)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4342,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),Z5000,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2157 u44 44),Z5591,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3352,Z7079,Z3352,Z3352⟩⟩,⟨⟨Z444,(R Z4574 u106 106),Z444,Z444⟩,⟨(R Z1390 u123 123),(R Z5122 u84 84),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u127 Z2437 127),(R Z5768 u106 106),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3616,Z7383,Z3616,Z3616⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4755 u76 76) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5245 u22 22),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2655,Z6725,Z2655,Z2655⟩,⟨Z3830,(R (R Z7680 u52 52) u116 116),Z3830,Z3830⟩⟩,⟨⟨Z909,(R Z4885 u76 76),Z909,Z909⟩,⟨(R Z1921 u102 102),Z5481,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2908,(R (R Z6881 u52 52) u116 116),Z2908,Z2908⟩,(R Z4082 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4397,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1202,Z5040,Z1202,Z1202⟩,⟨(R u108 Z2285 108),Z5632,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3428,Z7175,Z3428,Z3428⟩⟩,⟨⟨(R u107 Z538 107),Z4655,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1469,(R (R Z5154 u84 84) u106 106),Z1469,Z1469⟩,⟨(R u108 Z2481 108),Z5821,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3677,(R Z7447 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4777 u22 22) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),(R Z5285 u22 22),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2757,Z6756,Z2757,Z2757⟩,⟨Z3868,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3868,Z3868⟩⟩,⟨⟨Z969,(R Z4913 u84 84),Z969,Z969⟩,⟨(R u7 Z1986 7),Z5501,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),(R (R Z6915 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4203 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1067,Z4958,Z1067,Z1067⟩,⟨(R u38 Z2041 38),(R Z5543 u106 106),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7003,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4451,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),(R (R Z5070 u22 22) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2348,(R Z5670 u106 106),Z2348,Z2348⟩,⟨Z3505,Z7262,Z3505,Z3505⟩⟩,⟨⟨Z631,Z4698,Z631,Z631⟩,⟨(R Z1578 u63 63),(R Z5209 u22 22),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2541 121),Z5857,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3760,Z7539,Z3760,Z3760⟩⟩,⟨⟨Z800,(R Z4822 u76 76),Z800,Z800⟩,⟨(R Z1787 u43 43),Z5418,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u126 Z2816 126),Z6799,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z3982 u22 22) u76 76),(R (R Z7830 u52 52) u116 116),(R (R Z3982 u22 22) u76 76),(R (R Z3982 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4240 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1123 u94 94),Z4985,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2091 57),Z5572,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7059,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4498,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1362 u28 28),(R Z5107 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2403,Z5698,Z2403,Z2403⟩,⟨Z3589,Z7299,Z3589,Z3589⟩⟩,⟨⟨Z679,(R Z4739 u76 76),Z679,Z679⟩,⟨Z1620,(R Z5230 u22 22),Z1620,Z1620⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R Z6443 u52 52) u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3801,Z7613,Z3801,Z3801⟩⟩,⟨⟨(R u65 Z854 65),(R Z4846 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z1846 108),(R Z5444 u106 106),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u127 Z2866 127),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4352,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5016 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5595,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3373,(R (R Z7105 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u90 Z472 90),(R Z4582 u106 106),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u90 Z1421 90),(R (R Z5128 u84 84) u106 106),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u127 Z2441 127),(R Z5772 u106 106),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3620,Z7404,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4761 u76 76) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1668 1),(R Z5252 u22 22),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2663 u116 116) u123 123),Z6733,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,⟨Z3835,(R (R Z7710 u52 52) u116 116),Z3835,Z3835⟩⟩,⟨⟨Z919,(R Z4891 u76 76),Z919,Z919⟩,⟨(R u38 Z1928 38),Z5486,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6889,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,Z4100⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4403,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1212,Z5045,Z1212,Z1212⟩,⟨Z2306,Z5636,Z2306,Z2306⟩,⟨Z3439,Z7189,Z3439,Z3439⟩⟩,⟨⟨Z551,Z4668,Z551,Z551⟩,⟨Z1484,(R Z5169 u84 84),Z1484,Z1484⟩,⟨(R u108 Z2491 108),Z5826,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3708,Z7465,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4782 u22 22) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1720,(R Z5289 u22 22),Z1720,Z1720⟩,⟨(R Z2767 u125 125),(R (R Z6762 u52 52) u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3876,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3876,Z3876⟩⟩,⟨⟨Z982,(R Z4917 u84 84),Z982,Z982⟩,⟨(R u7 Z1995 7),Z5509,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z6924,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4162 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4170 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,(R Z4924 u22 22),Z1023,Z1023⟩,⟨(R u71 Z2012 71),Z5516,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6937,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z268 u22 22),Z4416,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1232 u72 72),Z5054,(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨Z2319,Z5644,Z2319,Z2319⟩,⟨Z3455,(R (R Z7200 u52 52) u116 116),Z3455,Z3455⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4678,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5175 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2507,Z5838,Z2507,Z2507⟩,⟨Z3733,(R (R Z7481 u52 52) u116 116),Z3733,Z3733⟩⟩,⟨⟨Z765,(R Z4806 u76 76),Z765,Z765⟩,⟨(R u38 Z1730 38),(R Z5295 u22 22),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u62 Z2774 62),Z6772,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨(R Z3895 u76 76),Z7800,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4216 u22 22) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1075,Z4963,Z1075,Z1075⟩,⟨Z2050,(R Z5549 u106 106),Z2050,Z2050⟩,⟨(R u62 Z3183 62),(R (R Z7029 u52 52) u116 116),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4473 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1317 90),(R (R Z5092 u84 84) u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u62 Z2360 62),Z5684,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3517,(R (R Z7270 u52 52) u116 116),Z3517,Z3517⟩⟩,⟨⟨Z647,Z4710,Z647,Z647⟩,⟨(R u127 Z1586 127),(R Z5216 u22 22),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u121 Z2550 121),Z5866,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3775,(R (R Z7559 u52 52) u116 116),Z3775,Z3775⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z4830 u76 76),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u107 Z1796 107),Z5425,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2829,Z6811,Z2829,Z2829⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4314,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,(R Z4992 u106 106),Z1129,Z1129⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5578,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3322,Z7071,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z422 65),(R Z4558 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1369,(R Z5112 u84 84),Z1369,Z1369⟩,⟨(R u107 Z2428 107),Z5705,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3596,Z7327,Z3596,Z3596⟩⟩,⟨⟨Z689,(R Z4746 u76 76),Z689,Z689⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5237 u22 22) u106 106),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2613,(R (R (R Z6563 u28 28) u52 52) u116 116),Z2613,Z2613⟩,⟨Z3818,(R (R Z7630 u52 52) u116 116),Z3818,Z3818⟩⟩,⟨⟨Z880,(R (R Z4866 u76 76) u106 106),Z880,Z880⟩,⟨(R u108 Z1862 108),Z5452,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2888,(R (R Z6861 u52 52) u116 116),Z2888,Z2888⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨Z163,Z4362,Z163,Z163⟩,⟨(R u71 Z1174 71),Z5030,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5612 u106 106),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3388,Z7153,Z3388,Z3388⟩⟩,⟨⟨Z499,Z4638,Z499,Z499⟩,⟨Z1449,(R Z5134 u84 84),Z1449,Z1449⟩,⟨Z2463,(R Z5779 u106 106),Z2463,Z2463⟩,⟨Z3649,Z7420,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4766 u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),(R (R Z5269 u22 22) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2735,(R (R Z6746 u52 52) u116 116),Z2735,Z2735⟩,⟨Z3859,(R (R Z7725 u52 52) u116 116),Z3859,Z3859⟩⟩,⟨⟨Z940,(R Z4901 u76 76),Z940,Z940⟩,⟨(R u38 Z1937 38),Z5492,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z2938 57),Z6896,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4182 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1046 u22 22),(R Z4932 u22 22),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u71 Z2019 71),Z5524,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),Z6941,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4438,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u57 Z1248 57),(R (R Z5061 u22 22) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2332,Z5650,Z2332,Z2332⟩,⟨Z3470,Z7222,Z3470,Z3470⟩⟩,⟨⟨Z609,Z4684,Z609,Z609⟩,⟨(R u62 Z1510 62),(R Z5180 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2518 57),Z5844,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3739,Z7494,Z3739,Z3739⟩⟩,⟨⟨Z776,(R Z4810 u76 76),Z776,Z776⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5301 u22 22),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u62 (R u38 Z2786 38) 62),Z6782,(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩,⟨Z3947,Z7809,Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4228 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1108,Z4973,Z1108,Z1108⟩,⟨(R (R Z2078 u72 72) u102 102),Z5563,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7042,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4482,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5097 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u62 Z2367 62),Z5689,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3545,Z7278,Z3545,Z3545⟩⟩,⟨⟨Z652,Z4722,Z652,Z652⟩,⟨(R u127 Z1594 127),(R Z5220 u22 22),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2581 u52 52),Z6307,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3782,Z7581,Z3782,Z3782⟩⟩,⟨⟨(R u65 Z840 65),(R Z4835 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,Z5429,Z1814,Z1814⟩,⟨Z2852,(R Z6829 u28 28),Z2852,Z2852⟩,(R (R Z4010 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4330 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),Z4997,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),Z5584,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3337,Z7075,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z431 65),(R Z4566 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,(R Z5119 u84 84),Z1378,Z1378⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z5764 u106 106),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3613,Z7367,Z3613,Z3613⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4751 u22 22) u76 76) u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1649,(R Z5242 u22 22),Z1649,Z1649⟩,⟨(R Z2638 u52 52),Z6716,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3827,(R (R Z7665 u52 52) u116 116),Z3827,Z3827⟩⟩,⟨⟨(R u90 Z899 90),(R Z4881 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1914,(R Z5469 u106 106),Z1914,Z1914⟩,⟨(R Z2902 u64 64),Z6869,(R Z2902 u64 64),(R Z2902 u64 64)⟩,Z4066⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4390,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1199,Z5037,Z1199,Z1199⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5626,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3424,(R (R Z7170 u52 52) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R Z519 u43 43),Z4650,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1459,(R (R Z5150 u84 84) u106 106),Z1459,Z1459⟩,⟨(R Z2478 u64 64),(R Z5784 u106 106),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3658,(R (R Z7442 u52 52) u116 116),Z3658,Z3658⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4772 u22 22) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),(R (R Z5273 u22 22) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2744,Z6753,Z2744,Z2744⟩,⟨Z3863,(R Z7743 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R Z966 u84 84),(R Z4908 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1950 38),Z5497,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u57 Z2942 57),Z6909,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4200 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1056,Z4952,Z1056,Z1056⟩,⟨(R u38 Z2033 38),Z5528,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6995 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4447,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5067 u22 22) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2345 u125 125),(R Z5667 u106 106),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3498,(R Z7248 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z626,Z4688,Z626,Z626⟩,⟨Z1554,(R Z5188 u84 84),Z1554,Z1554⟩,⟨(R u57 Z2525 57),Z5850,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3757,Z7516,Z3757,Z3757⟩⟩,⟨⟨Z787,(R (R Z4816 u76 76) u106 106),Z787,Z787⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5307 u22 22),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u126 Z2807 126),Z6790,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨(R Z3976 u76 76),(R (R Z7821 u52 52) u116 116),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4237 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1115,Z4979,Z1115,Z1115⟩,⟨(R (R Z2082 u72 72) u102 102),Z5568,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R Z7051 u52 52) u116 116),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4490,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,(R Z5102 u84 84),Z1341,Z1341⟩,⟨(R u126 Z2390 126),Z5694,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3574,Z7295,Z3574,Z3574⟩⟩,⟨⟨Z663,(R Z4736 u76 76),Z663,Z663⟩,⟨Z1600,(R Z5227 u22 22),Z1600,Z1600⟩,⟨Z2592,(R (R Z6343 u52 52) u116 116),Z2592,Z2592⟩,⟨Z3787,Z7605,Z3787,Z3787⟩⟩,⟨⟨(R u65 Z849 65),(R Z4843 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,Z5438,Z1825,Z1825⟩,⟨(R u127 Z2860 127),(R (R Z6837 u52 52) u116 116),(R u127 Z2860 127),(R u127 Z2860 127)⟩,(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4346,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5013 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2159 u44 44),Z5592,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3353,(R (R Z7080 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z453,(R Z4576 u106 106),Z453,Z453⟩,⟨(R Z1391 u123 123),(R Z5123 u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u107 Z2438 107),(R Z5769 u106 106),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3617,(R (R Z7390 u52 52) u116 116),Z3617,Z3617⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4756 u76 76) u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5248 u22 22) u106 106),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2658,Z6726,Z2658,Z2658⟩,⟨Z3831,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3831,Z3831⟩⟩,⟨⟨(R u90 Z910 90),(R Z4886 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1922 u102 102),Z5482,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2914,(R (R Z6883 u52 52) u116 116),Z2914,Z2914⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4398,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1203 u22 22),Z5042,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u108 (R (R Z2294 u76 76) u106 106) 108),Z5633,(R u108 (R (R Z2294 u76 76) u106 106) 108),(R u108 (R (R Z2294 u76 76) u106 106) 108)⟩,⟨Z3430,Z7179,Z3430,Z3430⟩⟩,⟨⟨(R Z540 u76 76),Z4658,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1470,(R (R Z5155 u84 84) u106 106),Z1470,Z1470⟩,⟨Z2482,Z5823,Z2482,Z2482⟩,⟨Z3699,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3699,Z3699⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4778 u22 22) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,(R Z5286 u22 22),Z1706,Z1706⟩,⟨Z2758,Z6757,Z2758,Z2758⟩,⟨Z3873,(R Z7754 u28 28),Z3873,Z3873⟩⟩,⟨⟨Z971,(R Z4914 u84 84),Z971,Z971⟩,⟨(R u7 Z1987 7),Z5503,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),Z6919,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4204 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1070,Z4959,Z1070,Z1070⟩,⟨(R u38 Z2042 38),(R Z5544 u106 106),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7009,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4454,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),(R (R Z5071 u22 22) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2351 62),Z5680,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3509,Z7265,Z3509,Z3509⟩⟩,⟨⟨Z632,Z4699,Z632,Z632⟩,⟨Z1581,(R Z5210 u22 22),Z1581,Z1581⟩,⟨(R u121 Z2542 121),Z5858,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3761,Z7541,Z3761,Z3761⟩⟩,⟨⟨(R (R Z805 u72 72) u76 76),(R Z4823 u76 76),(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨Z1788,Z5419,Z1788,Z1788⟩,⟨(R Z2821 u102 102),Z6800,(R Z2821 u102 102),(R Z2821 u102 102)⟩,⟨(R Z3990 u76 76),(R (R Z7835 u52 52) u116 116),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4242 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1124 u94 94),Z4986,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2093 57),Z5573,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7060,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u1 Z405 1),Z4500,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1363 u28 28),(R Z5108 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2405,Z5699,Z2405,Z2405⟩,⟨Z3591,Z7300,Z3591,Z3591⟩⟩,⟨⟨Z682,(R (R Z4741 u76 76) u106 106),Z682,Z682⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5231 u22 22),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6495 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3803,(R (R Z7616 u52 52) u116 116),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z856 65),(R Z4847 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1849 108),Z5446,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u127 Z2868 127),Z6849,(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z4031 u76 76)⟩⟩,⟨⟨⟨Z141,Z4354,Z141,Z141⟩,⟨(R u71 Z1167 71),(R Z5017 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5596,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3382,(R (R Z7126 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u90 Z483 90),(R Z4584 u106 106),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u90 Z1424 90),(R Z5130 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u127 Z2443 127),(R Z5774 u106 106),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3642,(R (R Z7409 u52 52) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4762 u76 76) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1669 1),(R Z5253 u22 22),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2664 u116 116) u123 123),Z6737,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,⟨Z3837,Z7713,Z3837,Z3837⟩⟩,⟨⟨Z922,(R Z4892 u76 76),Z922,Z922⟩,⟨(R u38 Z1930 38),Z5488,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2928 u128 128),Z6892,(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4102⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4408,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1217,Z5048,Z1217,Z1217⟩,⟨Z2310,Z5638,Z2310,Z2310⟩,⟨Z3441,Z7191,Z3441,Z3441⟩⟩,⟨⟨Z557,Z4674,Z557,Z557⟩,⟨Z1485,(R Z5170 u84 84),Z1485,Z1485⟩,⟨(R u108 Z2493 108),Z5829,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3710,(R (R Z7466 u52 52) u116 116),Z3710,Z3710⟩⟩,⟨⟨Z754,(R Z4800 u76 76),Z754,Z754⟩,⟨(R u38 Z1723 38),(R Z5290 u22 22),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2769 u125 125),Z6763,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3877,(R (R Z7774 u52 52) u116 116),Z3877,Z3877⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z4918 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1996 7),(R Z5511 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),Z6925,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4164 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4172 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1038,(R (R Z4927 u22 22) u106 106),Z1038,Z1038⟩,⟨(R u71 Z2013 71),Z5518,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6938,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z290,Z4422,Z290,Z290⟩,⟨(R (R Z1233 u72 72) u84 84),(R (R Z5058 u22 22) u84 84),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨Z2320,Z5645,Z2320,Z2320⟩,⟨Z3456,(R Z7217 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z599,Z4679,Z599,Z599⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5176 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2509 57),Z5839,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3735,(R (R Z7486 u52 52) u116 116),Z3735,Z3735⟩⟩,⟨⟨Z770,(R Z4807 u76 76),Z770,Z770⟩,⟨(R u38 Z1731 38),(R Z5296 u22 22),(R u38 Z1731 38),(R u38 Z1731 38)⟩,⟨(R u62 Z2777 62),(R (R Z6777 u52 52) u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨(R Z3903 u84 84),(R (R Z7801 u52 52) u116 116),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4222 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1103,Z4964,Z1103,Z1103⟩,⟨Z2062,Z5559,Z2062,Z2062⟩,⟨(R u62 Z3191 62),Z7037,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4474 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 Z1322 90),(R Z5094 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z5685,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3519,Z7273,Z3519,Z3519⟩⟩,⟨⟨Z649,Z4712,Z649,Z649⟩,⟨(R u127 Z1588 127),(R Z5217 u22 22),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u121 Z2551 121),Z5869,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3776,(R (R Z7564 u52 52) u116 116),Z3776,Z3776⟩⟩,⟨⟨(R u1 Z814 1),(R Z4831 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1799 107),Z5426,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2831,Z6813,Z2831,Z2831⟩,(R Z4000 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4316,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),Z4994,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5579,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3326,(R Z7072 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z424 65),(R Z4560 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1372,(R Z5113 u84 84),Z1372,Z1372⟩,⟨(R u127 Z2430 127),(R Z5761 u106 106),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3598,(R (R Z7330 u52 52) u116 116),Z3598,Z3598⟩⟩,⟨⟨Z691,(R Z4747 u76 76),Z691,Z691⟩,⟨Z1637,(R Z5239 u22 22),Z1637,Z1637⟩,⟨Z2632,Z6611,Z2632,Z2632⟩,⟨Z3823,(R (R Z7632 u52 52) u116 116),Z3823,Z3823⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z4876 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z1867 u116 116),(R Z5466 u106 106),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2894,Z6864,Z2894,Z2894⟩,(R Z4056 u22 22)⟩⟩,⟨⟨⟨Z164,Z4364,Z164,Z164⟩,⟨(R u71 Z1175 71),Z5033,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2226 107),(R Z5613 u106 106),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3390,(R (R Z7156 u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z514,Z4640,Z514,Z514⟩,⟨Z1450,(R Z5135 u84 84),Z1450,Z1450⟩,⟨Z2469,(R Z5780 u106 106),Z2469,Z2469⟩,⟨Z3651,(R (R Z7421 u52 52) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4769 u22 22) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),(R (R Z5270 u22 22) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2740,Z6748,Z2740,Z2740⟩,⟨Z3860,(R (R Z7732 u52 52) u116 116),Z3860,Z3860⟩⟩,⟨⟨Z941,(R (R Z4904 u22 22) u84 84),Z941,Z941⟩,⟨(R u38 Z1945 38),Z5494,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u57 Z2939 57),(R (R Z6899 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4184 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1051,(R Z4933 u22 22),Z1051,Z1051⟩,⟨(R u71 Z2022 71),Z5525,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3071,(R (R Z6969 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z317 7),Z4442,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1250 57),(R (R (R Z5063 u22 22) u84 84) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2334,(R Z5664 u106 106),Z2334,Z2334⟩,⟨Z3471,Z7224,Z3471,Z3471⟩⟩,⟨⟨Z615,Z4685,Z615,Z615⟩,⟨(R u62 Z1516 62),(R Z5181 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u57 Z2521 57),Z5845,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3752,(R (R Z7499 u52 52) u116 116),Z3752,Z3752⟩⟩,⟨⟨Z777,(R Z4811 u76 76),Z777,Z777⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5303 u22 22),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6783 u28 28),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3955,(R (R Z7810 u52 52) u116 116),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4232 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1109,Z4975,Z1109,Z1109⟩,⟨(R (R Z2079 u72 72) u102 102),Z5564,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u126 Z3207 126),(R Z7043 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4484,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5098 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z5690,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3546,(R (R Z7285 u52 52) u116 116),Z3546,Z3546⟩⟩,⟨⟨Z653,Z4724,Z653,Z653⟩,⟨(R u127 Z1595 127),(R Z5222 u22 22),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2582 u52 52),(R Z6309 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3783,(R (R Z7586 u52 52) u116 116),Z3783,Z3783⟩⟩,⟨⟨(R u65 Z843 65),(R Z4836 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R Z5433 u106 106),Z1818,Z1818⟩,⟨(R u127 Z2853 127),Z6831,(R u127 Z2853 127),(R u127 Z2853 127)⟩,(R (R Z4012 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4332 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),Z4998,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2141,(R Z5588 u106 106),Z2141,Z2141⟩,⟨Z3339,Z7076,Z3339,Z3339⟩⟩,⟨⟨Z436,(R Z4570 u106 106),Z436,Z436⟩,⟨Z1379,(R Z5120 u84 84),Z1379,Z1379⟩,⟨(R u107 Z2434 107),(R Z5765 u106 106),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3614,(R (R Z7375 u52 52) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4753 u76 76) u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5243 u22 22),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2651,Z6723,Z2651,Z2651⟩,⟨Z3828,Z7668,Z3828,Z3828⟩⟩,⟨⟨(R u90 Z907 90),(R Z4883 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1919 u102 102),(R Z5470 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2904 u52 52) u64 64),(R (R Z6872 u52 52) u116 116),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,Z4068⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4394,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1200,Z5038,Z1200,Z1200⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5629,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3425,Z7173,Z3425,Z3425⟩⟩,⟨⟨Z531,Z4652,Z531,Z531⟩,⟨Z1461,(R (R Z5151 u84 84) u106 106),Z1461,Z1461⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5786 u106 106),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3672,(R Z7444 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4774 u22 22) u76 76) u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),(R (R Z5274 u22 22) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2748,(R Z6754 u28 28),Z2748,Z2748⟩,⟨Z3864,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3864,Z3864⟩⟩,⟨⟨(R Z967 u84 84),(R Z4909 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,Z5499,Z1977,Z1977⟩,⟨(R u57 Z2943 57),Z6911,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4201 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1058,Z4953,Z1058,Z1058⟩,⟨Z2035,Z5529,Z2035,Z2035⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z6996 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4448,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5068 u22 22) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2346 u125 125),(R Z5668 u106 106),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3500,(R Z7250 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z628,Z4695,Z628,Z628⟩,⟨Z1559,(R Z5190 u84 84),Z1559,Z1559⟩,⟨(R u121 Z2535 121),Z5854,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3758,(R (R Z7520 u52 52) u116 116),Z3758,Z3758⟩⟩,⟨⟨Z788,(R Z4819 u76 76),Z788,Z788⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5308 u22 22),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u126 Z2809 126),(R (R Z6791 u52 52) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R (R Z3978 u76 76) u84 84),Z7824,(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4238 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1118,(R Z4981 u106 106),Z1118,Z1118⟩,⟨Z2083,Z5569,Z2083,Z2083⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7055,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4491,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R Z5103 u84 84),Z1358,Z1358⟩,⟨(R (R Z2396 u102 102) u106 106),Z5695,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3575,(R Z7297 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z675,(R Z4737 u76 76),Z675,Z675⟩,⟨Z1606,(R Z5228 u22 22),Z1606,Z1606⟩,⟨Z2596,Z6345,Z2596,Z2596⟩,⟨Z3789,Z7607,Z3789,Z3789⟩⟩,⟨⟨(R u65 Z851 65),(R Z4844 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,Z5439,Z1831,Z1831⟩,⟨(R u127 Z2862 127),(R Z6839 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4348,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5014 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2161,Z5593,Z2161,Z2161⟩,⟨Z3355,Z7102,Z3355,Z3355⟩⟩,⟨⟨Z455,(R Z4578 u106 106),Z455,Z455⟩,⟨(R Z1392 u123 123),(R Z5124 u84 84),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z5770 u106 106),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3618,Z7398,Z3618,Z3618⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4758 u76 76) u84 84) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,(R Z5250 u22 22),Z1659,Z1659⟩,⟨(R (R Z2660 u116 116) u123 123),(R (R Z6729 u52 52) u116 116),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,⟨Z3832,Z7698,Z3832,Z3832⟩⟩,⟨⟨(R Z913 u84 84),(R Z4887 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1923,Z5484,Z1923,Z1923⟩,⟨Z2920,Z6884,Z2920,Z2920⟩,Z4090⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4399,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1205 u22 22),Z5043,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2295,Z5634,Z2295,Z2295⟩,⟨Z3433,Z7183,Z3433,Z3433⟩⟩,⟨⟨Z547,Z4662,Z547,Z547⟩,⟨Z1471,(R Z5165 u84 84),Z1471,Z1471⟩,⟨(R u108 Z2485 108),Z5824,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3706,Z7461,Z3706,Z3706⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4780 u22 22) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,(R Z5287 u22 22),Z1712,Z1712⟩,⟨Z2761,Z6759,Z2761,Z2761⟩,⟨Z3874,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3874,Z3874⟩⟩,⟨⟨Z973,(R Z4915 u84 84),Z973,Z973⟩,⟨(R u7 Z1990 7),Z5504,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),Z6920,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4150 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4206 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1072,Z4960,Z1072,Z1072⟩,⟨(R u38 Z2044 38),(R Z5545 u106 106),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7014 u52 52) u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4458,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1279 121),(R Z5088 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2354 62),Z5681,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3510,Z7266,Z3510,Z3510⟩⟩,⟨⟨Z635,Z4700,Z635,Z635⟩,⟨Z1582,(R (R Z5212 u22 22) u106 106),Z1582,Z1582⟩,⟨(R u121 Z2544 121),Z5860,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3762,(R (R Z7544 u52 52) u116 116),Z3762,Z3762⟩⟩,⟨⟨(R (R Z806 u72 72) u76 76),(R Z4824 u76 76),(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨(R Z1791 u43 43),(R Z5421 u106 106),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2825,(R (R Z6804 u52 52) u116 116),Z2825,Z2825⟩,⟨(R Z3992 u76 76),(R (R Z7842 u52 52) u116 116),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4244 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1126 u94 94),Z4987,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2100 57),Z5574,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3318,Z7061,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z415 65),Z4502,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),(R Z5109 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2423 u43 43),Z5700,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3593,Z7302,Z3593,Z3593⟩⟩,⟨⟨Z683,(R Z4743 u76 76),Z683,Z683⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5232 u22 22),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z6525 u52 52) u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3805,Z7618,Z3805,Z3805⟩⟩,⟨⟨Z859,(R (R Z4861 u76 76) u106 106),Z859,Z859⟩,⟨(R u108 Z1853 108),Z5448,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u127 Z2869 127),Z6857,(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨Z155,Z4356,Z155,Z155⟩,⟨(R u71 Z1169 71),(R Z5018 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5609 u106 106),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3384,Z7146,Z3384,Z3384⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4622,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u90 Z1433 90),(R Z5131 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z5775 u106 106),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3644,Z7412,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4763 u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z5254 u22 22),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2665 u123 123),(R Z6738 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3840,(R (R Z7716 u52 52) u116 116),Z3840,Z3840⟩⟩,⟨⟨Z924,(R Z4896 u76 76),Z924,Z924⟩,⟨(R u38 Z1931 38),Z5489,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6893,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,Z4103⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4410,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1223,Z5049,Z1223,Z1223⟩,⟨Z2313,Z5639,Z2313,Z2313⟩,⟨Z3445,(R Z7192 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4675,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1487,(R Z5172 u84 84),Z1487,Z1487⟩,⟨Z2495,Z5830,Z2495,Z2495⟩,⟨Z3712,Z7469,Z3712,Z3712⟩⟩,⟨⟨Z758,(R Z4801 u76 76),Z758,Z758⟩,⟨(R u38 Z1724 38),(R Z5292 u22 22),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2770 u125 125),Z6764,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3878,Z7777,Z3878,Z3878⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z4919 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1997 7),Z5513,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z6926,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4166 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32175 ok32175)
