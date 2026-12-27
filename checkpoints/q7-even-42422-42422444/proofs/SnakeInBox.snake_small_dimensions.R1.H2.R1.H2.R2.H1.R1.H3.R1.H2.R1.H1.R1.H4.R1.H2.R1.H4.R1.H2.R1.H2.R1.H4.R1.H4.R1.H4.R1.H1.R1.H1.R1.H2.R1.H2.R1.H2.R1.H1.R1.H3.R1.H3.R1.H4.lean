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
private def s37119 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506557) (lf 7453376408669798318116) (lf 90117)) (node (lf 1368103) (lf 109956800512024) (lf 1368103) (lf 1368103)) (node (lf 5436432397) (lf 1026926274868314176) (lf 5436432397) (lf 5436432397)) (node (lf 13503521126143666798638) (lf 6493929530858903093260) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 9195012228) (lf 109960223064104) (lf 8191237171017337569328) (lf 9195012228)) (node (lf 1433767) (lf 8633941003393546321948) (lf 1433767) (lf 1433767)) (node (lf 102762974726246480931749908) (lf 1117015860944044116) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 25233924212) (lf 6272586620770541846548) (lf 25233924212) (lf 25233924212))) (node (node (lf 46730922074131) (lf 1080969472745799744) (lf 46730922074131) (lf 46730922074131)) (node (lf 94905178115550791936065562) (lf 1053952271081603112) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14967070927) (lf 101166881923120) (lf 14967070927) (lf 14967070927)) (node (lf 3227943) (lf 7674593214670058078230) (lf 3227943) (lf 3227943))) (node (node (lf 121506572181645) (lf 1080990363466727526) (lf 121506572181645) (lf 121506572181645)) (node (lf 6778560517) (lf 8855446061760190873654) (lf 6778560517) (lf 6778560517)) (node (lf 61029808136231) (lf 1044923083607244808) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440987) (lf 7453223284083444187168) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1204359) (lf 9328459800) (lf 882806693175001126) (lf 1204359)) (node (lf 26940786663461) (lf 1080983764853276696) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731147) (lf 8486529200181396406336) (lf 7449731147) (lf 7449731147)) (node (lf 62129856716849) (lf 7231844329804901122060) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 106501) (lf 136348770959400) (lf 127556503666756) (lf 106501)) (node (lf 16107577518) (lf 8265123215508996046876) (lf 16107577518) (lf 16107577518)) (node (lf 1794139) (lf 9150612001129799385178) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 7453223277486374420500) (lf 3195139) (lf 3195139))) (node (node (lf 10256632915856606773254) (lf 1035937874518523976) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1581239) (lf 1080987063388209192) (lf 1581239) (lf 1581239)) (node (lf 15101321425) (lf 6051162634893771505672) (lf 15101321425) (lf 15101321425)) (node (lf 3522861) (lf 7453367393773962166294) (lf 3522861) (lf 3522861))) (node (node (lf 14966595743) (lf 981870486713761816) (lf 14966595743) (lf 14966595743)) (node (lf 12027736546106338197510) (lf 8412580091001303466042) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1044962122311188646) (lf 7453250292487068925960) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3375461) (lf 7305703374689027883040) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630683653) (lf 128651921014808) (lf 8191264187117543702566) (lf 4630683653)) (node (lf 837765199679471754) (lf 864776894657396764) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62128917192783) (lf 1117002666804412488) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367919587504) (lf 1044928581433901068) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1695879) (lf 1053942377691824182) (lf 8191246189211708604484) (lf 1695879)) (node (lf 12013838485) (lf 864791188308672552) (lf 12013838485) (lf 12013838485)) (node (lf 999920078253801626) (lf 9150621013826612281444) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326217) (lf 7305793440084505690132) (lf 3326217) (lf 3326217))) (node (node (lf 85231410240267290920763402) (lf 128652189450324) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1441187618913386528) (lf 8633913996089433210934) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15504023779) (lf 7231790284410349322248) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 6493974574551758274586) (lf 3440961) (lf 3440961))) (node (node (lf 53330676293657) (lf 128649974317080) (lf 53330676293657) (lf 53330676293657)) (node (lf 110514274869385) (lf 1053944574500307002) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117020816129425608) (lf 7453367386077380771848) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539307) (lf 7453376406470775062560) (lf 3539307) (lf 3539307)))) (node (node (node (lf 581639) (lf 981870489734168604) (lf 1044942877098541098) (lf 581639)) (node (lf 1351112876378849292) (lf 9150404801462079504412) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 1728595) (lf 8634112164368642523208) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 1044943974596919308) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 1053944576715079738) (lf 1071984268219891786) (lf 1543675923)) (node (lf 101717107859607) (lf 1080966172666970152) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 792721503602212896) (lf 15101304989) (lf 15101304989)) (node (lf 3326231) (lf 6493974572352735019030) (lf 3326231) (lf 3326231))) (node (node (lf 18143888236565) (lf 1026943869403299936) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 9150485880549023481910) (lf 14161584323) (lf 14161584323)) (node (lf 128108474425541) (lf 8781325793804024987656) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391821) (lf 6494019610548032061466) (lf 3391821) (lf 3391821))) (node (node (lf 11476967587) (lf 981886979388424216) (lf 11476967587) (lf 11476967587)) (node (lf 15638012041) (lf 8634112156672061128762) (lf 15638012041) (lf 15638012041)) (node (lf 1071986469458690250) (lf 5903624713299868942348) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3506547) (lf 6494019616045590200356) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 155659) (lf 85771235328007) (lf 7674755351953225105444) (lf 155659)) (node (lf 56628540153895) (lf 1053952271081603096) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436383245) (lf 1116998268757901376) (lf 5436383245) (lf 5436383245)) (node (lf 16175194347) (lf 7674521151578461880332) (lf 16175194347) (lf 16175194347))) (node (node (lf 13422895238) (lf 119855827861544) (lf 8191246178216592326704) (lf 13422895238)) (node (lf 35737416622121) (lf 8043681221830785957916) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728663) (lf 1080990361923141716) (lf 1728663) (lf 1728663)) (node (lf 1007707) (lf 7453178241490100633620) (lf 1007707) (lf 1007707))) (node (node (lf 46731190509573) (lf 109956800512007) (lf 46731190509573) (lf 46731190509573)) (node (lf 12550758555) (lf 123151745450024) (lf 12550758555) (lf 12550758555)) (node (lf 1827023) (lf 127555160989744) (lf 1827023) (lf 1827023)) (node (lf 3375401) (lf 7453250300183650320406) (lf 3375401) (lf 3375401))) (node (node (lf 990878240020267148) (lf 1080992562489983082) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125357748953282) (lf 8855464076158700388406) (lf 125357748953282) (lf 125357748953282)) (node (lf 13208400242012120989734) (lf 7453223270889304653832) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3162463) (lf 7231871362397781671968) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1335435) (lf 105562176487448) (lf 999900283486847014) (lf 1335435)) (node (lf 1333091880732508196) (lf 1053965465221333016) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14027448523) (lf 8634112159970596012096) (lf 14027448523) (lf 14027448523)) (node (lf 202317723467824) (lf 6493992581253686394892) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 9463480452) (lf 900819990092513334) (lf 999907981276201030) (lf 9463480452)) (node (lf 1466419) (lf 8486511165991677591580) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961290) (lf 9150639022727563657306) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3318163) (lf 7305658332095684329492) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 1080973870792310856) (lf 13745439023113) (lf 13745439023113)) (node (lf 1532087) (lf 1080989262411497512) (lf 1532087) (lf 1532087)) (node (lf 15101304993) (lf 7231754255613330292744) (lf 15101304993) (lf 15101304993)) (node (lf 3408183) (lf 7674737329858134196246) (lf 3408183) (lf 3408183))) (node (node (lf 1302679) (lf 1053928081825431576) (lf 1302679) (lf 1302679)) (node (lf 15503777987) (lf 9150449853951027707962) (lf 15503777987) (lf 15503777987)) (node (lf 136904835916005) (lf 7305703361494888349704) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506533) (lf 882806692772347936) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074084997) (lf 136348770959384) (lf 828759099868315690) (lf 11074084997)) (node (lf 8633913991695749628042) (lf 1026906483658653724) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583965201) (lf 8634058121173113978952) (lf 7583965201) (lf 7583965201)) (node (lf 974965) (lf 7674638245168773726220) (lf 974965) (lf 974965))) (node (node (lf 927837191354269830) (lf 1116992772475125814) (lf 8191291225207982391364) (lf 927837191354269830)) (node (lf 101167016476820) (lf 1035927976698888232) (lf 101167016476820) (lf 101167016476820)) (node (lf 6510321755) (lf 9150639029324633423974) (lf 6510321755) (lf 6510321755)) (node (lf 3260687) (lf 1044942875622146068) (lf 3260687) (lf 3260687))) (node (node (lf 102815008792731) (lf 136348770959444) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115288670369) (lf 8043645207327418089526) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772475619) (lf 8191020976244990836744) (lf 15772475619) (lf 15772475619)) (node (lf 3547567) (lf 7453205266386399789082) (lf 3547567) (lf 3547567))) (node (node (lf 106113677910173) (lf 864791188308672536) (lf 106113677910173) (lf 106113677910173)) (node (lf 15638012103) (lf 8412697184591615311930) (lf 15638012103) (lf 15638012103)) (node (lf 61030076604459) (lf 7674737322161552801800) (lf 61030076604459) (lf 61030076604459)) (node (lf 3309935) (lf 8191264183819008819232) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1630343) (lf 1026906486007955484) (lf 8191264189316566958122) (lf 1630343)) (node (lf 3288719399) (lf 8043618171436002656284) (lf 3288719399) (lf 3288719399)) (node (lf 6107586627) (lf 9150639012831959007304) (lf 6107586627) (lf 6107586627)) (node (lf 1728691) (lf 5903633724897170210836) (lf 1728691) (lf 1728691))) (node (node (lf 5570224147) (lf 1116994971498381370) (lf 5570224147) (lf 5570224147)) (node (lf 12953526455) (lf 981890277923356712) (lf 12953526455) (lf 12953526455)) (node (lf 53332690034719) (lf 127554087198752) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195163) (lf 7453205264187376533526) (lf 3195163) (lf 3195163))) (node (node (lf 85837127663781805736280084) (lf 1053965467167572064) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15235342531) (lf 1035927976699134006) (lf 15235342531) (lf 15235342531)) (node (lf 130307766132933) (lf 7305604282303086018568) (lf 130307766132933) (lf 130307766132933)) (node (lf 3539277) (lf 7453277323980437848090) (lf 3539277) (lf 3539277))) (node (node (lf 12013854883) (lf 1053944574500093976) (lf 12013854883) (lf 12013854883)) (node (lf 7181295691) (lf 9150639005135377612858) (lf 7181295691) (lf 7181295691)) (node (lf 1071985919098699946) (lf 6493920523659648335884) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3424633) (lf 7305703376888051138596) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548883) (lf 109960223064075) (lf 7453250308979743342630) (lf 548883)) (node (lf 88859811120685952419553286) (lf 123151745450008) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1495245659191148556) (lf 8634058116775067467840) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 16175194287) (lf 6272586616372495335436) (lf 16175194287) (lf 16175194287))) (node (node (lf 352267) (lf 125353386082344) (lf 8191264192615101841456) (lf 352267)) (node (lf 7583834161) (lf 8633977032190565351452) (lf 7583834161) (lf 7583834161)) (node (lf 14967005383) (lf 1117024657037197396) (lf 14967005383) (lf 14967005383)) (node (lf 761917) (lf 828750302298767380) (lf 761917) (lf 761917))) (node (node (lf 10537312389) (lf 981894678989979720) (lf 10537312389) (lf 10537312389)) (node (lf 4094124061) (lf 136347495596072) (lf 4094124061) (lf 4094124061)) (node (lf 53332555735073) (lf 114361558327376) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522857) (lf 1044931880639922198) (lf 3522857) (lf 3522857))) (node (node (lf 2214846487) (lf 1117024658043895920) (lf 2214846487) (lf 2214846487)) (node (lf 125357547602052) (lf 9150620988537844842550) (lf 125357547602052) (lf 125357547602052)) (node (lf 131407277777095) (lf 7231871349203642138632) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342687) (lf 8191102054232423186464) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597603) (lf 9060384792) (lf 7674728331454972461094) (lf 1597603)) (node (lf 1400875) (lf 1053967664244621336) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 9150639008433912496192) (lf 13893198023) (lf 13893198023)) (node (lf 132507192074449) (lf 6272640659568023879692) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 647185) (lf 981884783385329718) (lf 999910180299456586) (lf 647185)) (node (lf 1466531) (lf 8855464061865049227292) (lf 1466531) (lf 1466531)) (node (lf 122610379350227) (lf 8855464099248444571744) (lf 122610379350227) (lf 122610379350227)) (node (lf 3514795) (lf 1044926382947483668) (lf 3514795) (lf 3514795))) (node (node (lf 1261021641035644936) (lf 119856096297044) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1499295) (lf 1117021358502264872) (lf 1499295) (lf 1499295)) (node (lf 1859683) (lf 1044912088490803208) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 8191264178321450680342) (lf 3391803) (lf 3391803))) (node (node (lf 53328528793629) (lf 102258474024984) (lf 53328528793629) (lf 53328528793629)) (node (lf 40136939708425) (lf 8412616119798322495546) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 882806691161735176) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424615) (lf 999900283084193824) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221601413) (lf 819740903416971292) (lf 8781442906086034505770) (lf 13221601413)) (node (lf 4093992997) (lf 6863008536317934354460) (lf 4093992997) (lf 4093992997)) (node (lf 132505178595529) (lf 8486511190180933402696) (lf 132505178595529) (lf 132505178595529)) (node (lf 974947) (lf 936849886958714892) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 102263910203450) (lf 7674755370644922777670) (lf 5435957261)) (node (lf 30239992635415) (lf 864793387331960872) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321749) (lf 666607519896076296) (lf 6510321749) (lf 6510321749)) (node (lf 3195157) (lf 7674755343157132083220) (lf 3195157) (lf 3195157))) (node (node (lf 120409073885339) (lf 1035947770123173978) (lf 120409073885339) (lf 120409073885339)) (node (lf 5033730115) (lf 8633941017687197483062) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 6493929528659879837704) (lf 15772442787) (lf 15772442787)) (node (lf 3260743) (lf 6493992588950267789338) (lf 3260743) (lf 3260743))) (node (node (lf 105563922088092) (lf 1008906378532012056) (lf 105563922088092) (lf 105563922088092)) (node (lf 128107132035269) (lf 9150566947541339553850) (lf 128107132035269) (lf 128107132035269)) (node (lf 13355992207350703931434) (lf 7674755336560062316552) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3441009) (lf 1044957170078826528) (lf 3441009) (lf 3441009)))) (node (node (node (lf 22541666230281) (lf 1053928084040663068) (lf 882806693846089776) (lf 22541666230281)) (node (lf 7449468967) (lf 8633913981795782049820) (lf 7449468967) (lf 7449468967)) (node (lf 1728707) (lf 1035947767908483156) (lf 1728707) (lf 1728707)) (node (lf 958549) (lf 7231799298206673846292) (lf 958549) (lf 958549))) (node (node (lf 14161191059) (lf 981890280943468608) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 1053947873035026472) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321435) (lf 909818392046288934) (lf 15101321435) (lf 15101321435)) (node (lf 3440925) (lf 6493992586751244533782) (lf 3440925) (lf 3440925))) (node (node (lf 88521223397517) (lf 1117015862219309152) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 8265123229802647207990) (lf 1613893) (lf 1613893)) (node (lf 1062977070778040516) (lf 6125039683181291503624) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3375445) (lf 7674728324857902694426) (lf 3375445) (lf 3375445))) (node (node (lf 8338730055520019054755) (lf 105558753935384) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385788735498) (lf 8265042170506912530496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957302051044) (lf 7453151215494289850380) (lf 131957302051044) (lf 131957302051044)) (node (lf 3539321) (lf 882806693040783396) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1138821) (lf 136348502523915) (lf 7305703377987562766374) (lf 1138821)) (node (lf 1035923583015338118) (lf 136347495596056) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6376005711) (lf 8486511185782886891584) (lf 6376005711) (lf 6376005711)) (node (lf 16040911055) (lf 7305604284502109274124) (lf 16040911055) (lf 16040911055))) (node (node (lf 1400971) (lf 128652189450280) (lf 1071984266475061296) (lf 1400971)) (node (lf 91882494649641645491159056) (lf 1008892084881096732) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 2040033) (lf 8855446081551400173658) (lf 2040033) (lf 2040033)) (node (lf 1958111) (lf 7674566191972782178324) (lf 1958111) (lf 1958111))) (node (node (lf 30238650343447) (lf 1026930672914726919) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953542839) (lf 1080983764853276712) (lf 12953542839) (lf 12953542839)) (node (lf 1585320401457250336) (lf 127556905771082) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309867) (lf 936849887629803542) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 837755296490422296) (lf 6375596055) (lf 6375596055)) (node (lf 56629748359235) (lf 7379562422871689527354) (lf 56629748359235) (lf 56629748359235)) (node (lf 127008828350631) (lf 8191102041038283653128) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473761) (lf 7305676353091263610912) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1409359877) (lf 123154362794008) (lf 7674737338654227218470) (lf 1409359877)) (node (lf 58827831894059) (lf 1117021358502264856) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714439) (lf 1026930672914825288) (lf 16040714439) (lf 16040714439)) (node (lf 132507057856689) (lf 1044926382410612748) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1433739) (lf 1026920779659116598) (lf 127557308973136) (lf 1433739)) (node (lf 12550824099) (lf 8855491083462813499420) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066907) (lf 8855491120846208843872) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 7453277320681902964756) (lf 3211529) (lf 3211529))) (node (node (lf 32437539397651) (lf 125353386082388) (lf 32437539397651) (lf 32437539397651)) (node (lf 175926223011888) (lf 837769591886659638) (lf 175926223011888) (lf 175926223011888)) (node (lf 7181492323) (lf 6051198663690790535176) (lf 7181492323) (lf 7181492323)) (node (lf 3522875) (lf 1044949472826228758) (lf 3522875) (lf 3522875))) (node (node (lf 53328528777241) (lf 119852807553048) (lf 53328528777241) (lf 53328528777241)) (node (lf 1477224663142137864) (lf 9150485882748046737466) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 136905372803273) (lf 999900281473581064) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391851) (lf 7453367399271520305184) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1105927) (lf 900805696441352220) (lf 999900283755282474) (lf 1105927)) (node (lf 3288637453) (lf 8412535038512355262492) (lf 3288637453) (lf 3288637453)) (node (lf 131955422773448) (lf 8486529204579442917448) (lf 131955422773448) (lf 131955422773448)) (node (lf 1007699) (lf 7674728317161321299980) (lf 1007699) (lf 1007699))) (node (node (lf 3288604689) (lf 1008908580441292858) (lf 1044949476047454278) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 1008908577555300392) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241820701) (lf 101165137092630) (lf 6241820701) (lf 6241820701)) (node (lf 3211543) (lf 6051225692985136201750) (lf 3211543) (lf 3211543))) (node (node (lf 8043618172539944263818) (lf 1080983766396960858) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5570617411) (lf 8043681236124437119030) (lf 5570617411) (lf 5570617411)) (node (lf 1603345245797105700) (lf 7453160220494521352200) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3457353) (lf 6494001596149522546714) (lf 3457353) (lf 3457353))) (node (node (lf 1335331) (lf 1116992771199516696) (lf 1335331) (lf 1335331)) (node (lf 128106595131529) (lf 8855446063959214129210) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407411962059) (lf 1044949471886704648) (lf 131407411962059) (lf 131407411962059)) (node (lf 3539313) (lf 828753601907441700) (lf 3539313) (lf 3539313)))) (node (node (node (lf 79791760533807327459983364) (lf 100064618266664) (lf 999900284157935664) (lf 79791760533807327459983364)) (node (lf 16040468655) (lf 864776895999770652) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 1026943867054456916) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 8191029990041315360788) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 1026926277485690944) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 981894675969933352) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843423) (lf 101166479269930) (lf 1843423) (lf 1843423)) (node (lf 3211553) (lf 828753600967917590) (lf 3211553) (lf 3211553))) (node (node (lf 121506572230797) (lf 1080989264223535204) (lf 121506572230797) (lf 121506572230797)) (node (lf 6778593349) (lf 9150566945342316298294) (lf 6778593349) (lf 6778593349)) (node (lf 1062977070777794724) (lf 7305631303900850290696) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3490133) (lf 1044949473094664218) (lf 3490133) (lf 3490133))) (node (node (lf 55528088969221) (lf 1035933474257109016) (lf 55528088969221) (lf 55528088969221)) (node (lf 1053962173398212746) (lf 8855337980866691924032) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 62129856929839) (lf 8781316788803793485836) (lf 62129856929839) (lf 62129856929839)) (node (lf 3391869) (lf 1071957877390688292) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 7674737337554715590692) (lf 155653)) (node (lf 30239321546787) (lf 1008916274136809496) (lf 30239321546787) (lf 30239321546787)) (node (lf 5033730061) (lf 1035933474257272896) (lf 5033730061) (lf 5033730061)) (node (lf 13503521126143398363182) (lf 7231799293808627335180) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 109960357789828) (lf 109960491499560) (lf 1044942877501194288) (lf 109960357789828)) (node (lf 16040452263) (lf 8855301932278463594524) (lf 16040452263) (lf 16040452263)) (node (lf 12544308438262509764628) (lf 1053967664244621396) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712016057) (lf 828747003763834900) (lf 16712016057) (lf 16712016057))) (node (node (lf 46731190509587) (lf 1080969473014235200) (lf 46731190509587) (lf 46731190509587)) (node (lf 11585104749883086422042) (lf 1080973869248479272) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1827035) (lf 909823889604427824) (lf 1827035) (lf 1827035)) (node (lf 3260711) (lf 8191102048734865047574) (lf 3260711) (lf 3260711))) (node (node (lf 720662262378037388) (lf 1080990361923141643) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042021381) (lf 9150593966940080570422) (lf 55531042021381) (lf 55531042021381)) (node (lf 65427854647335) (lf 6272631650169745866760) (lf 65427854647335) (lf 65427854647335)) (node (lf 3473755) (lf 1044925284241145888) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335431) (lf 100064618266648) (lf 891813892429758502) (lf 1335431)) (node (lf 22542605918217) (lf 1117012562409111576) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989319) (lf 8634103152771341254720) (lf 6375989319) (lf 6375989319)) (node (lf 202317723713616) (lf 7305631306099873546252) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 237581) (lf 837769595309211702) (lf 1071964475802632260) (lf 237581)) (node (lf 131954281685166) (lf 8855419025868775440412) (lf 131954281685166) (lf 131954281685166)) (node (lf 52233044189211) (lf 8855473103149164445786) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227907) (lf 7674584206371291693076) (lf 3227907) (lf 3227907))) (node (node (lf 12282159251) (lf 1035937872303685643) (lf 12282159251) (lf 12282159251)) (node (lf 1581231) (lf 1117015860944044072) (lf 1581231) (lf 1581231)) (node (lf 15101321377) (lf 6272523563778688778248) (lf 15101321377) (lf 15101321377)) (node (lf 3178801) (lf 7674728322658879438870) (lf 3178801) (lf 3178801))) (node (node (lf 10671579287) (lf 1008892084880637976) (lf 10671579287) (lf 10671579287)) (node (lf 127007083520195) (lf 8486367067296275890234) (lf 127007083520195) (lf 127007083520195)) (node (lf 1071984270166769830) (lf 1044928581165465608) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3391845) (lf 7453277327278972731424) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630814725) (lf 128652189450264) (lf 1044946175365038118) (lf 4630814725)) (node (lf 1053937981793255562) (lf 85767544438812) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6510223433) (lf 8265123239698251857992) (lf 6510223433) (lf 6510223433)) (node (lf 1085498367919390896) (lf 828759097855049740) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1433759) (lf 1080963975187660854) (lf 1044943978355015748) (lf 1433759)) (node (lf 12416491669) (lf 100061195714600) (lf 12416491669) (lf 12416491669)) (node (lf 990912328639266970) (lf 9150639028225121796196) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162383) (lf 7453367392674450538516) (lf 3162383) (lf 3162383))) (node (node (lf 85232590831888008332066826) (lf 131950455947348) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526449) (lf 8855274924974350483510) (lf 12953526449) (lf 12953526449)) (node (lf 15772459235) (lf 7305577260705321746440) (lf 15772459235) (lf 15772459235)) (node (lf 3473729) (lf 828750302701420570) (lf 3473729) (lf 3473729))) (node (node (lf 87045020344130017658339344) (lf 131948911853592) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14027399367) (lf 1080966172667183162) (lf 14027399367) (lf 14027399367)) (node (lf 1117024664621465800) (lf 7674728314962298044424) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3162479) (lf 7674737335355692335136) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1122439) (lf 981870490002604060) (lf 7453376411968333201450) (lf 1122439)) (node (lf 1351112876781502476) (lf 7084387479601361141788) (lf 1351112876781502476) (lf 1351112876781502476)) (node (lf 6107603027) (lf 8855473093253559795784) (lf 6107603027) (lf 6107603027)) (node (lf 111830139851395718072385586) (lf 7674755338759085572108) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812111379) (lf 1080966174210916410) (lf 1044957173300052048) (lf 1812111379)) (node (lf 12282388647) (lf 1116994970222805032) (lf 12282388647) (lf 12282388647)) (node (lf 123160135155868) (lf 101165808132128) (lf 123160135155868) (lf 123160135155868)) (node (lf 3490073) (lf 828750302432985110) (lf 3490073) (lf 3490073))) (node (node (lf 18143888236557) (lf 1026943869671735392) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 981884780365381686) (lf 15235326147) (lf 15235326147)) (node (lf 128108474425509) (lf 5903651732698609958920) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440973) (lf 828755800259641370) (lf 3440973) (lf 3440973))) (node (node (lf 12013838499) (lf 1008908577555300376) (lf 12013838499) (lf 12013838499)) (node (lf 8560226109437932765320) (lf 8855473085556978401338) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1071986469458690218) (lf 6051198665889813790732) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3252619) (lf 7453250307880231714852) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286731) (lf 9060024331) (lf 8191291207615796346916) (lf 286731)) (node (lf 56628540137507) (lf 1080973869248479256) (lf 56628540137507) (lf 56628540137507)) (node (lf 1495245659191197764) (lf 8265123235300205346880) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 132507192090799) (lf 1044917586317459468) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1138699) (lf 119856096297000) (lf 1044943977012838448) (lf 1138699)) (node (lf 62125695688745) (lf 8265042150715703230492) (lf 62125695688745) (lf 62125695688745)) (node (lf 1827015) (lf 1117019159478976596) (lf 1827015) (lf 1827015)) (node (lf 1007675) (lf 6125039689778361270292) (lf 1007675) (lf 1007675))) (node (node (lf 10182728842672787832836) (lf 109960223162440) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 102816283967642) (lf 125351037141032) (lf 102816283967642) (lf 102816283967642)) (node (lf 1826975) (lf 111063023394890) (lf 1826975) (lf 1826975)) (node (lf 3408169) (lf 828759098526138390) (lf 3408169) (lf 3408169))) (node (node (lf 990879889489035404) (lf 1080992562758418538) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 109964384813188) (lf 9150611981338590085174) (lf 109964384813188) (lf 109964384813188)) (node (lf 131407277777123) (lf 1044925282630533128) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211615) (lf 7305658338692754096160) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597579) (lf 105562444922904) (lf 127555698212902) (lf 1597579)) (node (lf 1333088032240467976) (lf 1080987063388209176) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14027448519) (lf 8855473088855513284672) (lf 14027448519) (lf 14027448519)) (node (lf 132507192107241) (lf 828752500785184780) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10470137994) (lf 900819990360948790) (lf 127556637884486) (lf 10470137994)) (node (lf 3959873587) (lf 8634085118581622439964) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961242) (lf 9150666044325327929434) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3350935) (lf 7453232284685629177876) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768329) (lf 1117002667811340360) (lf 18143619768329) (lf 18143619768329)) (node (lf 1532079) (lf 1117018059967332392) (lf 1532079) (lf 1532079)) (node (lf 123709890896033) (lf 7305541231908302716936) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424567) (lf 8191246163922941165590) (lf 3424567) (lf 3424567))) (node (node (lf 14966579351) (lf 1080949679992307736) (lf 14966579351) (lf 14966579351)) (node (lf 8486430125394151096454) (lf 900822185693216826) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608659657) (lf 7453277314084833198088) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539301) (lf 891813892027105312) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221568645) (lf 85770966990876) (lf 7231916403891613597738) (lf 13221568645)) (node (lf 3288686629) (lf 1053928081825529884) (lf 3288686629) (lf 3288686629)) (node (lf 62128917192777) (lf 8855419050058031251528) (lf 62128917192777) (lf 62128917192777)) (node (lf 958563) (lf 1044931879968833548) (lf 958563) (lf 958563))) (node (node (lf 1140957193) (lf 900822189115768890) (lf 1044949475913236548) (lf 1140957193)) (node (lf 11946721428) (lf 1053942375476805672) (lf 11946721428) (lf 11946721428)) (node (lf 6241869909) (lf 9150666050922397696102) (lf 6241869909) (lf 6241869909)) (node (lf 3293455) (lf 7674737328758622568468) (lf 3293455) (lf 3293455))) (node (node (lf 120407194837147) (lf 1008926172358901850) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115221553312) (lf 8265006136212335362102) (lf 106115221553312) (lf 106115221553312)) (node (lf 15504007363) (lf 1044916486537379848) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 8191075029336124031002) (lf 3162439) (lf 3162439))) (node (node (lf 123705863954589) (lf 900819985864507416) (lf 123705863954589) (lf 123705863954589)) (node (lf 13490512009) (lf 8486484160886587736122) (lf 13490512009) (lf 13490512009)) (node (lf 13355992209000575549514) (lf 8191246156226359771144) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3342703) (lf 1044946174962384928) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1122313) (lf 1026906486276390940) (lf 1044946175633473578) (lf 1122313)) (node (lf 7449485359) (lf 8264979100320919928860) (lf 7449485359) (lf 7449485359)) (node (lf 6107586579) (lf 9150666034429723279432) (lf 6107586579) (lf 6107586579)) (node (lf 15168323762) (lf 6124994653782087483412) (lf 15168323762) (lf 15168323762))) (node (node (lf 10134659219) (lf 900825487650652224) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 1008911876090232872) (lf 16711622839) (lf 16711622839)) (node (lf 12913153249393756454942) (lf 127554087247904) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244315) (lf 8191075027137100775446) (lf 3244315) (lf 3244315))) (node (node (lf 85837127663781805736280076) (lf 1053965467436007520) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14161633475) (lf 1053942375477051446) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132901) (lf 7453178234893030866952) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178833) (lf 1044931880908357658) (lf 3178833) (lf 3178833))) (node (node (lf 15235080355) (lf 1080966172666970136) (lf 15235080355) (lf 15235080355)) (node (lf 6107521091) (lf 9150666026733141884986) (lf 6107521091) (lf 6107521091)) (node (lf 16175177963) (lf 828743704692031500) (lf 16175177963) (lf 16175177963)) (node (lf 3449251) (lf 7453277329477995986980) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548899) (lf 9060384779) (lf 7674611237864660615206) (lf 548899)) (node (lf 88859811120685952352403462) (lf 125351037141016) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 8855419045659984740416) (lf 1695823) (lf 1695823)) (node (lf 16040943847) (lf 6493947545257412608012) (lf 16040943847) (lf 16040943847))) (node (node (lf 614411) (lf 125351036780555) (lf 1044946176036126768) (lf 614411)) (node (lf 62126769446953) (lf 8855337961075482624028) (lf 62126769446953) (lf 62126769446953)) (node (lf 14966907031) (lf 8412724223781565628506) (lf 14966907031) (lf 14966907031)) (node (lf 1711434936395464764) (lf 7231844334202947633172) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 85771907383428) (lf 981894679258415176) (lf 85771907383428) (lf 85771907383428)) (node (lf 532541) (lf 1008926169741606952) (lf 532541) (lf 532541)) (node (lf 1585320401457348688) (lf 15570763893) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162411) (lf 882806692101259286) (lf 3162411) (lf 3162411))) (node (node (lf 6375612447) (lf 1117024658312331376) (lf 6375612447) (lf 6375612447)) (node (lf 125357748953220) (lf 8855491097756464660534) (lf 125357748953220) (lf 125357748953220)) (node (lf 131407277777063) (lf 7305658325498614562824) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375457) (lf 1044926383752790048) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7158066364012550996100) (lf 9328820248) (lf 8191237165519779430438) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 1117018059967332376) (lf 3959808043) (lf 3959808043)) (node (lf 14966972619) (lf 9150666030031676768320) (lf 14966972619) (lf 14966972619)) (node (lf 132507192074417) (lf 6494001588452941152268) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 647199) (lf 981884783653765174) (lf 127556906319946) (lf 647199)) (node (lf 1466515) (lf 9150611967044938924060) (lf 1466515) (lf 1466515)) (node (lf 122610379350219) (lf 9150612004428334268512) (lf 122610379350219) (lf 122610379350219)) (node (lf 3547567) (lf 7453250299084138692628) (lf 3547567) (lf 3547567))) (node (node (lf 1261025489527668744) (lf 123154362794068) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 864793395251757214) (lf 1117024657037197352) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 6913040483) (lf 5534689829625983565832) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 1044946174291296278) (lf 3440955) (lf 3440955))) (node (node (lf 35736342749209) (lf 105557411561496) (lf 35736342749209) (lf 35736342749209)) (node (lf 44535120453641) (lf 8486403096093294919738) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905372803301) (lf 891813890416492552) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457383) (lf 127555698163744) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074183301) (lf 837755301658050588) (lf 882806693443436586) (lf 11074183301)) (node (lf 2885984269) (lf 7084369465202851627036) (lf 2885984269) (lf 2885984269)) (node (lf 132506252353743) (lf 8634085142770878251080) (lf 132506252353743) (lf 132506252353743)) (node (lf 974931) (lf 127555697999884) (lf 974931) (lf 974931))) (node (node (lf 2214731785) (lf 981886982408585274) (lf 8191264204709729747014) (lf 2214731785)) (node (lf 65424633159703) (lf 900822184887795752) (lf 65424633159703) (lf 65424633159703)) (node (lf 794717) (lf 127552476635144) (lf 794717) (lf 794717)) (node (lf 3227925) (lf 1044949472692011028) (lf 3227925) (lf 3227925))) (node (node (lf 120409073868947) (lf 1035947767908483083) (lf 120409073868947) (lf 120409073868947)) (node (lf 5570601027) (lf 8855301946572114755638) (lf 5570601027) (lf 5570601027)) (node (lf 8634112179769926238370) (lf 828744803935240200) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293511) (lf 828752501724708890) (lf 3293511) (lf 3293511))) (node (node (lf 123156108132508) (lf 1026920777309929496) (lf 123156108132508) (lf 123156108132508)) (node (lf 114912455598217) (lf 8412724206189379584058) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407546245323) (lf 1044946173351772168) (lf 131407546245323) (lf 131407546245323)) (node (lf 3457393) (lf 1071984265401319456) (lf 3457393) (lf 3457393)))) (node (node (node (lf 40134926016521) (lf 1080949681804935196) (lf 891813893100847152) (lf 40134926016521)) (node (lf 11879702699) (lf 8855274910680699322396) (lf 11879702699) (lf 11879702699)) (node (lf 1728659) (lf 1053962166686400596) (lf 1728659) (lf 1728659)) (node (lf 8121147495) (lf 7305586274501646270484) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 1008911878707740736) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 1080969471201902632) (lf 1531963) (lf 1531963)) (node (lf 15101321435) (lf 909818392448942118) (lf 15101321435) (lf 15101321435)) (node (lf 3473693) (lf 828752501456273430) (lf 3473693) (lf 3473693))) (node (node (lf 121506840682651) (lf 1035953267681312868) (lf 121506840682651) (lf 121506840682651)) (node (lf 6778560579) (lf 8412697182392592056374) (lf 6778560579) (lf 6778560579)) (node (lf 1062977070778040484) (lf 6493974564656153624584) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3391829) (lf 1044942876024799258) (lf 3391829) (lf 3391829))) (node (node (lf 1351717) (lf 981890277923356696) (lf 1351717) (lf 1351717)) (node (lf 129207314768067) (lf 8412616123096857378880) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 7674512144379207122956) (lf 1957999) (lf 1957999)) (node (lf 3187075) (lf 891813892295540772) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 85770966892568) (lf 7453277330577507614758) (lf 1204357)) (node (lf 1035927981061849222) (lf 1008926169741606936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449747535) (lf 8634085138372831739968) (lf 7449747535) (lf 7449747535)) (node (lf 16040911023) (lf 7453178237092054122508) (lf 16040911023) (lf 16040911023))) (node (node (lf 1663115) (lf 131950455947304) (lf 891820490707484740) (lf 1663115)) (node (lf 132504104607919) (lf 1026906483659014172) (lf 132504104607919) (lf 132504104607919)) (node (lf 2040009) (lf 9150593986731289870426) (lf 2040009) (lf 2040009)) (node (lf 1949918) (lf 8191075026037589147668) (lf 1949918) (lf 1949918))) (node (node (lf 84022336846697872777953286) (lf 1026930675263766600) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953542831) (lf 1117012562409111592) (lf 12953542831) (lf 12953542831)) (node (lf 1585320401323032608) (lf 5460866824533992112136) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3375405) (lf 127555698081814) (lf 3375405) (lf 3375405))) (node (node (lf 10805829787) (lf 864776894657298456) (lf 10805829787) (lf 10805829787)) (node (lf 12027628456416746422278) (lf 864793388674187322) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407143297191) (lf 1044926382142177288) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490145) (lf 7453250305681208459296) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483101701) (lf 123154631229464) (lf 8191246172719034187814) (lf 2483101701)) (node (lf 58827831861283) (lf 1117024657037197336) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040845519) (lf 1035937872303784008) (lf 16040845519) (lf 16040845519)) (node (lf 132507057660081) (lf 828755799320117260) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1695883) (lf 1035927978913873974) (lf 1071971072872398928) (lf 1695883)) (node (lf 12550824083) (lf 9150638988642703196188) (lf 12550824083) (lf 12550824083)) (node (lf 122610245001371) (lf 9150639026026098540640) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 1044931880505704468) (lf 3227913) (lf 3227913))) (node (node (lf 50031738724379) (lf 126452897726548) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223011872) (lf 8043618185729653817398) (lf 175926223011872) (lf 175926223011872)) (node (lf 6913024067) (lf 6124985639985762959368) (lf 6913024067) (lf 6913024067)) (node (lf 3350935) (lf 1044957169407737878) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293661) (lf 123151745089560) (lf 53330676293661) (lf 53330676293661)) (node (lf 114912455614661) (lf 981886979388637242) (lf 114912455614661) (lf 114912455614661)) (node (lf 9150666052579048063176) (lf 127555697967112) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3441003) (lf 7674728328156437577760) (lf 3441003) (lf 3441003)))) (node (node (node (lf 73735) (lf 900805696709787676) (lf 127555698245674) (lf 73735)) (node (lf 4093943821) (lf 8486322014807327686684) (lf 4093943821) (lf 4093943821)) (node (lf 131956429430990) (lf 8634103157169387765832) (lf 131956429430990) (lf 131956429430990)) (node (lf 1007667) (lf 1044942875085275148) (lf 1007667) (lf 1007667))) (node (node (lf 5436088337) (lf 1026922978950807610) (lf 1044957172628963398) (lf 5436088337)) (node (lf 101717107957927) (lf 1026922976333217832) (lf 101717107957927) (lf 101717107957927)) (node (lf 761885) (lf 765696606900404250) (lf 761885) (lf 761885)) (node (lf 3227927) (lf 6272586621870053474326) (lf 3227927) (lf 3227927))) (node (node (lf 8043618171440365453450) (lf 1080983766665396314) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6644359235) (lf 8412616117599299239990) (lf 6644359235) (lf 6644359235)) (node (lf 13134604253569890156580) (lf 7674521149379438624776) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3490121) (lf 828753601236353050) (lf 3490121) (lf 3490121))) (node (node (lf 2617548835) (lf 864793387331960856) (lf 2617548835) (lf 2617548835)) (node (lf 15638077641) (lf 9150593969139103825978) (lf 15638077641) (lf 15638077641)) (node (lf 131407411962027) (lf 1044957168468213768) (lf 131407411962027) (lf 131407411962027)) (node (lf 3359091) (lf 7305658340891777351716) (lf 3359091) (lf 3359091)))) (node (node (node (lf 79791760605864921497911300) (lf 102263909990440) (lf 127555698294832) (lf 79791760605864921497911300)) (node (lf 11745452199) (lf 8265006121918684200988) (lf 11745452199) (lf 11745452199)) (node (lf 12544308438262509879364) (lf 1035951066443415636) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 206716307161204) (lf 1044917586854330388) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14161240211) (lf 1035933476472012864) (lf 14161240211) (lf 14161240211)) (node (lf 11585104750433446281258) (lf 1008916274136809512) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 15101321375) (lf 909820591069544490) (lf 15101321375) (lf 15101321375)) (node (lf 3244321) (lf 7231871356900223533078) (lf 3244321) (lf 3244321))) (node (node (lf 88521223348365) (lf 1117018060974129252) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042054213) (lf 8412724203990356328502) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 7453205256490795139080) (lf 1892455) (lf 1892455)) (node (lf 3539285) (lf 6125057710773940551712) (lf 3539285) (lf 3539285))) (node (node (lf 15369281699) (lf 1053947873035026456) (lf 15369281699) (lf 15369281699)) (node (lf 1053962173196812426) (lf 9150485886046581620800) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856897103) (lf 5682272791614206427148) (lf 62129856897103) (lf 62129856897103)) (node (lf 3416479) (lf 7305793448880598712356) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 8191246171619522560036) (lf 286725)) (node (lf 30239724216359) (lf 1026930672914726936) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241738765) (lf 1053947873035190336) (lf 6241738765) (lf 6241738765)) (node (lf 13503516619794991923246) (lf 7305586270103599759372) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 109960357789828) (lf 9060384808) (lf 7453376415266868084784) (lf 109960357789828)) (node (lf 1958063) (lf 9150449837458353291292) (lf 1958063) (lf 1958063)) (node (lf 1827027) (lf 1080989262411497556) (lf 1827027) (lf 1827027)) (node (lf 16712007864) (lf 7231817312605183361044) (lf 16712007864) (lf 16712007864))) (node (node (lf 46731190542357) (lf 1116998269764829248) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550824107) (lf 1117002666804314152) (lf 12550824107) (lf 12550824107)) (node (lf 14967070879) (lf 936845487368699952) (lf 14967070879) (lf 14967070879)) (node (lf 3309863) (lf 1044926383081701398) (lf 3309863) (lf 3309863))) (node (node (lf 990879889489084564) (lf 1080990363735162982) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907571876035) (lf 8486529194683838267446) (lf 125907571876035) (lf 125907571876035)) (node (lf 13208400242012121219142) (lf 6493992579054663139336) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490139) (lf 6494001599448057430048) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597575) (lf 102263641554968) (lf 909828290939273254) (lf 1597575)) (node (lf 26940786663433) (lf 1026943867054456856) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731143) (lf 8855464081656258527296) (lf 7449731143) (lf 7449731143)) (node (lf 202317723713584) (lf 7453205258689818394636) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 85771370446980) (lf 837769595577647158) (lf 909835988728627270) (lf 85771370446980)) (node (lf 131954281685166) (lf 9150566931048665137180) (lf 131954281685166) (lf 131954281685166)) (node (lf 52232909840411) (lf 9150621008329054142554) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 828753600833699860) (lf 3252619) (lf 3252619))) (node (node (lf 819742003734659206) (lf 1053952273028038728) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581215) (lf 1035953265466703912) (lf 1581215) (lf 1581215)) (node (lf 123710025113761) (lf 6493884492663606050824) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244337) (lf 8191237156723686408214) (lf 3244337) (lf 3244337))) (node (node (lf 1302683) (lf 1026906483658555416) (lf 1302683) (lf 1302683)) (node (lf 13893181639) (lf 8633941019886220738618) (lf 13893181639) (lf 13893181639)) (node (lf 1071983720075411622) (lf 828759097586614280) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3424613) (lf 7674638256163890004000) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9463472261) (lf 131950455947288) (lf 8191291208715307974694) (lf 9463472261)) (node (lf 1053944579064422538) (lf 981870486713860124) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 7583965257) (lf 8412697192288196706376) (lf 7583965257) (lf 7583965257)) (node (lf 1085498367650955440) (lf 7231916387398939181068) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1695903) (lf 1080963975456096310) (lf 7674755369545411149892) (lf 1695903)) (node (lf 12349489316) (lf 1008906378532012072) (lf 12349489316) (lf 12349489316)) (node (lf 999919527894007962) (lf 9150666049822886068324) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211535) (lf 7674728321559367811092) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897410068490) (lf 131950724382804) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526433) (lf 9150422830154240180278) (lf 12953526433) (lf 12953526433)) (node (lf 15369789635) (lf 7453151213295266594824) (lf 15369789635) (lf 15369789635)) (node (lf 3506497) (lf 7231844337501482516506) (lf 3506497) (lf 3506497))) (node (node (lf 87046200935750735069642768) (lf 136347495235608) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 128107132035271) (lf 1116994970223018042) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117024664621449416) (lf 8191237149027105013768) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3244399) (lf 1044943975939096608) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1237127) (lf 1008892087498440732) (lf 7674737340853250474026) (lf 1237127)) (node (lf 1433647) (lf 7379535384781250838556) (lf 1433647) (lf 1433647)) (node (lf 5704933443) (lf 9150620998433449492552) (lf 5704933443) (lf 5704933443)) (node (lf 1859795) (lf 8191264172823892541452) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 1080966174479351866) (lf 1071984268622544976) (lf 1812127763)) (node (lf 12282388631) (lf 900825483422728232) (lf 12282388631) (lf 12282388631)) (node (lf 1826911) (lf 101165808181280) (lf 1826911) (lf 1826911)) (node (lf 3522841) (lf 7231844335302459260950) (lf 3522841) (lf 3522841))) (node (node (lf 15944730714125) (lf 1035951068658057312) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 1008906378532257846) (lf 13624729795) (lf 13624729795)) (node (lf 130307497681093) (lf 6051225685288554807304) (lf 130307497681093) (lf 130307497681093)) (node (lf 3457357) (lf 7453250302382673575962) (lf 3457357) (lf 3457357))) (node (node (lf 15235063971) (lf 1026922976333217816) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 9150620990736868098106) (lf 1663051) (lf 1663051)) (node (lf 1071986469458493610) (lf 6124985642184786214924) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3375481) (lf 1044928583044513828) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548875) (lf 100064886702087) (lf 6494019617145101828134) (lf 548875)) (node (lf 88858040197222780681601030) (lf 1117002666804314136) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495245659191197708) (lf 8412697187890150195264) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 16175194343) (lf 6051225687487578062860) (lf 16175194343) (lf 16175194343))) (node (node (lf 106507) (lf 123154362794024) (lf 8781541988576371720240) (lf 106507)) (node (lf 4362477609) (lf 8412616103305648078876) (lf 4362477609) (lf 4362477609)) (node (lf 1826967) (lf 1080992560946430036) (lf 1826967) (lf 1826967)) (node (lf 1007709) (lf 6272613642368306118676) (lf 1007709) (lf 1007709))) (node (node (lf 83418980732527781374738436) (lf 109956800512011) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362575931) (lf 128649974677544) (lf 4362575931) (lf 4362575931)) (node (lf 1843297) (lf 111063023444042) (lf 1843297) (lf 1843297)) (node (lf 3424553) (lf 7305703369191469744150) (lf 3424553) (lf 3424553))) (node (node (lf 1302559) (lf 1117021359509012586) (lf 1302559) (lf 1302559)) (node (lf 1026930679425286276) (lf 8634112154473037873206) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608643271) (lf 6272640657369000624136) (lf 128108608643271) (lf 128108608643271)) (node (lf 3277151) (lf 7453232291282698944544) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335443) (lf 109960223064088) (lf 1071957877524906022) (lf 1335443)) (node (lf 1333091880732508168) (lf 1117015860944044056) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14966989007) (lf 9150620994035402981440) (lf 14966989007) (lf 14966989007)) (node (lf 132507192107217) (lf 7453223273088327909388) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 253969) (lf 100064618512438) (lf 1071965575314260038) (lf 253969)) (node (lf 1499315) (lf 8855446047466539712540) (lf 1499315) (lf 1499315)) (node (lf 104576584825608357357895706) (lf 8486529217773582450784) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3449251) (lf 7674593213570546450452) (lf 3449251) (lf 3449251))) (node (node (lf 18143619751945) (lf 1117002668079775816) (lf 18143619751945) (lf 18143619751945)) (node (lf 1532063) (lf 1117019159478976552) (lf 1532063) (lf 1532063)) (node (lf 15101206689) (lf 7453115184498247565320) (lf 15101206689) (lf 15101206689)) (node (lf 3522871) (lf 1044943975268007958) (lf 3522871) (lf 3522871))) (node (node (lf 1826975) (lf 1116978477548142616) (lf 1826975) (lf 1826975)) (node (lf 1646665) (lf 8043681238323460374586) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 7674638242969750470664) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359079) (lf 909828290536620064) (lf 3359079) (lf 3359079)))) (node (node (node (lf 10000375941) (lf 85771235426332) (lf 7453277332776530870314) (lf 10000375941)) (node (lf 4094042155) (lf 1080949679992406044) (lf 4094042155) (lf 4094042155)) (node (lf 62128917192721) (lf 9150566955237920948296) (lf 62128917192721) (lf 62128917192721)) (node (lf 958547) (lf 882806691430170636) (lf 958547) (lf 958547))) (node (node (lf 2214731789) (lf 900822189384204346) (lf 1044957172494745668) (lf 2214731789)) (node (lf 12349374612) (lf 1080963973643681832) (lf 12349374612) (lf 12349374612)) (node (lf 761947) (lf 9150666053121420951658) (lf 761947) (lf 761947)) (node (lf 3326223) (lf 8191246162823429537812) (lf 3326223) (lf 3326223))) (node (node (lf 102814874558611) (lf 1008926172627337306) (lf 102814874558611) (lf 102814874558611)) (node (lf 1597507) (lf 8412580088802280210486) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 8781316786604770230280) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 1044923084815204378) (lf 3211591) (lf 3211591))) (node (node (lf 123708011454623) (lf 100061195714584) (lf 123708011454623) (lf 123708011454623)) (node (lf 128106595147913) (lf 8634058113476532584506) (lf 128106595147913) (lf 128106595147913)) (node (lf 13355992209000575549482) (lf 1044943974328483848) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3375473) (lf 8781559994178788212768) (lf 3375473) (lf 3375473)))) (node (node (node (lf 22541666164741) (lf 1035913685262712860) (lf 8781559999676346351658) (lf 22541666164741)) (node (lf 3154468903) (lf 8412553052910864777244) (lf 3154468903) (lf 3154468903)) (node (lf 12470404363979179180050) (lf 1008926169741606996) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 991349) (lf 6493929535256949604372) (lf 991349) (lf 991349))) (node (node (lf 10403094675) (lf 105562176651328) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184567) (lf 1026926274868150312) (lf 136902151184567) (lf 136902151184567)) (node (lf 1576312652513787934) (lf 792724801734443046) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3277083) (lf 1044923084546768918) (lf 3277083) (lf 3277083))) (node (node (lf 85837127663780156267462668) (lf 1080987064931844192) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15235375299) (lf 1080963973643927606) (lf 15235375299) (lf 15235375299)) (node (lf 128108474179749) (lf 1044919785072312328) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342673) (lf 909828290133966874) (lf 3342673) (lf 3342673))) (node (node (lf 12013887651) (lf 1116994970222805016) (lf 12013887651) (lf 12013887651)) (node (lf 7181262915) (lf 900825484228100160) (lf 7181262915) (lf 7181262915)) (node (lf 15906726117) (lf 7231790286609372577804) (lf 15906726117) (lf 15906726117)) (node (lf 3473785) (lf 7674638258362913259556) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154362793995) (lf 1044928583178731558) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 128649974677528) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465227) (lf 9150566950839874437184) (lf 5436465227) (lf 5436465227)) (node (lf 16040943823) (lf 828747003226963980) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155211) (lf 126450682626059) (lf 8781560002974881234992) (lf 1155211)) (node (lf 62125695639569) (lf 9150485866255372320796) (lf 62125695639569) (lf 62125695639569)) (node (lf 122059885166742) (lf 8486511200076538052698) (lf 122059885166742) (lf 122059885166742)) (node (lf 1941725) (lf 7305631310497920057364) (lf 1941725) (lf 1941725))) (node (node (lf 1237015) (lf 1008916276754251848) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 1026940568519524392) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457348640) (lf 936856482484977732) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195179) (lf 891813891356016662) (lf 3195179) (lf 3195179))) (node (node (lf 2080595991) (lf 85764591550488) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 9150639002936354357302) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 7453232278088559411208) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408225) (lf 6494019613846566944800) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1089541) (lf 119855827861528) (lf 1044942876830105638) (lf 1089541)) (node (lf 3959775267) (lf 1117019159478976536) (lf 3959775267) (lf 3959775267)) (node (lf 16040714443) (lf 981894675970031688) (lf 16040714443) (lf 16040714443)) (node (lf 132507191877809) (lf 828753600296828940) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 81605370723245044590002182) (lf 1008906381149601846) (lf 1071967774337515594) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 8855473069064303984668) (lf 12282388643) (lf 12282388643)) (node (lf 122610379350171) (lf 8855473106447699329120) (lf 122610379350171) (lf 122610379350171)) (node (lf 3383707) (lf 7231916391796985692180) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 123151745449995) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 7084387493895012302902) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 5682263782215928414216) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 8781559988681230073878) (lf 3473723) (lf 3473723))) (node (node (lf 53328528793625) (lf 109955994943512) (lf 53328528793625) (lf 53328528793625)) (node (lf 44535120437257) (lf 8633977048683239768122) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789388489) (lf 909828288926007304) (lf 132506789388489) (lf 132506789388489)) (node (lf 3539303) (lf 1071957877122252832) (lf 3539303) (lf 3539303)))) (node (node (node (lf 13221666949) (lf 837755301926486044) (lf 909828291207708714) (lf 13221666949)) (node (lf 4093992973) (lf 819740899725983772) (lf 4093992973) (lf 4093992973)) (node (lf 132506252353737) (lf 8855446071655795523656) (lf 132506252353737) (lf 132506252353737)) (node (lf 974899) (lf 7305793435686459179020) (lf 974899) (lf 974899))) (node (node (lf 3288473609) (lf 981886982677020730) (lf 1044946177512521798) (lf 3288473609)) (node (lf 1396180759362289702) (lf 102260219002920) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6510321693) (lf 909804098395127820) (lf 6510321693) (lf 6510321693)) (node (lf 3277077) (lf 1044957169273520148) (lf 3277077) (lf 3277077))) (node (node (lf 6862900449933387776138) (lf 1053962168632688730) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 6644342851) (lf 9150449851752004452406) (lf 6644342851) (lf 6644342851)) (node (lf 1876069) (lf 7231799291609604079624) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 7453223280784909303834) (lf 3342663) (lf 3342663))) (node (node (lf 123158188531870) (lf 1053942375476805656) (lf 123158188531870) (lf 123158188531870)) (node (lf 15638012101) (lf 8486511182484352008250) (lf 15638012101) (lf 15638012101)) (node (lf 131407546245291) (lf 8781559980984648679432) (lf 131407546245291) (lf 131407546245291)) (node (lf 3482023) (lf 6272640672762163413028) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134926082057) (lf 1116978478555529244) (lf 909828291610361904) (lf 40134926082057)) (node (lf 11879702695) (lf 9150422815860589019164) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 1080983764853276756) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 7453160227091591118868) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 1008911878976176192) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487963) (lf 1116998268757737512) (lf 33539064487963) (lf 33539064487963)) (node (lf 123710025195679) (lf 936839990213214246) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522845) (lf 7305649325995941199894) (lf 3522845) (lf 3522845))) (node (node (lf 86322065875085) (lf 1035953265466703883) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042021443) (lf 8634058111277509328950) (lf 55531042021443) (lf 55531042021443)) (node (lf 1044961022799544484) (lf 828750301493461000) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3424597) (lf 7674755346455666966554) (lf 3424597) (lf 3424597))) (node (node (lf 55528088969251) (lf 1008911876090232856) (lf 55528088969251) (lf 55528088969251)) (node (lf 981897982089117834) (lf 8486403099391829803072) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856929895) (lf 8191020978444014092300) (lf 62129856929895) (lf 62129856929895)) (node (lf 3219847) (lf 909828290805055524) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 85771235328024) (lf 1044931881713664038) (lf 1335429)) (node (lf 1035927981531652230) (lf 1026940568519524376) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5302214727) (lf 8855446067257749012544) (lf 5302214727) (lf 5302214727)) (node (lf 8855513644349823500462) (lf 6125039685380314759180) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1155085) (lf 131950724382760) (lf 909834889216999492) (lf 1155085)) (node (lf 12886352046) (lf 1080949679992766492) (lf 12886352046) (lf 12886352046)) (node (lf 16711950537) (lf 8634103167064992415834) (lf 16711950537) (lf 16711950537)) (node (lf 3162371) (lf 1044923084412551188) (lf 3162371) (lf 3162371))) (node (node (lf 10256524826167014998022) (lf 1026930672914726923) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953542815) (lf 1026943867054456872) (lf 12953542815) (lf 12953542815)) (node (lf 15101321437) (lf 5682227753418909384712) (lf 15101321437) (lf 15101321437)) (node (lf 3391789) (lf 1071957876451164182) (lf 3391789) (lf 3391789))) (node (node (lf 10805829783) (lf 900805692213133336) (lf 10805829783) (lf 10805829783)) (node (lf 98531217785703672605851654) (lf 8043645209526441345082) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071984270166999238) (lf 6494019600652427411464) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3514795) (lf 828759099197227040) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 125353386082328) (lf 1044943976341749798) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 819740897712603164) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712209) (lf 1053952271081701448) (lf 1712209) (lf 1712209)) (node (lf 132506789224625) (lf 7231889365801174908940) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1302663) (lf 1035927979182309430) (lf 7453376426261984362564) (lf 1302663)) (node (lf 12416606373) (lf 9150666010240467468316) (lf 12416606373) (lf 12416606373)) (node (lf 999920078253867210) (lf 9150666047623862812768) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260681) (lf 909828289731313684) (lf 3260681) (lf 3260681))) (node (node (lf 50031738740763) (lf 126450682986507) (lf 50031738740763) (lf 50031738740763)) (node (lf 1441187618913386528) (lf 8264979114614571089974) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6913024035) (lf 6493920521460625080328) (lf 6913024035) (lf 6913024035)) (node (lf 3375425) (lf 6125039693076896153626) (lf 3375425) (lf 3375425))) (node (node (lf 35736342700049) (lf 125351036780568) (lf 35736342700049) (lf 35736342700049)) (node (lf 13490512069) (lf 1008908577555513402) (lf 13490512069) (lf 13490512069)) (node (lf 1117024664621465828) (lf 1071957875511640072) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457387) (lf 8191237162221244547104) (lf 3457387) (lf 3457387)))) (node (node (node (lf 188423) (lf 85770967351324) (lf 7305793452179133595690) (lf 188423)) (node (lf 1351112876781551652) (lf 8633895967397272535068) (lf 1351112876781551652) (lf 1351112876781551652)) (node (lf 1080987069898670280) (lf 8855464086054305038408) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 811091) (lf 7453376395475658784780) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 1035930175722176523) (lf 8191291228506517274698) (lf 5436219409)) (node (lf 12416639143) (lf 1035930175722176552) (lf 12416639143) (lf 12416639143)) (node (lf 15101305051) (lf 101165405528090) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 7453178242589612261398) (lf 3277079) (lf 3277079))) (node (node (lf 8043618172539877081226) (lf 1117012563415990362) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13356277955) (lf 8633977046484216512566) (lf 13356277955) (lf 13356277955)) (node (lf 1603345245796859940) (lf 8191029983444245594120) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3195211) (lf 7453232287984164061210) (lf 3195211) (lf 3195211))) (node (node (lf 2886000675) (lf 900822184887795736) (lf 2886000675) (lf 2886000675)) (node (lf 14027399305) (lf 8855464078357723643962) (lf 14027399305) (lf 14027399305)) (node (lf 131407411765419) (lf 5534689831825006821388) (lf 131407411765419) (lf 131407411765419)) (node (lf 3391859) (lf 7453232293481722200100) (lf 3391859) (lf 3391859)))) (node (node (node (lf 79791760605869319544422404) (lf 105562176487464) (lf 7305793455477668479024) (lf 79791760605869319544422404)) (node (lf 1433771) (lf 8412580074508629049372) (lf 1433771) (lf 1433771)) (node (lf 12544308438262509879316) (lf 1053965465221333076) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 206716307161204) (lf 5903651739295679725588) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7748434236364146507923) (lf 1035933474257109003) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104750433446281242) (lf 1026930672914726952) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 15101321423) (lf 909820591472197674) (lf 15101321423) (lf 15101321423)) (node (lf 3277089) (lf 7305658333195195957270) (lf 3277089) (lf 3277089))) (node (node (lf 121506840682645) (lf 1117018061242564708) (lf 121506840682645) (lf 121506840682645)) (node (lf 6778691653) (lf 8486511180285328752694) (lf 6778691653) (lf 6778691653)) (node (lf 56631493189671) (lf 7674566185375712411656) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359067) (lf 6272631663363885400096) (lf 3359067) (lf 3359067))) (node (node (lf 15369281669) (lf 1080969471201902616) (lf 15369281669) (lf 15369281669)) (node (lf 8634058124478159274122) (lf 981890277923520576) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856897071) (lf 6051207673089068548108) (lf 62129856897071) (lf 62129856897071)) (node (lf 3441021) (lf 7674728330355460833316) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 548869) (lf 9059893259) (lf 1044943976207532068) (lf 548869)) (node (lf 56628003282983) (lf 1035937872303685656) (lf 56628003282983) (lf 56628003282983)) (node (lf 6241787973) (lf 1080969471202066496) (lf 6241787973) (lf 6241787973)) (node (lf 132507192090855) (lf 7453160222693544607756) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 109960357789828) (lf 9328820264) (lf 7674737344151785357360) (lf 109960357789828)) (node (lf 1450033) (lf 900805693018800156) (lf 1450033) (lf 1450033)) (node (lf 1728711) (lf 1117018059967332436) (lf 1728711) (lf 1728711)) (node (lf 1007723) (lf 7305604288900155785236) (lf 1007723) (lf 1007723))) (node (node (lf 46730922074117) (lf 1116998270033264704) (lf 46730922074117) (lf 46730922074117)) (node (lf 12550824091) (lf 119852807913512) (lf 12550824091) (lf 12550824091)) (node (lf 14967070927) (lf 127555160940592) (lf 14967070927) (lf 14967070927)) (node (lf 3326247) (lf 6494019608349008805910) (lf 3326247) (lf 3326247))) (node (node (lf 990879889489084556) (lf 1117019160485757030) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907571875973) (lf 8634103147273783115830) (lf 125907571875973) (lf 125907571875973)) (node (lf 13208400242012121219110) (lf 828752500516749320) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539291) (lf 828753601639006240) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1204363) (lf 102263909990424) (lf 936849888703545382) (lf 1204363)) (node (lf 26940786647049) (lf 1035951066443415576) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 9150611986836148224064) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792661942320) (lf 6272631652368769122316) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 85771370446980) (lf 864791193073483830) (lf 936857586492899398) (lf 85771370446980)) (node (lf 16107700401) (lf 8412724189696705167388) (lf 16107700401) (lf 16107700401)) (node (lf 50033349713947) (lf 8855491117547673960538) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260675) (lf 7231871355800711905300) (lf 3260675) (lf 3260675))) (node (node (lf 18143619768341) (lf 1053952273296474184) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550856863) (lf 1053967664244621352) (lf 12550856863) (lf 12550856863)) (node (lf 15101305041) (lf 828739306377019400) (lf 15101305041) (lf 15101305041)) (node (lf 3359031) (lf 1044942875756363798) (lf 3359031) (lf 3359031))) (node (node (lf 14966579355) (lf 1035913683047514136) (lf 14966579355) (lf 14966579355)) (node (lf 15503794375) (lf 8855301948771138011194) (lf 15503794375) (lf 15503794375)) (node (lf 132506789404901) (lf 7231916385199915925512) (lf 132506789404901) (lf 132506789404901)) (node (lf 3457381) (lf 1044931881311010848) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000343173) (lf 136348502523928) (lf 1044949473899970598) (lf 10000343173)) (node (lf 1053944578863022218) (lf 1008892084880736284) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7584096337) (lf 8486484168583169130568) (lf 7584096337) (lf 7584096337)) (node (lf 1085497268139327664) (lf 7453277316283856453644) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1695919) (lf 1116992772206690358) (lf 1044946177378304068) (lf 1695919)) (node (lf 12349489300) (lf 1026920777309929512) (lf 12349489300) (lf 12349489300)) (node (lf 1810525) (lf 8855491124144743727206) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 8191237155624174780436) (lf 3244303) (lf 3244303))) (node (node (lf 87421711769747) (lf 136348502523988) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953460897) (lf 864791189650931766) (lf 12953460897) (lf 12953460897)) (node (lf 15369789603) (lf 7674512142180183867400) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 7305631313796454940698) (lf 3522881) (lf 3522881))) (node (node (lf 87046201075363972919787536) (lf 837769590141796376) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 114912455614601) (lf 8265123232001670463546) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925227) (lf 1044942874816839688) (lf 1925227) (lf 1925227)) (node (lf 3285391) (lf 7674755349754201849888) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1368199) (lf 1008892087766876188) (lf 7674755355251759988778) (lf 1368199)) (node (lf 3288719403) (lf 837755298235498524) (lf 3288719403) (lf 3288719403)) (node (lf 5704933395) (lf 8855491107652069310536) (lf 5704933395) (lf 5704933395)) (node (lf 1859763) (lf 1044946173620207628) (lf 1859763) (lf 1859763))) (node (node (lf 3422740499) (lf 1116994971229945914) (lf 3422740499) (lf 3422740499)) (node (lf 828762948696850582) (lf 105558753935400) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332690034767) (lf 936836691275677728) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162395) (lf 7305631311597431685142) (lf 3162395) (lf 3162395))) (node (node (lf 18143888187405) (lf 1035951066443415563) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 1026920777310175286) (lf 14161600707) (lf 14161600707)) (node (lf 125909316706469) (lf 6272586614173472079880) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490125) (lf 7674611231267590848538) (lf 3490125) (lf 3490125))) (node (node (lf 11476983971) (lf 1035930175722176536) (lf 11476983971) (lf 11476983971)) (node (lf 6107553867) (lf 8855491099955487916090) (lf 6107553867) (lf 6107553867)) (node (lf 1062978719843958954) (lf 6272559594774731063308) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3408249) (lf 828759099465662500) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286739) (lf 102263909990407) (lf 828755801064947750) (lf 286739)) (node (lf 88859811084653856798556166) (lf 119852807913496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495245658788495372) (lf 8486484164185122619456) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 16175194319) (lf 6125012663782550487052) (lf 16175194319) (lf 16175194319))) (node (node (lf 221195) (lf 123154631229480) (lf 7674755358550294872112) (lf 221195)) (node (lf 7583703081) (lf 8486403079600620503068) (lf 7583703081) (lf 7583703081)) (node (lf 1630359) (lf 1117021358502264916) (lf 1630359) (lf 1630359)) (node (lf 1007677) (lf 6493974571253223391252) (lf 1007677) (lf 1007677))) (node (node (lf 10537312403) (lf 109960491597896) (lf 10537312403) (lf 10537312403)) (node (lf 499771) (lf 131948912214056) (lf 499771) (lf 499771)) (node (lf 53332689952801) (lf 114361558278224) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457321) (lf 7453277321781414592534) (lf 3457321) (lf 3457321))) (node (node (lf 2214846491) (lf 1117021359777448042) (lf 2214846491) (lf 2214846491)) (node (lf 1026930679425286276) (lf 8855473083357955145782) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608643239) (lf 828753600028393480) (lf 128108608643239) (lf 128108608643239)) (node (lf 3318163) (lf 7674593220167616217120) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 109960491499544) (lf 7305793449980110340134) (lf 1597587)) (node (lf 1333091880732491784) (lf 1035953265466703896) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 16040730831) (lf 8855491103254022799424) (lf 16040730831) (lf 16040730831)) (node (lf 132507192107185) (lf 1044925282898968588) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 385041) (lf 100064886947894) (lf 936859785516154954) (lf 385041)) (node (lf 1532083) (lf 9150593952646429409308) (lf 1532083) (lf 1532083)) (node (lf 104576584816600607743361050) (lf 8634103170363527299168) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3482023) (lf 8191102047635353419796) (lf 3482023) (lf 3482023))) (node (node (lf 1261025489527685140) (lf 119855827861588) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1499311) (lf 1080992560946429992) (lf 1499311) (lf 1499311)) (node (lf 1013431976714698912) (lf 7674476113383164837896) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359035) (lf 7674755344256643710998) (lf 3359035) (lf 3359035))) (node (node (lf 1318945) (lf 100059182333976) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 8265042167208377647162) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789404873) (lf 1044931879700398088) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408231) (lf 936849888300892192) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074117765) (lf 819740903148535836) (lf 1044931881982099498) (lf 11074117765)) (node (lf 3288686605) (lf 1116978477548240924) (lf 3288686605) (lf 3288686605)) (node (lf 101553901350691461298454544) (lf 8412724213885960978504) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1007735) (lf 909828289194442764) (lf 1007735) (lf 1007735))) (node (node (lf 3288473613) (lf 102263641767994) (lf 1071984267817238596) (lf 3288473613)) (node (lf 1499191) (lf 1116992771199516712) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 666607519493423112) (lf 6241869853) (lf 6241869853)) (node (lf 3178773) (lf 1044943975133790228) (lf 3178773) (lf 3178773))) (node (node (lf 120407060603027) (lf 1026940571136852058) (lf 120407060603027) (lf 120407060603027)) (node (lf 4765294659) (lf 8486367065097252634678) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 6124994647185017716744) (lf 15772442819) (lf 15772442819)) (node (lf 3227975) (lf 6272631660065350516762) (lf 3227975) (lf 3227975))) (node (node (lf 123708011454621) (lf 981884780365135896) (lf 123708011454621) (lf 123708011454621)) (node (lf 14027399365) (lf 8855419042361449857082) (lf 14027399365) (lf 14027399365)) (node (lf 13355992209000575352874) (lf 8781541966586139164680) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3408241) (lf 1044949473497317408) (lf 3408241) (lf 3408241)))) (node (node (node (lf 40133852209157) (lf 1035913683047514123) (lf 1044949474168406058) (lf 40133852209157)) (node (lf 7449468971) (lf 8486340029205837201436) (lf 7449468971) (lf 7449468971)) (node (lf 1794259) (lf 1026940568519524436) (lf 1794259) (lf 1794259)) (node (lf 958565) (lf 828744804740546580) (lf 958565) (lf 958565))) (node (node (lf 12013707411) (lf 105562445086784) (lf 12013707411) (lf 12013707411)) (node (lf 16711688377) (lf 1035933474257109032) (lf 16711688377) (lf 16711688377)) (node (lf 1576312102422429726) (lf 882796794684669990) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3391773) (lf 6272631657866327261206) (lf 3391773) (lf 3391773))) (node (node (lf 88521223397525) (lf 1117015861950873696) (lf 88521223397525) (lf 88521223397525)) (node (lf 8338874188302428700867) (lf 1116992771199762486) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307497435301) (lf 6051252706886319079432) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195219) (lf 936849887898239002) (lf 3195219) (lf 3195219))) (node (node (lf 15235113123) (lf 900825483422728216) (lf 15235113123) (lf 15235113123)) (node (lf 7181393995) (lf 8043681241621995257920) (lf 7181393995) (lf 7181393995)) (node (lf 16175177957) (lf 7305577262904345001996) (lf 16175177957) (lf 16175177957)) (node (lf 3506553) (lf 1044931881579446308) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1106053) (lf 126452897726475) (lf 828759099599880230) (lf 1106053)) (node (lf 819750800901554310) (lf 131948912214040) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465223) (lf 8412724209487914467392) (lf 5436465223) (lf 5436465223)) (node (lf 16040943791) (lf 7231817308207136849932) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269899) (lf 128651921014824) (lf 1044949474571059248) (lf 1269899)) (node (lf 62126769446929) (lf 981870486714220572) (lf 62126769446929) (lf 62126769446929)) (node (lf 1843401) (lf 8634085152666482901082) (lf 1843401) (lf 1843401)) (node (lf 1933532) (lf 7453205263087864905748) (lf 1933532) (lf 1933532))) (node (node (lf 30238247673875) (lf 1008916277022687304) (lf 30238247673875) (lf 30238247673875)) (node (lf 499741) (lf 1053962166686400552) (lf 499741) (lf 499741)) (node (lf 12986944728738600452128) (lf 936856482887630916) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3260715) (lf 909828289865531414) (lf 3260715) (lf 3260715))) (node (node (lf 6375596059) (lf 819740897712504856) (lf 6375596059) (lf 6375596059)) (node (lf 43435608825923) (lf 9150666024534118629430) (lf 43435608825923) (lf 43435608825923)) (node (lf 131407143526599) (lf 7674593206973476683784) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440993) (lf 828755800662294560) (lf 3440993) (lf 3440993)))) (node (node (node (lf 872488965) (lf 119856096296984) (lf 7453376409769309945894) (lf 872488965)) (node (lf 7181131819) (lf 1080992560946429976) (lf 7181131819) (lf 7181131819)) (node (lf 14966972615) (lf 1008916274136907848) (lf 14966972615) (lf 14966972615)) (node (lf 132507057856721) (lf 7453232280287582666764) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302667) (lf 1008906381418037302) (lf 999913478834339920) (lf 1302667)) (node (lf 12282388627) (lf 9150620974244193681436) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066955) (lf 9150621011627589025888) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 7305703368091958116372) (lf 3178761) (lf 3178761))) (node (node (lf 32437673631771) (lf 123154631229524) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738221944865) (lf 7379535399074901999670) (lf 35738221944865) (lf 35738221944865)) (node (lf 6778806339) (lf 5903624711100845686792) (lf 6778806339) (lf 6778806339)) (node (lf 3506491) (lf 8191291199919214952470) (lf 3506491) (lf 3506491))) (node (node (lf 35736342732825) (lf 5637472280) (lf 35736342732825) (lf 35736342732825)) (node (lf 1477224663142154308) (lf 8855337977568157040698) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 136904835899593) (lf 936849886690279432) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359083) (lf 7305793446681575456800) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221798021) (lf 864776899690758172) (lf 936849888971980842) (lf 13221798021)) (node (lf 4094042149) (lf 8043600157037493141532) (lf 4094042149) (lf 4094042149)) (node (lf 123159329751240) (lf 9150593976835685220424) (lf 123159329751240) (lf 123159329751240)) (node (lf 1007715) (lf 7453367388276404027404) (lf 1007715) (lf 1007715))) (node (node (lf 5435957257) (lf 1008908580172857402) (lf 8191291226307494019142) (lf 5435957257)) (node (lf 1396180759362289686) (lf 981886979388424232) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 761941) (lf 909804098797781004) (lf 761941) (lf 761941)) (node (lf 3162391) (lf 5903651740395191353366) (lf 3162391) (lf 3162391))) (node (node (lf 8043492070650799079562) (lf 1053962168901124186) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033746499) (lf 900819986669961270) (lf 5033746499) (lf 5033746499)) (node (lf 1603345245797105732) (lf 7305586267904576503816) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3408201) (lf 6272640667264605274138) (lf 3408201) (lf 3408201))) (node (node (lf 123158188531868) (lf 1080963973643681816) (lf 123158188531868) (lf 123158188531868)) (node (lf 13490495625) (lf 8634085135074296856634) (lf 13490495625) (lf 13490495625)) (node (lf 130307900137643) (lf 8191291192222633558024) (lf 130307900137643) (lf 130307900137643)) (node (lf 3506545) (lf 6494001601647080685604) (lf 3506545) (lf 3506545)))) (node (node (node (lf 79790579942186610048679940) (lf 1116978478823964700) (lf 936849889374634032) (lf 79790579942186610048679940)) (node (lf 1450159) (lf 7379562406379015110684) (lf 1450159) (lf 1450159)) (node (lf 14698569875) (lf 1117012562409111636) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 7674521155976508391444) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 1026926277217255488) (lf 14161207443) (lf 14161207443)) (node (lf 33539064422427) (lf 109956800512040) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101321423) (lf 127554489901094) (lf 15101321423) (lf 15101321423)) (node (lf 3178785) (lf 7453223278585886048278) (lf 3178785) (lf 3178785))) (node (node (lf 121506572230805) (lf 1053967666459263076) (lf 121506572230805) (lf 121506572230805)) (node (lf 5704851525) (lf 8855419040162426601526) (lf 5704851525) (lf 5704851525)) (node (lf 1062975421309026468) (lf 7231844327605877866504) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3473749) (lf 1044946174559731738) (lf 3473749) (lf 3473749))) (node (node (lf 6778331173) (lf 1026926274868150296) (lf 6778331173) (lf 6778331173)) (node (lf 1053955576127045770) (lf 8633977051981774651456) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856929871) (lf 1044916486805815308) (lf 62129856929871) (lf 62129856929871)) (node (lf 3375485) (lf 936849888569327652) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1597573) (lf 9060024344) (lf 8781442903887011250214) (lf 1597573)) (node (lf 8486322024707295297670) (lf 1053962166686400536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 9150593972437638709312) (lf 6375989323) (lf 6375989323)) (node (lf 1974385) (lf 6272613637970259607564) (lf 1974385) (lf 1974385))) (node (node (lf 139277) (lf 136348502523944) (lf 936856486981271620) (lf 139277)) (node (lf 131954281685166) (lf 1116978477548601372) (lf 131954281685166) (lf 131954281685166)) (node (lf 16644833480) (lf 8855464095949909688410) (lf 16644833480) (lf 16644833480)) (node (lf 3187075) (lf 7305649324896429572116) (lf 3187075) (lf 3187075))) (node (node (lf 10256632915856673923078) (lf 1026930675532202056) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1581243) (lf 1053965465221333032) (lf 1581243) (lf 1581243)) (node (lf 123710025212113) (lf 5903588682303826657288) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457325) (lf 7305793441184017317910) (lf 3457325) (lf 3457325))) (node (node (lf 1319071) (lf 85767544340504) (lf 1319071) (lf 1319071)) (node (lf 12027736546106405347334) (lf 8265006138411358617658) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1071984270166999206) (lf 828755799051681800) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3539297) (lf 7231916398394055458848) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1409392645) (lf 126452897726488) (lf 7674755353052736733222) (lf 1409392645)) (node (lf 129205167022243) (lf 837755296490520604) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465225) (lf 1080973869248577608) (lf 5436465225) (lf 5436465225)) (node (lf 1085498367919587536) (lf 7453250294686092181516) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1433735) (lf 1053942377423388726) (lf 7674737355146901635140) (lf 1433735)) (node (lf 12416606357) (lf 837769590141796392) (lf 12416606357) (lf 12416606357)) (node (lf 999920078253867162) (lf 8855473108646722584676) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293449) (lf 936849887495585812) (lf 3293449) (lf 3293449))) (node (node (lf 50031738707987) (lf 128651921014868) (lf 50031738707987) (lf 50031738707987)) (node (lf 175926222913568) (lf 8412553067204515938358) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181459523) (lf 828743704423596040) (lf 7181459523) (lf 7181459523)) (node (lf 3408193) (lf 6272613645666841002010) (lf 3408193) (lf 3408193))) (node (node (lf 53328528744465) (lf 126450682626072) (lf 53328528744465) (lf 53328528744465)) (node (lf 128106595147973) (lf 1026922976333430842) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461640) (lf 7305793433487435923464) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3506539) (lf 1044942876427452448) (lf 3506539) (lf 3506539)))) (node (node (node (lf 319495) (lf 85771235786780) (lf 7453367404769078444074) (lf 319495)) (node (lf 1351112876781551628) (lf 8855256896282189807644) (lf 1351112876781551628) (lf 1351112876781551628)) (node (lf 131956429430984) (lf 9150611991234194735176) (lf 131956429430984) (lf 131956429430984)) (node (lf 811059) (lf 7674737324360576057356) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 1035930178205564986) (lf 1044949476315889738) (lf 1204243)) (node (lf 12416639127) (lf 1053944574500093992) (lf 12416639127) (lf 12416639127)) (node (lf 14832853149) (lf 792721503199559712) (lf 14832853149) (lf 14832853149)) (node (lf 3293463) (lf 6125039690877872898070) (lf 3293463) (lf 3293463))) (node (node (lf 1286173) (lf 1117012563684425818) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 8855337975369133785142) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132963) (lf 1044917586049024008) (lf 130307766132963) (lf 130307766132963)) (node (lf 3342667) (lf 1044926383350136858) (lf 3342667) (lf 3342667))) (node (node (lf 11208532131) (lf 102260219002904) (lf 11208532131) (lf 11208532131)) (node (lf 128107132035209) (lf 9150611983537613340730) (lf 128107132035209) (lf 128107132035209)) (node (lf 129207851638955) (lf 5682263784414951669772) (lf 129207851638955) (lf 129207851638955)) (node (lf 3424627) (lf 1044926384021225508) (lf 3424627) (lf 3424627)))) (node (node (node (lf 79791760605869320014209030) (lf 105562444922920) (lf 7674728336952530599984) (lf 79791760605869320014209030)) (node (lf 16040452267) (lf 8486367050803601473564) (lf 16040452267) (lf 16040452267)) (node (lf 12544308434414017740820) (lf 1080987063388209236) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 206716307161204) (lf 6125012668180596998164) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1220629) (lf 1053947874981527616) (lf 1220629) (lf 1220629)) (node (lf 11585104750433446215706) (lf 1035937872303685672) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 15101321375) (lf 101166881873968) (lf 15101321375) (lf 15101321375)) (node (lf 3162407) (lf 7453232285785140805654) (lf 3162407) (lf 3162407))) (node (node (lf 121506840682637) (lf 1053968763756265483) (lf 121506840682637) (lf 121506840682637)) (node (lf 5704818693) (lf 8634085132875273601078) (lf 5704818693) (lf 5704818693)) (node (lf 65428391780423) (lf 8191075019440519381000) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391835) (lf 6493992592248802672672) (lf 3391835) (lf 3391835))) (node (node (lf 125355399856260) (lf 1116998268757737496) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436432453) (lf 1008911876090396736) (lf 5436432453) (lf 5436432453)) (node (lf 110620845065368920025317422) (lf 6272568601973985820684) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3473789) (lf 1044942876695887908) (lf 3473789) (lf 3473789)))))))
set_option maxRecDepth 524288 in
private def p37119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x92c1618f54a4a70134053525181aa4742054c0950151029e04a80a6a49f01940ce8124a49b060c4ca524ba496058c0b08df0a49738940b28e96a493093c1258e2c810301140328080a48f48947f152458ada0e3236bc0d500be474435b87f30dae047291ac08f2469490e1618fdca483058491fc2c31d5548f61618eb8a47714a434b5239858609647f152379c36093c7b25235828a1bb411e523388de13128f7c24f1c6d1bb68f786ec8ebf1cec3af52318fe61b9a917c0e1024e046a916c097034e487a915c1df03fd444604c9110810b018c0248084a45316bc0425227808a44ca364c6c9016948960249132a4470f3404252218856032290fc42d01911b563e386d4a43b1d2c35b521b8dd21d3290cc26d23111d763a687f50eb90fe604d83f8a42f016c05a86c30fe61adc03d800523190ff604d83fca427105402d83572425485602d921387660e72363c0b50d8e476403d46cd8d9a02d2908c05b02560472907c335053948362e483f08d4b016c352520b8d8602d28c6d18d041d1f763fd87dd0cc5482631e82a4a3830d741c5519b80b6088c01d80768d7f04ac069822504d21afa382c50f089d1afe02d86bf0f1e1c14106800f000a466a35fc05b0d7e1b7c8e052078c7a0a82902c6db0dd5469e00a80b5234e1a8238cc78f0e31480e3199126a40303ac8ef47558e761d528ffc3430c660a928fec6c5016947ee13c863ea3f300e402d80d302c201e48f1d1e3021547de1c2911aa3eb057c0e151f3a3b6070a8d8c1df236146060339180a3e30c4c14683408e631fec39851ef8f8e1c5a052c095014947b63f48740a3d707cc16551e984ea085a33ec67d23cf1a4c3f387fb0ff11c3e3ea870ea30f02d48c380788cff19b423184cb0cfd1ac63588778a30309d48c0477f8ff61dfa3f4c7eb0fd11b2e36580b4a3cb03fc16347738ff61dca397c3390d6b1ad439751e38da21fd435c51e1885e03228efc06503520b7c09251dd868a0742389c7f30e25021e02480868e031f8c38051db8df647663f186baa3a3017c11291d0a377017405a91bb0241475e402872ea3ab14b40ea51d3808e44a28e8c03900ed44563318693222a1f6a8c8c66323221e82052c04f01491c563fa8714a39f073c1a551cd80be47128dbc095008a0292355c045008e0622354c755016a1aac366469f8dfe1c1434f86a90d6e1d4c8db474f8d8e02d2352c0b50d861b1c34f86a50d6e1d3c8dbd1b700f5472e05a839d0d8e47263f1874ea38f1c143c78752a38b077410751c386ae0e828e0c0770006046a896c049225946fe0238080a37b026c21480c8a37346e405a46db8fc61b6a8ddc6db0fc61b1a8dcc6c92286046a8dbc0070739461604a817b230946d63f986d6a34301748d051b380ee02d48c3d1870d6d46c6140806705ba085a8d7c7c70dd946b619a81c2a357065408d51a98fe61bfa374c7f50dd11d2e3f9874aa34f1fd436251a58dee07128d1c3350826070c05a91870ded056604b8158a34303948cfc0b50d8e1a9436d811ca33b03ac09246dd8dba1f1c381519b823601dc8ccc6d70fe61ada8cbc1c3232b042c37c91938fea1b428c8c8050fb5462e04c918aa31f1aa438247b98ff61ee28c6c705016a1aa4365518b84fa09120aec09702b946260ee820c82bb03cc0ae51878fe61b0a8c2c04d0149460e03382812303077c10b517f80ce0a040ef82188fa71894357c6af0fa516161d9858487a7012c1e9472d812e0572359c6b30e5945f60f481eb0cd545ee10082d48cff11f43bc867f0d631ac43f7517989aa06e428a51778ce619ea0b4c13b02d1456e8ad872e8d5b1fa43568741067145d615682c6a2cf1a4c28b91670ff145ce3cd86b10e8a0cea39ed13900651ad635a873ca2e308247c2516f83c2013c0ff516d8e7a1c9e4028726a2d7144c8b4c77322cf1fec3ca516587520dba8b1c20905a91f7e3ef8662a2c31bc43bac7eb0ee91b8e35886e2a2bf1e143ce8736a2bb1dc43bec8050ef9456e40287e4a2b3455c335429b853603228abc02d005e154a8aac27d048106f614b81bd0681454e33d851322a31fa43f58796a29f006c017838aa29b0c2c8a5c09903c209f4121408780c60f84043512586ca44928a4c09b08620d941fe5147818a074a8a2c75122871f1c36e514187561634335513f855e0b1289ec66f0aba44ee34987a50fd61ff289cc1e303ca19aa89bc683093d020e03183dd010544d621d80c8a267018c040513180c60f5c04147898fe61e22897c0eb022544b603183df010944ae216845ca253018c04243d980c60f64042512786920a92892c09b08620fd2295c52b0d2d448604d835f2241448e215806907760d741d543d380c60f4c041512188520fd288fc47108e619a488d82c4a23b1a4c19c87f90ff61cfa88dc1fd03f600ca88cc4cd0d120fbc88bc4a90d261df488ac8050fed444e2ea911184fe0912887c1e70481443634483ef0b9d442e336867d0ab244263f387a38ff61e8a883c25d220b1a4c38f87d50ffd440e34484cd07de12ba880c4c9095543fe07d8156a1fb19942d0859d0506085a340c66d0d0143ee33690f98cea19fa87bd0f7061a0c5453950f795060c445d350f58626301a879c313150543c61488628a1df1a2c155830d05f543b60f3827b043d43ae269840aa1d30a4412e50e7841208a233dc66d0cf5) (ReplayFast.packedGroup 6 0x399420c86c90f1a13b2361c24f016a49b472740b58d863eb4361809104ce1b640ee928101aa3e0405a90091d2d3f0617c9114816b017c071803902523ba4247848d1f823f240cb80b49f031b0c7c08fad2013092c8f946ed82821bb411e4f818d864a041258f81009e1b6474b80e324a200e435c919324c940060af80a69def3f1c20d84191f9a1a647e446c3a5021b643618ef7230a3af40948f17033e3f7417282c69def43cc0cf834503aa07741338ef70d6e46a4389820d047a0b3c1798333050a148c34d4ef7833e0d140e8817b03aa14b406a9287007204a403d90090766092c77b848f200140261259008a50f092c750528588720d741d546c3a50a1b0c9434fdd9fba0492361c04f230a029c75e815f0d854a1e942824b1fe94a160cf834503a2057c0bd90f32507092c3618ea0a50349e493e527f849e389293ed257244a492293dc333050a1a6a93cd227049636268798d88a4ef14340ea521585be4852939c34f073937563008dd4a4df0bcc0638332a48306a48ce523f8e8e1a4a8f7c19f03a140de1ae83bf071d3f7607a82c699e3471436e91aa8db31b647c68cf123de36548128fdd025a49ba7eed1ef1b2a410c11380d904ce40947ee923f1fba490481b525d8d9e042a820c77d095140de812805b031e024493b8eff0ffe0eb42468683091e4104939925d206d49de0719025031e1ffc1d6868324e649d68da87f2a4e71bdc0e292718a1a127a920d241204933c636c8f8d23de33c46ca526f9d5604ac679d2011dfd33c68128cf11d56092c9214cf180b603640c78cf319e2099c0488161025a038c01c807723a21adc35c86bd066e48c43ce91930dfa050c08681c508c6132c2739116a3df489c8f746d98db247ba936c345033e07440ea84e103114976211879ca4531a4c910c74706751b669109229230a3aac812925d1fba038c16782df244e3bfc6ca8129007246ac36c9193009e4996053815f0215497611392271b2948a69109229204948be1b183610cd548a616782df230a3bfc75592271b2a03540948039244701dc8cc91aaa44340941a29043204a486634182f0a42b477c07a830b24230ccc142920d89f21a6a8f1d1e300ed482e0239132a3f31fe43cd8512a3e70b0c7c051e98ece1fe28e1c37708f546fe12c9246a31b1c0c8a18120a2831a0c2e151018a4614b4834841920cd43ce02780a8a1d7065c8d050e980be4632402c06922811a7e030869e8e0b1064382480381264832400c41f23851ffe07191f88ffb064491747fb80c648a23fbc06924451fd603492208fe7064490846bf83221afa3f5c417242901ee02d807a80ef016c03b407d80b601f203cc05b00f101fe02d807e8b9f1a1c2e745d18d0e17422e6c6870b99172e34385ca895b1a2425644a98d1212a22adc66f0ab505060478140841b017c1064143811e050a0a2c08f02890e76030839c873701841cd43a180c20e821cfc061073d084e02f8212841f017c107421180be0842090c05d0241047602e811c823f017408f411b80ba046a3f1c44721d511fe338847e890719c424144818ce2120223ec67108f908f6048823c87e3024c1f842fb8d160bea257c689095d12ae34484aa8fbf1a2488043038d160c0a180c68b06010bfe34582fe85fb1a2c17e447b8ce211ea3eac31721e51f2e18990e88abb19bc2ae45578cde155a2acc66f0ab11f2603291be8f8f1fac3ef47b18fd61ec2395c7eb0e551c363f5870c8f4b1fac3d247c38ff61fda3b0c7fb0ec11c763fd871c8ddf1fec37746a38fc61a8a369c7e30da51e763f9920a8d3b1fcc34e47498fe61f0a3a3c7490e8d1ce63a487388e431d2439047118e921c4237ac7490de91b963a486e48f371e743cd47858f3a1e123bcc79d0ef11d9e3ce87668eb71e743ad47bd8faa1ef23d9c7d50f651d963ea87648eb31f543ac47a78faa1e9a353c8050d4d1ede40287b68f5b20143d6473b8e761f2a3c8c73b0f211db639d876c8f1f1e3c3e4478d8f8e1e3237ec7c70df911b63fa846c8d431fd4350469390061a4a3fcc8010d251fde3fc86928fc31fdc34947db8ffe1a4a3b7c7fd0d25198e3f086628d4f1f6c331446d8ede11b200ac6a700291a8e35180148d431a8400a469d8d3a00528e8c0d300b647ca8e2c05f243146ae072805d235546260c79264a2ab019c8f45113833e4772887c09922a90fd604d83f4842f019c10b43f781360fda1fdc09b07f5087e033821e8437019c10d421980ce086210ec0670439092604c82488483026412042438132090a122c099048943fe04c910e848f026412350ed8132444a1d5c0690755049603281248113018c04440ab812a02aa37fc09721fd055e04b815682ab025c0aa415b812e056a373c04b22611b4603390ec8d770a148f0453b844a03640c781dd011e09a402f80e3025a058492e803923a20cdc35b86b90d761fcc3fa87e30d3a1b9c37f86d10df600549328143238a462408681c50a7611a417c867709a24452935ceb904a60b0c7f551f3a3e601da934c2c31c59495e1278d2c8d8b158c0ff46c381aa00e40719256816b108c05a918d0d861b143f987f50d6e1a8403d83990029499e0ce919d80ca4672932c08f01c605840a052638a9e00ca930c04d0151497e1618fe2a4bb0354096816123e6474292dc03924b3035492bd1e323a11c7e3ea871ea4ab)) (q (ReplayFast.packedGroup 6 0x6a472b87150f92060c848818f1f594246136825300c6017c7fa80491f5a424437b920f03854246048879d08260324150802910e207fc2f583368e2b395c848410d9cca094c38a81ad1e2e3fd4042826d01220432875d1b523491c567878e652122018c38a905f803244ca38ad04d04ee09b40ee809100be0324209879d23fa1bdc38a823d05e6417c14e91ad1dd142562a18570a123058c7d65085835209dc1a182df066541d62f590698c121792831d2271cca393a82fc26d0122017c06484130e9e1b6c8d582cf20be3eb2086d0b121d61064211810ca0bf03248d18332a09b063c0ca8ee89f9309b40ee809100be1d3c36587010e323f2281bc2790c660a827b4cf6900f93fae31d86969f47031c22b4f6984ee40947aec34305393c3e13b8eb9868e0a72733c1ad066539961a18e5d84ee0a72716c31d019136ae13b81ad243d14ee0d6853a99fb044c07782c4816b0d3c1cd407d80fa02d483a46bb8352019435d40b580fa02d482a47ffa45e0e3a36bc2e50cd514ee1429134866f150c2f340b5849e01f47b6807d1c9e499405a807d244e36d49308336872f476c0e243379a16343429d8ebc821b42bc1e390a480fb01f4086901b1ed2413472383371f46094c7f586d71b5648f413681dd02c600dc81b80cd031e023c02f80e3212649748da869d0f3a1fcc7878413069a40dc3ff91df075a0e5c07b80f5100a421236bce4704a648947f54337a09a3da472383371b5649ac0658345033e023c136805f0dae04a4787848d091e4244842819708461b243c6927709d91b5e36b82231fd6424c1a28cfd1e1e0b7c927802d0036495267ec16501c600dc0ca868305e20b3c08d86d9a502042a36bc16501c600dc06591e2866f0d140cf911303aa13849058188821b01f405a810d246e1b5c36c8e3f066e04b40958cfb9d66335e9008f08866f00dc0b18cfb19fa08940c780d923a201dc19b86b70d721af491891930dfa071426986930e72335475992011e12039435f90ef02813356071810a8db3093c66a8cd70a7637c412592688daf1b5c6d086d91c5a3c2472bd1df003644ca716c12724163aca36cc6d71b421b6411092468db31b5c71f8163035e38fc4ca923903051b5e36b8e2d24ae00d412786d89c5b07740c7808f01b209a402f824f1a5a38b470391df0036037c246848f1cca3974211874f0d460d3c8988e569c5b093c0938df1008e1b6689483e11ccd1b5e36b822124ae093c36c4cf18db60472389c77d0f26144a36cce67010e38b236bc6d70586492236bc1af24964932086c07d246e02d4134805f00fa499471f8f9b019e0d148df8da1044a04342328f0905be48648354465868a067c047819502523acc8ea8e3f006e419c834879d0d6e01ec1d683b50766417c8318055238104368df8da1006e0894067826900ee1ae48c984651e120b7c900924f1d66037c0864465806e01dc35b8345033e023c02f81950f3a44040ea410d82ca042a05acf5d0db2404203ec095244e02d480d8f69209a36ac02f826d011e01f47d1818f01a640dc08682231fd633c42328f0f00ca06a49008eb901c6058492e879d082603241429095084e10948488493210911960c780e5206e3fac1618eb902c24a1c92e410da06e034c0c7808f04da077402f809524de01dc35b86b9246246a4389879d232647148e6823d08260aac33b86d71e1e0b5c03281a924021ca40648eb90efe0a140718161021a425434e814308ca109c26584a88daf039436b526f806a02a281bc12d02563ae49008f0e99e300e491e46ed8ada40da36ec2bd0cd51b5e944807680fb3da4047904d04da07740cf8345250646147878eb9032a039409480390dae01f41118feb2126013c053815f02fe1bb417983db24fa031c215842f0666421484a82cf0b02047436e8212802b450c00a407d811e065436b80e504da077467882cf212649bc944807ca4df0d140cf83ad03a2057c0bf86ed24de49f68048458a4b310ac22b50098c6e1a5a36bc345033e025484786d7044643cc7f546d781ae09b402f80770d6e40243ce80bf24f902d691380b520223d946d080d50dae3acc9008f09032a03948c28f9b24be04ac944919a8daf3d9407180390dae3e6c0b0812d24b11b5e7b280e325063c240ca81290dad4a2635b9287a36a0472834c41b083241b434c9068a5070d1493fc19f24f348540ea525581ee03d4362c6c50cd53d568eb87e09b131e7436686b70eaa4a0a05ad27f244e02d411082251b113a8689c81fe816b49fc91380b51d4235ac7aa92551d113d560ee8267025a00e4928824b0d6e1ae47aa91a90e26464c027820d239a08f433b824d0556029c17e815f0e66042c39580e105ad3a8605a927f24f202a400d804d009e477c750812d025639d2941c07b000e0e6a750c24b2506058475040b5a4fe489c05a8d6b1e92067c1a281d503a246140af8e89242a00e476e812901c24962940d1b50d9d020e0228082a4ff1b647ae527d883249f40d69090a4fb104c20d80c9050a4252936c79d234946568ca81c4a40b04749028142a4cb1b6405a9265044a49f2932c2250442489c6c451f382f60742361c2af061502d605a86c324fd40260ee91a90e263f26106823d059e3e0617983328d8702d494086d90d860354133824f1c9e067c02f8091068a48040ea8e070a1a065429685231cc6) (q (ReplayFast.packedGroup 6 0x12d674b893c8963137c18b886e860723f4379897f011e024c04885cf0ba217cc298865f0d3613942588953095a1e1c39c83031ed912c604780930122137c25884b5096621bc3358f6506220c1446e48fd8de625fc343808f012602447e38f8d1eba1a4c3fc87e10dea1e143db85d10cba12bc491895311fa137c78b4fc78ed21a5a7cdc6930c9e19ea7bbc5430ae53c5e78b886e8de71da437986969247023c04882ff1f911bce3b4808f01260234379886f09be3f1c49e895313063a5c30487830eca1034207843d08860df449146f39f3623f478b86f30eca1da4049808d127a3ddc206840f130610f4221837d0c12248e31f89230b6a25d27cdcf9b1f930c7c46e4fc7811e024c26f893d12a63a5c7bb87650f053e6e187868b011e024417f8f8d8e721a4c7aec67112791da6049808d09a61da44c18edd0bde1efc4ba8767081e0df449e476989a63d743b48f77812602347984769812602443b2876912ea17b44bf86870ba2192c7ba87da8ed31da4390808d01223d247bac30f1edb0c4c46e831f11f93da604980911d653d762698093011a1efc3b38f309e9309840fb88949e6b19ec799c7e90f753cc6223840c9e2f023c0468315037605aa784cef70f013bfe3998ef78fd219ea76ec093012217bc2f5897512fe3ace29a85d09d2f118c2574e8980be1d4c8e4918f0e9e002c1074e75812610843ce4e65812a0322731c051014d38de06b80cb01aa3922712c39d243a01ea6dac1a1243d368602e8801228a04826bdc5490bc13566270818a9a1b487403c4d0b84ee0d0c9044cfb81e6493a679c46f0979335e0d180f302a91f2602b81ff00620e421ecc04b07b11c660d181248e2f15b41ea838c88cb11bc26e84f109790cde0ff82b1058d08f62f68336821b05540ac80fb097901f603e810d047a40448808da108ca3e6c096812b19f641522a8c2a1018e1162232d0552202368438b855108ca088c92f45518196461471f44658e2e335c8808da11eca1c5c8c2834900be09dc0cf846503a209c40be855120d91c5e8808da11d6604a49418f088e0b0144054423d821a01f411e87c901a6035c06587051c4a3eb49308e748e0b1c5c3828719230a393a3b5c19d068e075238cc7051c6e393c04a819d04ee0d1c8d581d508a60a8a38bce63215e4a0c7978129230a3b42382c3491b6918be0cf81d48aa30d2434b862f054508f608687c90e2e08f47a4812d02563db474492011db908f638b87c919e6043403e8e97047a09dc2a89201240e42ca2a8c2771ab204ac78b834324123cca251c55124c508f613b823d035206b477b812b1eba3c5a11ece9704da077402f80911cca1c140759201024a42c47d690af1a1a342c172848903261064287848f0cd61b2c3a786c9214a14c438c91c90f1a0ecc1cf8583073608f4275835905f20bdc25191148e0b09dc136805f0122413477b812b1e5e3c5c6bd8f3106861e747e4876b00ea1c1414fc61f053d3bde13b8fad06860a7c7e586330d353996246827704da017c048904d1cca1b2c3c78eff02563c5c1a18699053e3bdc79a4eff84da024402f86cb0f1e09dc7d683430d320a7c7e68ef78c3e1802732cef702561a647324ee99dd2106421190d09dd3437420b90d29d7b165c3354e979d2e39d673a91df210a03d41854e979d7a04b47d64e759d2e3ba40968e749d2f04a40958e969d57154c3354e659e5e106c79a4e57812a062271bcf1702523af26bdcf2f08323cc23e4c07d1af61f226cac3dd011135ee03e92251cca489c72782531fe935ae061829c99e704346b58d951af63e34096812b204a33cc7554dd586d20d9c3354d7b9af640926dac19f23a935ee6b58d9500fa04346bd8eab230a38dc12992429af704a48128eff069249fa6b5d20b021a3aac38b8f8d024e409472b8efe8e2f3c3c03e410d80fa043438b8d6b1b42034c06b8f9b20ce09dc1a3920920d535ae0868717244e38fc068906701120f7c8354717821a1c5c03e80d701a63c3c7e38d599f5a09dc1a192091f953516917838a99e310ac1d54717821a1c5c6b592271c3603447ba808907be3dda38bc10d1ed201f438b8cf124163562678c717244e36d413b834319e235ec06d8d451ba133c60cf91f28e2f1c5c6784d599a5a03347878d7a9a8b48246e94cf19cca3c3c72780cd1f591c5e9138d451b6a02bc0568f0f1af6036c6e880e303ba09dc1a187171ab233c405880af0f8a0a8c30f86351ba947063e387810951043603e810d1cca41528dfc60f0d3546b615682c4a2630f2c8945101a0d610fe1f08088821b3da403e810d220209dc21f818f1cca3ae47d6443f84da017c8988e651c9e10fc85950b5877e0eaa21fc277012210fc36486fd053a0cd41a38fad02c6070a21fc277087e0a9431e8633215e106c85a443f806e09dc19a83471f5a058c0e186fb0542476431e8079087e42ba8d2c6b708321e72898c2771e1e469435e86fd2262088c14e833506863fd47d691f5014944c67328fad24c244c475e51ab80ca06a406451a584ee466c14e834321e63fd28d1d16d067144c6071803902c2478a086cf6900fa043488051138c2a1a6a880c277053a0d0c7b6410d821a1f22848c41b23f9418e30f85fe8e2f06a41a19201210a3514179823d0e2e46bc8c492791af51f267328db48e2b005c053410d84ee418c04e8f0f021a) (ReplayFast.packedGroup 6 0x4bcc984816302ca3a32984d2f3012a02646f381611c3d38a604a80991c4e058c7be488b812a4c1c431895b1116028c14781f71c514c1e187868b0cda133433e5301812a026404b813b0146359c709824b1c21383605181f71c194bae9758870902f025404b881723cf13840e78186902f0c3c3458095012e4c048f38ed90d1603fc40b53058cea19fa40bc66d0ff21dbc3bc8816a3cf19b445791e721f14c0626b84d3126d492e1f785ca9e8311f423188b29acb04ec4594849a5a202dc04d809511d235947a088770276257c98084dd12e2252497f884903a604140dc924b1bc2100424f8e9907b63a72980c8e925a235947a0887702764b544af52ff804e00640894f41a5fe025404b8f40a5ff4bfc34a84c709be25244af867108c64c0498180ff059611ec333837106fa15dc4be530388c611f2980c30f0d16419a97fc30f0d16025404b81870312073c07f8971129219c426892d52596257a7a8c535046e0fbc2e84d67812a026404b8e0d1e9e093c7a84d659ace21dc05c8029042e35927abc695030d359604a80971aca3d061618ed9868a060a6b3c09b003202640148d67058607fc11e898f046e0d149794d67817200a410b8d659142025400c8099012e21248998d671c1a3b647a78d65049e0d0c1a2812b1e81359e04d8099012e07dc4be823d131e08dc6b382231ead4bf611b8f56a5f7162c3354cdb8fb61abc31143018d16026404b830119b63d5297cc7bd0e691f4e3e987daa5ef1f6c97ac7a70aad4bce04a8099012e384479f81671d014bc6263885125df19d4976c66d0d160c3c33e44ff89fe173295cc68b061e4ae2975c13b12ad4ba604d809725854b6633a82ab25b141a604d809920d14b9e33382caa5cb14d42ac52e38d164ae2970c74125bf1fa434052dd8cea4b6296dc7310e513a0e04a80971e8638540b38e82a5b30b5c33d86b30fe14b5e0ee869ca5ab026c04b846f09854b4e358847ca5a3009c05b8124a59f02e415052cd8d5e1f6a965c463112b22543b752c9a0ce11ea963c66d0cf61f9c962c7a30f86195c2ac52c388de140c26252c18d520e6a95fc27b03ce086295ec275255d4aee585837915ed4ae611b92b78fc2475c17d41ed83da07bc33552b58cd607bc18552b38f2a1452958c09104ce1b2a957c1df04311d7620e835707421d741f8436186c20e442d5838aa16b0d7485a52ad88420d5c2c083a0a55716041cf52a98126107c3ce52a7834a0c240aa52a58b8e090a951c19f019106860d080c8a54309cc94fc1e104814a760cf9264a53700bc08952998a6a442a94bc55d252b442433d529386260cea948c46f12794a3e29a855aa51b015c3ff528ba4be032404b830aa5130df41bb891aa50f10041ff8deca4d749ac17852838cda4a0687d831323cd49fe1898291223949e631292778d5e1fb2686cd0d073549be1fa85e8a4d7067c24c81d4a4d310e434d436989160da434d85970755499613b8332a4c71e6c3fc441581ae10548cf525f813209f4064525d8502085a92bc4df03114956281872ca49b03840728ddea49303e439652478d421ae28cfc05d233d490e02b8032a47b152c33550d38862434a91cc1a5061209f419952378612443a90fc4970715483e5338315173547d63d391f38a6615628f1c7ad0f41476e2d98684a3a311bc25f51c581da0552880c2ef069543762f58696a1a70d941d550d18f4a1eea1c9c5ef0c8d0e261c4801f072542ce3ed90b18d5e18a2852c35f07153dde2d98f76a0db199c2bb50678ef21fe27bac4c90a293db60a886c29ebb1dcc3d185570cba11ea7a4c5b50ae13b7615782ca9d2f1f843db85ce93071f6c3de85d092ff19942b9857100ae0d841c54975855a0b224b3c5430bc1254e26f893d82a212fa491d1510cf523763bc87ef0cf522563ba847c90df1f9c33d47978f2a1e5c3b988178fd211f4329867a8ed3070428d46f38a8e151401944ff8f6e1f82181c6510cf50bfe3798f7505fe1e0c38f808d01220c0c4bf85ed1e9225d2181c2ff0f061ef4181896709fe254c27980930122173c2f9869a8de70c0c4b384ff12a6147e26e869689ff3dd427f898305fe1e0c38f808d0122097c147889489ff0bfc3c187bd0ed221bc379830312ce13f427f82ff0f061ef476e88170116147c3218277019121be17f87830f7a1a6c3b4c0910be61824886897e8de70bfc491878285ff0c0c4b3808f09f21da417f84610d3618244bf86f32206254a379c7690606259c27c82ff0d36182430786f3102e022c23a886f07ee1302437c69b0c1e18440d280c885ff023c049893d096a0bfc4a944b589963a5a17fcf6d10de0c0c4b384f90de6023c04884bf02a2237425a8f5d05fd41363088fcd8c1e03227b6c30312ce1bcc27c8769096a3db418189670de61a5a7e5c67b1f9347b419d4fc78396032225ac30312ce13e43798691096a254c25f830f062e23740a8886e9f1b1fa487d4f6d811e024c0468edd0f821efc26d86f50ece10340b5843d035e14ba7aec30312ce1bcc3b4873512471ef476e86968ed31da426b893c8ed30c0c4b386f3096a254c232830312ce13cc49187690d353c5e2f6869692471a6c21a88fd850a18723b4c5d30d2d12d6047809309691bce0478093098e137437943038ed20c0c258c4c70d2d0c0e3b4869711fa023c04983030f7e1e1425886f392a6)))) (q (q (ReplayFast.packedGroup 6 0x25344318957093608f449881d3022620dc489838f129e06e4082837b1d2501f63fe809b012e026403e80b7004e006425281d302263a0c438823d066e0b3245bc5c711660aac11b80b7004e00640e981131d1a219c42f84c90ce24ae2459c0b7004e00640e9811326150c0604f87fd021202ec04c88b3098e22dc6fd845b12820c044a6895b046e111c82b43018556026c04c823720aa08dc18784a50601250604d8099012e25044ab807d0ce212944b54dfb9166027c34284e5003200a42d981ff0d3618cc1a5817d059922de459869525a2026c04c85e709ca02ec332849b06d21252459c09f0d0a139404d80990d2e22dc459823d0d36184c6c6c49b0b7d25de2228622919314cc3379114916f18ac34d48b38d2e02ec05c88b30c3a1a6a459c5a90be122ae04d809709be1302406c80d1c120ffc701480d8802100c79148098c6211723fec0b90052085a37ac44723f108d6150834a8213005404f88c9021208d21f5d2630a2908d645788b7017600ac00c849b1156087e22b838b02d7110c1bb909e8213027c084884d10a204ec4bb4015813e4b444048d8d043e214445b80150213205c4594015915e1364406830f0cda1a2c04a808b0132025c09d86930fc21bd43be84b501460fac7088dfb02da05ac11a8109020600543fe4977812a025c4bb496b85560c3c34589638d261ce417e421f9012027c6c6821f1c4e258c714893712d6133c73e496b846e0aac1878e810601258e404809f1b1a087c7138e31126e026c04c896b047a258c04a802b0032028c7094e319012027c6c6821f1c4e025404b8e3101463854740c13b1cfb4bcc4984e319012027c6c6821f1c4e38a626c92ee9c4f219c42f92ef09964bcc43143ed8bd641a210fc21f055619b426392b8843f202404f8d8d07da13742638695055619d4187866d0d16087c04d809910be218c43884630bce14c488a421f85560c3c3458095012e087c9758976843f19d433680b90136025404c8029012e08f42f385310a92087c03e80a30ede445470a87a5094e24c44a78e1f86fa155a1f6c09f10ce028c49b809b012a00ac00c80991c7608dc1f6823d12c6384e1c8837d1c9936364268937116e0aac33a866d0d16026c04c8d8d0d2a131c26f894d08c6384c4b5823707de4152709c09b013208f42f389630a620df4331c6631c1b1de423d4d8d909a22dc33a8095012e062407f893725aa19fc4a648d58bde1a5a404c8d5013e202497784c709a2132496a89309acf0df423d4809861e19b43458851115e13443fc87790f36134404a8097101206bc0c3818309be359a404c4d10136025428d851509ca363426f88b308c6202423d4d8d89a2026c04a8097031213046b3c0ff1e8135963f390fa92ef028c70a48d5861e1a2c45ec4d5111719b4439c7c310d71f9c34048498a92184c2f44843846e416a404c40907fe393a04fc2ef1092027c452880910862342426c095012e479a421c675012a025c42188d50cfe03fc76c484389be4b52404c87b0cea19b404d809910aa0c5c40488d909aa43ec3f387c30d0e238411e88db03ee4b1a404c8550cea202446a881789ba4bca404c4cf0d120c5c98743e98842180c3c786ca813f0bbc4248817013e0fa4404884d068a3832404c80905860d1474692f09013210c05c8029042e006404c8fd5068620247f04843817200a410b809b012a026482f88431b1a40447188227202a4034150863d0802404a421c09906860282404c2252266360a1f4c343046e027c177884900520c3c04d801901320fa47098d6703fe08f4460867505563bfc17e43e9902e08dc34a809b0132025c1f483ed047a17942f390690d32184c33284c5111619d433988bc87db131c187868b26250fa604d8019013200a40ff823d25d24baa04fc345013d028611182211b39027e96882ef1092205c187866d2602210c4bb809f05863a3442890f905561f9c39882fa813f210c4bb8343013e3834187868b01322144426886710e619d4147867b261e3e543f685112161027e1a188431aca25dc05c8029042e026c04a808b01321a5c2f78e7d10d6387c7f08e291fc6389c7ea8f7d1dde09a44288809109a0fa41f6809f014206440728203234d387e04a809903ee213444788210372028c70f486b90d6383697f8e8c9acb02e46b24977817208dc70689771acb43741508d6492ef08dc4bb4d659d02437476b86751aca214276bc09b013208f4445d3071116253a740c09b0132025c26184c10cca1a642f44e7d8136025c97584c30cd24bfc1654e0d8136006404c802903fe08f44bbd2d525d5210e04d8019013200a404b8e81046e25dc7098d6703fe0b0c11e9133108621c44b581b91dae39f40948d6292ef02e404a80190052025c15086970bd617bc438889903fe38344bb4e818172026c04a8099012e384476d8f651d023d3c12c8f6105423fac2008f669d03026404b8f3f05863a3474081271039384e04a809704a6092c709530185de212440b830f0d161a5c97f9309261a3a34267823726024c4e46093118cea4c3e336867ca60302e404d8019013200a411e85eb03fe0a84980530d90a219d4983530985de212440b92ff26124bcc985c86312ae08dc746530985de212440b86970172026c00c8099005208f42f581ff05424bcc459894f0cea222a979c09b012e13cc2604e8d8132) (ReplayFast.packedGroup 6 0x38f44b585ad0b660e3c22b806900ce018c85390271b6e427c1d888811c2b22a4104892092d7030422e90b71d02018c6db8067204e01a485380651e3202f40108699217609c42c0842512d63dbc04781951d060d1c83b80d5044a38548748e8d80260e82741c0651e32065404780631b6e38ac7d780d323413a060318db700ce409c05f80bd03aa0a9471590771cfb089440f4e43a0da0b1271ec06700ca38c615682e69c5701940318f191b6e04ac7d74e2980d2019c713c5410b41202603480631b660894839475181822022003c6bd0ea20ecc1cd800700f138561348e889c2709a4874469f8d3e083a704d16d0675380e138820e99b301148944cc788720eaa651c5490bd12dde7d382251f252d7e06281d493170d7c1fa498981c605940a1498589721cb24b5c31f24a9258e8be8216828b12940a2495b88e20db4335495780aa0e42472c19501ca0584093920491c70704462cfc90d011cd63398675241a0a1439a88c517c62d0c30c833111ca238c06448c58cea19cc906828506520cb446247358cea1cd4186895b0d2219cc329865112ae1eec3ba849723862d7c1908bf892b72db41908c068e6b483414286730cea1cd44b5833112b626144c08cc70c2a03224adc6750ce6483439a896b0662483414286190c2626244c580c88e6b258c39a920d0be619d4336895b19b22dda4adc66d0e6a258c90685f30ce6256c30c8cd91945256e336873512c648342f98e0319b2256a701c96306621cd490682850cda17cc0648cd912b1258e39a84f90caa193c33684dd23a204d44b1496b971e184c5c9473589f219cc33a86550ca2131c6c684a123a204d417e87350f7a25ac23784f9241a119421a84971c06125446f83650c260fda701d20d05ca19ac6fdc4350bb20db41fb4d8d899a135c63a4cf98a9219543298d7b0bc60f9411884a922be0bea66ecfc7122d3366327865107de264e3ed87bd0b9525f63de8782918b2e3c46288c30c3203224abd20d0be6255c4be8321171e184c9258b9292fb255c90685f31856184c9258c2e92af48342f9896b064230ac609861308ca255c617496ba41a17cc5c78b770c2611945c9895787ca172a434c939020a21a24a7c7e70f46155a4a6c60d0d3525061bd892d8a6a155a48bc4e10a5d237e23784bd21a6125246dc3790aad2346268837b1eb911e632e84790ab5228618b88a0916f1a54459c18724c20612084c541021122ae3b387a8914b15cc2b880572149228605188718fb61d94208486789a647a43f148638bea14e42e54385870a0e1c019485581fe0b3241bd0a31b7a0ec485648178b7e1a12407cd8f20420ec481147fd8f561c4411443e99b1a1a12180c7a50fa1022e104902a80fb16c43424015802a01f4474808b013e229433a92d10cf60c0433a866d0132025c3f387e50e4e0fa43e186890cb61a1c67c8cd919ba0b5413681dd032a039491a43e991ca02e404a809910f60a841478e4304aa4122180c30111b2213442a84d911a1022e04f801500fa23a433688a501160fa446c90fb06021f9c3fd87c3012a026482d82551ca51fee34383ed11c10fa600a808b013e025442688550146394a180c4d111a1087e33684d50cf9022e04f8015114a4b4405c8095003200a410b887b043e081410488df0ff6169c46d81ff03ee361c71580cb1de6025c7a9809b1fea237c30f880f0116065430683e91ff1087e04d809500320264014900f1c6a40941278253202e3f6431e81ff0ada409c0b5c3ff204101f600a88a5013e006401487fd09321a1403e88df02d601f446f80bb0172026c04c88e510f60a8410f828f0412406c11e900d11c218742e4901e843f236c47280b9003200a443d82a103fe0a3c0fb82091fad05ae2d988db03fe21ec0fb82091fb101f646c80bb0172006401485b10b5a16a443d88cd11ca0a8422e88db03fe0a3c0fb844b1fd9005603e849900fa213400a809f10ee025404b80a3102e257c09d8e14821316ac2b8407d802a01f404f80bb02d6087c22d81090b6a0c02084c01500fa042410f80bb08b60fb44c7823712e225242688671061e0aac3458863106e219c143910690cf19042f7897d06fa14d417d855b0f4a1cca41bc237061e1a2c2f9883704c2028c43b869905f622ac39a895f0f7a4432431c01510c60fb44c74863802a252404f80950056006404c823710c617bc31d897d07220df482582591c79218e0f98301108715cc33382c4843f027c00a807d02d625c404d8099043e264c180823d0b6a210c4c7483789a219c48824301914225240158019005225f41c881ff06fa07dc7f8421f9292026c01580190132111c10f898f047a25f41c8837d213d087e11b905682d725244b880bb0056006410f892c80fb027c05d80950056006403e92e90936115c1c5816b126e245c4a684cb08c60ddc23d8e4d0ee21df42548401213d05ae187809f093601f4180802b00320e2c05d845725d21a2c431816b1226118c41b4863921e24c422184c90a261e5468787c290b707dc2ae483789a219c404a809707d61fe40d78779030603fc23e430180fa1a2c1808867061e126c42f84d10ce247e4221885a8603027c05d80b7004e0064974849b03a6044c741813b129a22cc498883712260fb40dc810512b611742258e9880fb4ba4084809f016e026c01580270032026418088b700fa)) (q (ReplayFast.packedGroup 6 0x117431e8d331d6d0b461d680c105a20ecc1ad8ed31daa148422b435b85a2441c1d6835b1db6333a699c2251119333e1d683b10766333c7624cd1907201d44464ccf804a005c66792451d45333e0338ead044622321adc3ad05a20ec41d98025002e0d6c90f8ec686b7009400b852107163b12168c2d10932045a168d10700c6352403183ad090a0b4428e85211fd90b460318cd100ce34ec0328d33199e34fc1d68059102a25bc8c68d4708823fe420b91e923ea0b446a6835b0af647e469e806300ce34ec44685c1044215b469c51f98c66170a1adc81506b625928fac0bd00c6036c06e8d371a7a0d240ea51e980ca018c69980bd0322350469b435b80c634fc8f48cd100ce34ec0328d33199e0164168835b1a9a0aa497d51e980c6019c69d80bf04e209a46a691ff1a790d6e3a791c9074200441ad835923760b4c8f342d18b0209c43a791c9074200441ad835923760b4c16891e78cf6468635387e49fdb351c2208ff91fda1a5a8c6c3ad1db5441e28681170a1a0eb424f50f98a8215ca7a7cf4f1b3542ee05f85838c720a82073c26900b247f43658e130d42463c2c1857d01ce03a410686a720261f9433d8846a16f14cc2ab50b180d23b3a856c0bd03a942966f081911bb9428e789812b1f5141a685083b12155417e853904b8762427a7a3c025002e491270cce191e8e05947114e1982ce058470c501b8d0214d44a7500d82563eda7d8c06900ca3b9c0948e949ecf202c3ce4e838446207a6b1c57b0b8535061a281d49a6b0eb408b849e9a3f009400b85ef071934762c08602902306548d04809901234dc68d81631a6920264048d1f02ca358a404c16702c2347228cc27104d236f43198da4822f146408b8d410d0620447b383ad017e01a40338063004a005c7418db320463fc41c785b311360a944044e83875a02fc0338063004a005c1d983af1b1e36c41c785b3113615b41528e829ecf1a0c03183ad017a009400b81d510723a641d983af1e7f0e2c6d84f3b9fe236ca408c8111c2a045c6a0882d0d0602fc03385b90b6220a440f8845054a20fc14990169023385424d80bd022e07546a086830a3201a4033806500c601644088ef311523eac7c38d751dc63ec420b80d702321a647da82710d524aaa6a0c1170a3202f40328d4103aa126c7b389151de6242c7f384d10f2a1dcc79f8f3b0a06244498181291dd93cfe77980bd03aa3cfa7b3c0bd03aa3d9c806501980c636ea806c01700d2018c0128dcd075e0e2c6e34ff980c6352a7f3c4d10a293f568b484829c4b004c0028e249ecf01a403283b31e5a04ac7e24d418a32350424d882c822f0bbc08b8684930307dc8fa4973876a3c7a08bc973022e146441c89810b72111c422498180d2009400b882d07660ed47ea85b3071e426a4b9c11712e616c403380631b1e0c8441f4973822e20b428c806700c6009400b89731b1e36c41c78321130125ce28c806900c625ca6a0c4431071045e70a811692e70ebc6d9489180c636c2220c06908820ecc1da8ec0888301a40318d43075e35021c1c06500c63d9a08bcfe10d0614640318025002e3f9c4c0844109360e3c08b891512663fe44b041178936009400b851913020e3c34181171102018c4428ff91121045e4c089730af616b408b88a90896230a08bc025002e0e3c034806500c601641018d531b6236cc08b8417069e0ebc1cf88111216246c3a683830d4125ce0128017071e01a40318fd712e640341048db11b660ebc490500d80c622a47fcc37b1b613f5e7eb8884888314647f08fe713021a0c012801709360e3c7fc89151216246c454881101ae02fc032805911020824102820300da089449085ad12521104806837520260a8478550138232045c8d3500d89a23c4c7ae812b25653fe60348ff187660ed484d49819302226c4464fe79fc21a0c28c849b1fe23f9c0338025002e0e2c8104fe7817a019c0328ef9025604a47f34ff58d6e1d2c1cd4ff180ce018c6c74fed804a005c2b4838e9fcf3e1c75281d302f63f8e2048e3485db0bb43424fe185de1a127eac8390896211244dc5b70b662204225889a9c2b0bac71e49818b5216cc70a8fd50896230c10489809fb701a403380631b263f6c11390189c2b16a42db8e1492e722e410489729faf24ec10488ac9fab22d410489649fa304ac41f4f95916a2594104888c907f207c41f88229ecf39bc7b38d3f00ca018c7bec1271aa53d9e0328e6f00c635d2737cf67025604b47374f679d2204a47714213a31a084a7b2c1291e313cee79d812b1fa13cee0328f3a9ea701940318d5d1afe049c6a44f4f844236ba79fc0631b013bfe095812d1cf53bce48a882d038223aa73bc12b025a39da4b5c06900ce18342d1451992d61a0c24d82ef0a3120fe104883e8a33030477985191e7e3d3c22b882d00d2009400b8eff21b20ec41c590ca9e9f018c0e0891500ea3d0676d8dd89e7f0304475882900ea115c77fc0631bb1146605e81d500c63bfc28c88eb1e7e20a277fcf411071146628c879f0e8e3bfa7a0c063122a3cfe03a8d809dff019c0318d811f26089419f4ef3817a075440f888d10fa07047e78edb8182115a5bbcb771b013b6626f86969daf20c449981c111d925ae24d896a9d3301a403280631e2a36cc0958faa9d07361c1108da49d0308941118fe692d71a140608025002e) (q (ReplayFast.packedGroup 6 0x35dc29686971b8612642af8dc68883018c220852d1b02358c1d68e9e88830ebc2118d630a1a02fc0318059088235546be8dd903321a5c8c28d2f1d5236b4753d0051d4d3aa631c91269d4f023413480cf0d99349e31d800f1ff201a40318db31b6235d41d7852d1b6d18ee1db850d001e3fe416883ad00d2018c0c9863b1b6636c42118dbb075e36dc7518ea71d9a349a753c0c100c6016404680cd0d9a146422c4ea380c601a46d9842320093a7e2728ea30a5d39c606084588c7718ec16884e5035e3fe40078d630d2e0eb449c4e3780d2019c2d04d638042005c29384e1022611026aac06500c635541d78d5a8883018c2208d4692731a5474f852e8c773fe400782d100c6352c0318dc709ca0eb480582c30aea24e21ccc3ad00ca018c6aa83af1ab60e646af43b7801e3fe41d6806900ce018c6c98d91075e365c6cd83998a4e3a8a007c3ad00d2019c0078399076a0edc8118ea9207240f43418d631d450ede1db863b1c6e396629386969c6f030431d83ad08ad18ee1db8399076a003c03490a71d960b0c80182230c750e5e095839700ed358e010801702261c06270849e8c7701940348f29103e04ac7e186970a523d021dbc399076a003c1d680690c761c041db81db1ac63a7c7634d6380d20b0c803470180d23b2c74f8ece8c770e641da8ff9075a0304034905f1a7241a21dbc399076a003c1d6806900ca0edc79690d91a2a3f1409580bf00d2207c112908b0c760a821dbc399076a003c16884e5075a03040348065004a1a0c85d8e9f1e52421c0cc80d5044a0edc380880b0b8a15ec70985ed083e0fdc7744d158a5a3b6a1dbc0bf00d2005c01186370bd60eda380c0c1017e01a400b80230b7617b422c83b7848602a4832824f1cbd0e660078ff905a20eb4034806521363b0478f8199076e42fc06b841921861a0c68a83991f6e14a434b8e5900d2019c81790bb20fa089413487011c6e358c1074e5980d2019c81781db05863fea380c06900ce40bc13480590e021d3c04691851ca938de03480bf002e008c31c85eb20fa090c054905d049e39521ccc069217e10640328f1f02560e6268ac069217e019478f847f1a9a143c095883888ff02f46a043b780d23fe4007909b075a0edc89b90c2876f3fe4007806900ca3c7c2968fb7025610f484d90c3076e1a0c3ac884708cf1fb434043998332143424c884710621a043f3877308fe119c231820b823a01be27587910dc1003e03783b307623fe416883ad001e108c060806700ca01647628e711d4e3b6c22c81990a5a18f47668e931d6a37b4095808d0f39003e03783b307623fe41d6820b213e1a0c24f82d107660ec47fc80651e46019c818909f09ca008400b850d0226057c1618ffd0446076c72c800f1f7604ac75b400f85a20ecc1d88ff900ca3c8c0cc909f0d06019c8188d151a2e108c05f816f02f6449c7b88e3720fe023c00783991c253966270852f0d2e05ec31c8e5904b241fa105c0c108ae1164073c527201101be1d983b105a2108c7fc83ad0182019c032805921963c9c81a845708b2066429685271f7e04ac403879d1fd6420a007c269044a035402c879d0e9e01bc8e480e70742003c10591baa08b08dc877500d8d621a02805c06900ca199424a50058f2213b27fcc3ad1a753fb633484949e8302f40be81d28f3b035411282690f3a467c35b800300ed3cfe0ee90e89e6f09b48e64f258182347c22c4ed5850e08947ed4ecd802e02a269ac701041d333e1108e1285a334d41d68063199e0b4429085271d46376a168cccf075a018c01280171d9a0b446eb83af07163712168cd35199e3b341d6851d05a20ebc0318025002e3cfc03186971a76371c341855f8abe03040318025002e02a41fb8d291da710046e0455f8bd617b42e242d1999e018c1688d351b6e157c6ec4dd19ba2100c697455f80c614741d68697057e121469d866b1b86157c49cd28906f224e2766cccf00c601a469a84f91b9533462659302999f34d4168910719a2333a763c2c320053a8e34b8e9f818234e631b845899a30ec41da8371075a03040348cd10a42149c93e90da99a301a403380650042005c82f90d720723ca429181131f860b0c0af80d3025606446689002999f34d488382d11a7214841d68069004a005c667838b1fe2427a667c2d11a6a441c69c85210a463a7c66780d3075a01a403380650042005c08982c302be34ec75b83b31e3e40bc7518ffa9d6f034c03380651e4640c47fe8ea38322334274fc3ad00d2009400b838b1a9b3edc1d98fba9a730eb401280171a7235341d9838b1d0743242968fbc9a9b01a401280170716430269ccccf00d2019c0328021002e034c69c90a920763cac0c881130586057c66890049a73333c1d683b31a72149c6a64e739a1642026a6c0c11a7649f48664d3b804a005c1c54d3981a6019c0328021002e432479b904521c606447a381132016057c668c3972335333e1d68025002e0e2c0348065199e0ecc8608f1f0a464032667cccf21923c8c291812b1f75333e290852d1e4a04ac7de435b9b8e0ebc7a042d186b60b4403480631a86441c668435b85a201a40318d4306b63b2c76680651ce6148c74a812b00d2018c6a18ecf0882019c75483ad004a005c1c6856d1d063a7a1adc06905a23b34290910705a242c403180691a86019c75483ad0182) (ReplayFast.packedGroup 6 0x38408d88310d021f9c3b98759075e105c68e850d00c620d42788dc50332082a3acc6810fda1d641dc837710613476265846308f5333e0318dd91a2a36024b9c7e7106f132c231883683b7076c66748e5a4c6146a2afc06700c6157c6c84891818218f485d897290ab064407088550db61bec0e281c702ce0cd472d92091c890d26286819101a6005c1a488550db61bec80081c490ab0b4473990cc906f1dcc23d4715894a239236fc3410a33146c3cd87448547003c07f82a30706018c08d83ad00ca14646a983b31a2a3d9228cc00f054604a428c8063001e03fc151838302360eb444883af1a2a36da28cc00f10aa005c1d680250546003c094924520310a8e03182a3075a14646db811b075e34ec6d8451980c601941518d531ff21c5436f86e122861e3c68e8d75100e064428c850d0a423a8c6dc451980c601946a98191023636ec0338d8f075a0304034805908ba1d4428c863d106e369421280d90d91347608d80631b76019c6c783ad018201a4296845d0ea2187c28c8837084a347238ac3ad018224e403182a3001e01946a980e11aea064408e42a3854601cc40f42a382360ecc1d6806900ce0a8c38a905f204e42e48cd8f471fed1c5600782a302360ec405f806900ce1c54834902124a2481c83849739cb2117238ac3ad06910a8e03482a31ff241a2151cff905450d260608f251cb2115a168c19902390a8e35b91b502360ecc1d8800f00ca427c78980e1054614b43f98fa88547046c1d8806720420ecc84f86b70e9246a41d680c1017e01a4031802308ba1d4430f863d106e41c4212858104d608948e685ff254a414a08dc3ad018201a4168871502360a8c7f88939214d0a8e034811b2156003c032806902363c54168812900ce408c38a83ad1a2a429c06b82a30d6e25ca151c11b05a201940348f15075a1c5468a90a701ae0d2429190a9033210642948d2b20e60d1c15186969a5701a4033902300b208941348f668693046c168800f00ca01a478a812901c20d248548199023a0b4408d8069075a003c38a80651e2a04a468a90a701ae019c81191430d7a25ce8cd8f471fe50d2608d8069075a1c5468a90a709ca045c221896f069201a483981af068e23cc970833e86930b44034811b075a1c5468a90a70886019c699902282370eb44b9800f05a21c541a4806900ca34546958f47023604a47868ef504b23b34702411b85a2003c38a8349075a01a44b98d151a563d1c6b1803901fe01946e780d700ee1adc8da8e551cfa3c340708345215a388c29182cf2112066408d4e55875a01a468a8d2b1e8e0d2401c80ff00ce019477e80e101ae358c03b86b7236a019403480671dfa0d1471190ad059e148c08d81992075388e05f80bd068a3b741994dcf85a21c541d680691a2a0d2403390391cfa421a695c3491a5604a44038345215a148c094806900ce016481e90d92116436c13480d724a206648d24d2b80d2019479649738e2a0b4403483ad12e6345468f4973875a44dc38a85290d2e1c541a2871505a2003c695868312e604a442381af105220c434087e7075a373c2f79289107a135c7ae4dcf908a1a043f88dbf8e8e364e1488313068125ce034806512e63ca2695c3ad1a2924e62968456869324e41a483ad017e01a47548d150546347e86183b521b10a8e05f8d1f054524e61a4923b21591c5603487151f5624e46c98fa08b07160c34b4939801e01a438a82d1004224e40af8d2b1c463864953824f1f3134ae00782d10e2a34ac49cc06900ca3b9c07080ff1f62019c92d8f8a8e2b0b441d6806900ca24e438a8dbf1caa064479483b51b9d3956168800f025a01a403380651caa40e479490871ad335a49284e5585a2003c09680d300720eb40348067076a110c0e286fb23b201dc6b18e5524a240bc7a3903c9cab01a483e8f47211536fe6df844305a20ed438a800f025a034c01c83ad1caa03840c891949cab01a40328dcf804a005c1c58f1e9b7f24e403490a71b270d0c05f829c9af31c0434b4d6981c249d435b47159272003c034801702be059c38a80a71cbd1c56007815f05a20ed40b38069075a1c5469d8e5492730eb4060893908ad358e76a80691fb6088c7f449399d9a0b44007812d01fe356440d80bd02be0084034800f1a5638640ab84dd02ce0eb434b8e610a4224e2695c15f0e290b460348063001e01946d98d5701c20b446bc81270322047436d86fb1ad2358c0668d2a9ac71434031806900ca355c0c881271ac534ae7668d2a9ad3018c03480651aae003c6d982d11af206440708127023a1b6c37d83ad1db6372406d84431ac707140af81670e2a34aa23fc09103ba1a82168c47f00d2018c29680651aae148c6e581991b9210640708d63039e13841d680bf1b7e35a404782d11a76349c6c98da901ba46ec167926a9b273aa434b42d180c601a40338d93075a02fc13482711b52373c90182d09b7f018c0348dc9075a05c46958d3b081236fa6b1c0bd23b90b4669d8d26801f0b448c6800f1ff201a40318d631b6636c41d78db69ac73fe40078d2705a2350e1d691369a5f01a40318d771afa0ebc6bc4d2780d2018c6e6863b9b8e0ebc6ec455f875e365a220cd2f075e34a21dbcda7075e36b2168c00f1ff20b440348063076e18ec69384411b7e35e46a1852d1b9246142048d2a8883358c1d680630882))))) (q (q (q (ReplayFast.packedGroup 6 0x4c0e14790b2a603199c2a391fea5ff13442658c9aa5e70a3419c52f19936118c640482d801e20b2767c4cb1d9d4bbe04b802923fd4bae1fc909b8866426a970c5390bea1732964d2952567067c0c252ab84e60a82953d2a5006605348ff52a585720aec0194e57812e395a20ac09308294a8e0ea8186a293031c1504f71a2920fe47b88494a52b07540c252918d121a1c65452898d121a1c5ba4f9b8fe23e6a93ec273048544362f987b9221949d63f0877d22051bd626986f4a4d70d7c1fb5263888e110c62550678ae2419c2bc4b71899a2dc285fc689217d498633986751719496e26884c918e549561b583faa48b0d7c1fd523b824a1252907c28d163d481626684d31935480e1899068a3ff0c2c13e8242a3fb0a3458e51fb89b6134c55751f981b2076a8f4c4d323d147d626984db14f547b626d8a46a3d3136c55351dd851a4472638c4cd18e1473663c8d2b161140ce2f790329d3f3a7c12151a5a34a13242678a98a34b31b426a8a968d5b1ab433d519b8be60a1c3215199a52a24b28cac1f3221544de2659136a31b0dec8aec92d1c1b38343d4515189c2055c1854aa189b22a8289bc37d1d9d449e3c78752a20f085c2d24e9f8a8e3a7a882c4cb09a2325a3c3cec70f0d43fe1be905ea1c70dec23d4aa18996134455050d78f4a1d02864c057071d430609a8231061542fe231905ea1770df47ae50b183ee442a854c3130ff1426e21a869aa11308c475947bf9ffa1ea212dc37d09ae1eec3df87a50ece157c12d840ea1031eb43f2507f8a6619cc8855079a3f6191a834c1c111c9419e333914ca0cb1d1c8f8505f8ce24b2282ec31b25151b962d6868482671dec3728132932717cc4c950538cde19f2455c40f1156156a81ec69b0be6172a81dc8ab125940e61be86710ff21dbc6e787670f4a103c129855ea06716cc31f50318d0a16b42dc8c58a05f1e942af4261a20a098280cc0a30ff21d9c207500789ae136c2698a98a00b136c54f500389b629e2800c1bb24513ff63bc84829ff715042d385729ff310a41fb4ff786fa082a7f9d06709053fa61b2843107ed3f2609a84ac9f87003c48a4fbd8d0e14d47dbd13b0ab13ec6343853513253e7e0dd81b714493b9e1498ee69cb7396c53e4f99837626a2491c9230a293e26007892a91d7003c4754f77801e24927b8c0c502493d9e23880329ecb10f43114f478a821692240c4811aab1de43d444af9aaa192c32685d112fa12ba6aac7e113061df46aa4f4186da0d7c2b84f358ce63cd44314f2d83e615da792c329042d3c8e1b884809e3f14cc97b4f138896239277ac7b90f9e188a774c53913053b9e83b8f9d0a1e41e276dc03305763b56239866a9d9f118c25a8ecba2ba11ea763c74706713b06239812309293ade8f6867a8f271df43c94eb5804602fc1244ea9a47e0cf2753d1510d013a8e3e387bb0ba13a7e0f085769d07237423d4e7d9f9243ea4c1c687130539ce0dd88e49cc343442ac4e5f86f64a5a72dc1b913ed395613f864490b3003c42c4e45801e242a711c66f1b9d381613f86409c07079c13d82489baf06ec6194dcf8d0e14d44c1439781a60e5a450c4db11411c5e02b8716800f035c0034da1833236822a6c43d0a9905a6188816888ff017c23f4145832e0512401c277254510862108802900301844004d4d89be353216dc1e905b5371626f92908e3303cc38c4d918bde3dda4b3c5ed12cd0ede0d383b68ff71a2c3fd4d7f84f643fa6b4cd69015124f61fc83f700620dac49e82469ad3007400f8243018e0fda6b1c5810d3d355632e84ae9a9b05442604d43888e144a69dc1cf122d34e62d48d3389161672697c1df042d34ae0fb91f29a4f09d410e42db85b6086a68fc1df043534562a185ed0ae5333e31492770d01261633482e692e7466403c494f868a49aa448c43504fe177430e469f9c4a1a7a42ac50323a118ee907830d062229e22afc37d251d15361d98d1e88830df464543b781f626121ccc1e103fd05a6267816886b7153401943498b22331a151c0f323bd082e3398533129e19ea08dc5811c05003e00782a302360eb48c6820a8547003c08d83ad05460d241d8852700ca030434b8f251a723c9a1a4c2a3001e046c72c83ad1e4a0e62151c3ad0236003c105cd3b00ca35541d883b31e45003e08d80691ff2082c1d883b306920a8c0078d4d0a463a0c0cc83b6801f0a8c08d820b07620ecc7fc83492196019c818800f025206446b483b720fe432485d851d0d2d0a8e151811b04160ec41d98ff90692350c8654349875a34541d680c108ae003c1058129100e046c1d88ff901c20a8c1d680bf00ce1434290835b0322034c1db90331ad20d2442a43b78a1a003c105812902360ec4070842305a21b8424c88310f22211c27589730d010d6e03380591f7a3e247df8199084622443ce8f9e84173fe400782a302360eb4031820b024e0d6c1db843d0a5a1484293863a876f018c08d8ff9001e0a8c105812706b634bc29183b71b8a0ebc6eb43b7801e046c1518ff90416049c1ad8d2f0a521a5c08d84230332003c10581271ff234bc2af8d2705460d6c28680bf00c6016475483b71d9a3a9c220463b9afe3a7c667435b875a127c1d680630d0618ec21e8cce84173fe4151811b075a082c24f83ad00c61a0c1ad475986f6371a105c20b0932211a105cff9001e) (ReplayFast.packedGroup 6 0x1e142b887bd0ff214c498985d1017e093412a829d1c8d340e2a08d38993317cc4ebc4e50d351f7e18f87de90fb11149ae47df90fa325c3ef931d13ae306c189930f0cea0ca45bf49d790fa325c3ef931d13ae31fc6818bfe93af21f464b87df263a275c64c8c0b1a0719b493f4c13a60a2d2a4ebd31d0fbe21f464b89d7054e325c33682af269a4bbc833936f11e62bac98982af26ca304c5f84ca788e2446a609c3ef1e6a30642d5866b24aa424a4ebc66d055e307418987e10efa4c8c09a8329229a2e04165867526ed21f618f87df0cda4c7443e89d7194e4c246098c04994f329c608844718ea2c5a653ca1726be2bc250bc6890cda0abc9a692ef263a0c4c94087f9065222fc3bc931326e5275e336931d194e30bc344928106522e4a43ec7df263a1a1c4eb887d142d304e148844726ad28de230866a942f111c6098a1726be2ba243ec9d70fbe4c7443e8a3698eb0a4c6674a37a68a28dc9af8ae6946f111c3438a178cda4d5a43ec7df13ae4c7443e8a1726be26ca50bd31d088e1f7c343866d269d21f61f78f35088e1a1c33c866d055e4bbc9af920326022bbc43e85410b564dd24ebca1713ae27f2510cef70f024c8a4ebd31d0fbe1a1c33692810652275a50bc7df0d0e19e4157934d25de285c480931306520abc178911f0cd5285e336931d250241941948acc8fbf0c7c3ef8c97263a288450b8b1f18fa32e451b8c1a942f325c98e8a17162631b464c8c0b146f0a3c9b84a21992e4c7465e8c81183e19c493f4a17992e4c7497582a7142e28846818bfe94430fbc50b82a720ce4dc451083ad088a117c8474a2189362fc250bd36d18fd1f7e98e87df142e32a465391f7088e287c58b8c110a33070428c91f0942f0c7c34387df263a285c63b8cab182a111c338934e942f4c741538a21146e2c1c5078a1717f928de338931d1442111c51b934f13e528de98e82af1442111c153934d1826341424d8ae908be44a46d68bee944328843388c748fbf4c743ef831f146d48fe9a38512946f1a2451b8ccd191e30c42238a391a0b19c49014a378d120abc9a682a7146e48fc5868a15180a285e9a284470382419466f8a171a0948fe22386710d1248fc9a789faa47f0a9c338868924062bc4147849b15e2117c8948bf71b5b01d46d64a37991a30bc51b8b2f0ce241923efc31f0fbd47de9aa8fe0942f0754062845a8fbf48fc3ef931d142e1a2497589f1054e340e9a283ef0626340c88e4a17a47e1f7c344931d142e302414883ef088e302458882a723ee419250bd2eb054e126c9a2845f142d4d16148828f15cd48fe91f87df263a4d144ff84470ce21a249a7c29126ad4d1698e92eb09360a9c22f9327142e0a444f7523f8fbe4c7491f93450ce21a24223920315e94d163388689055e4d349779065120a4c4c335911f06520bc291fc2a725d64c7424d845f247e4c063388689264e111c9018ae4a47f0a3c50b50f58e7e47c250bc3ef088e423a3efc689263a1f7c60390f525d60fbc50b82a7161e070414691f11a0648fa3efc6890fbe30cc9538b328fbf126c3ef52a7851a4dc23efc7df055e4d3497785a9260205349a747df855e19c43449379254e17cc34d84e5268a1f7c09a9301229a1a0c89f53458f0a1dfc3fc879506264d1428952a78a724a9c3dd924aa54f0abc9a692ef0eea334407f82cb03f64dec9899363254d4dee0078928a6f34c9c6315277a4ee18a29bbc0ff0cfd4dd61d3866b0b42447c16e82f0a6e719ac230847308e211f488d80ff0595304e148828f15d1288658c8a2120ca304a9b8c67126df0c4c88e536d8ce23074590936b862647729b0c5b505711c4e2648713095147de68193611a09419618981c120ca1a4a15cc2af25de4d3498985ef05720aec8fb8572a6d310cc1fc51f7829a47da9b3c28f0c494d9623184cb0d02333c3f387ed0ee61c3c23e8d1d01fe0ed416581f3045d4d8e238866aa6c310a41fc535f888e4d761478ccea6b74534162534198ee2ff4336831326814d66157934d25de11ec1b885711eee4c4a9a7c5411c6e19ac238934ea6af0c4c8595355855e0bbc16282c7229a15ac0bb8696a6a70a443e953518efa12aa9a7c38b223615d29a6c11103fa0b2a9a5c8d50bde05dc4bf82cb0cd6151488d5349a06a1b9c6cd516b86ee110c8b58d1ca68f1e6c3eb5345888e110c5fc5343888e110c61f5341986a283c2219068a67f0fbc88184ad0cba4cf6272903ca6774c3439f92f3162d4c0698091ff229a0074018838b0ae94ce61488624a66f0dc482f5335870e15d2207c253081d1f363d687cca667135c63e506785220a3c5754e9f861609f474f4f498a824cb215dc5ef1e910ae62da85ef2632419c15c82bb0709183e30784510c7d4cc61418216a65f15042ba532d874e16727fdc5ef1ff54cae2f785789f9313947e4531d89ae4c723b0c7610f721f0c20682550ba14ca627284a8a64f118c1f78377088611ec20587650eed237646e8d1c8fbf118c3ef532581520622991c46322053a7e74f824326430074018838aa61b1dcc3e186890cb21a1c986847a992f1a243438c96a63f0ddc5f7531d89a61334636531b8ca6417a98cd301229a15ca98bc5410cd54c562698c36a627151c2a292a6a61b0ddc624530b8a063712741c6610caa3a0a984c6890d0e31ca8d0d1a122ed4c1e33a867316d1)) (q (ReplayFast.packedGroup 6 0x4c2c94884d10cde0954128831306fa3c8a128d30b09a2094212bc66f04ae1f0c3f08fbd0f9e1edc312824b2111096e223862884ab12bc61842518a6a30541f7837d142e096c2e8825104a9095e12b87cf0f461ee497282512111439e18f90e6a61b17c434b50e7a6164c74986832921cd4c4e0fb9109a2121a02873d30b261219bc8738b47062644741468ac2a1cf19bc98593090cea19f4189867521ce0c4c0fb8ae6a61b14649858c7709924c24337831f181228648328b108eb719bc343875aa213442497252559976326c92a8c1ea5df1f9c95ac7a30ee64b94881847ca4ab0c4c50b51fd85e20b1a873d29918094106178913ea0731de468e4d558f561c4487348ab9aaa4a3a420d0410f41146618f88410a3205e463c88410a3205e460b8caf20d2324c8fe83130d0e19c4265911c908305e442088ab0a32306c189866f26662c7c1469069192e447250bc687207122ae8348179108214641579255263a126c4558a1706264ad2455c66f18164bbc1898f2284ab09544555305874e168a980cec70f554bbe1bc8c42a56b3b3c6055255a63a31b48f58a16a0d311bc0a89068a4071e948f951f7851a2c228f5c31317fd210615782ef10820b1c342816f02ee0d2c34b86390be140e61f79038a2bb0bac372510381fe47aa860c053245542a622388e4a12745a468e4e618526189212bc5350c4a093412b8e61211314d42e65069855e40be95a91fe9e471a1c89d892c9daf1c843d54e9f89a213246374dcf86260a4487887678ece0ce26d6d065160532763448687193934661498fa6943b14e433b85f512ab08242c348a7886a256c1fe485b896a1e1e4be85ca8a330c7c28c475ba05e1dba28cc49b02f20abc42d875b0f0e30049858c4509a6287458a84430a311e1e0bc8787261632723c3c4d10ce205e4343895502a2137c8ff830b25921e1c0f680ff09ca118423e87790ee61e54289878308862fca3adc85b0eb6229c9858c72914f1d6c337885b0936229c98584d106264cea453c37d09a22fdc4fd8af1088601d47ae875707711d6e42d81790d0e1d6c98584d3114d1d6e3ad84d10d0e19bc1be892d0f4e0c4c3ed475b90b6126c1be84d1125a1ea43ad87790f3634648c684430906118428d851307721394096895313e534669858bee90b705e468c8dad190605e424d8d191b5a13243448c050cde0c4c3b787a51b9e0de4221885b20d227026e7ca0920ca2c026d6c4c90d1219c46d68a31184641945934dad86fa36b42648313217d36b65788d6983ee283a50bc66f07de1a243f08dcf2182285a68cc17909363a7c6b484a125d613241f78d191b5a30042648689161641945094dad87de1a246d6838917da0de48634ecf87de0df468e8ecf0eee04d43de908906153a7e15781790d060b14163914d022205dc0ff8697227217c43158e83890a1a6a6d6c66f06261dbc7de87a503ee4aec4964d6989921a246b4932717e64a9c57e4d6988c6132449e4d3986fa42fa66fcb2720ca28c24aac4d10ce22552607c66f1f79285e3be87b7267d283e1be8d1d1aaa15724aaca1d162a4194606493d86fa4572453cc6f17fa2c1c507866f20c9225e1b882ba90830abc177935a906f111420547df8506258a3c3c4df098224f46b480c525451e0e34390a882f34c2c0bc47678d5e1d0a3b0c67109a221ca326c4cb08c60b2c2bb80ff1e450ae6062845682f34c7418f8179192e0ae463e8c1b254e2c7a15cc7df063e05e464b931d057224cc5ff8b091b5a0c4c146840d881a320215cc7df055e34e446a817705960c7c0bc8c97029a4d34977931d0572252c989936322350ae61578d39026a0ae433893230f021e143f487f90626307c87d832916950ae61578d39026a4d34977878282f31f7c98e817905724c246028b0d181e0c4c1468c8f081b19b488e42b982f21f7c98e8671057225546088dad114e0c4c654864f0cf61f9c9b0930c85734c743ef81790ce21a2420684630c9a30c415c85b50d022fdc3f38377106d0ae647f85ef057240349ac464d8d1219c498e8a17095f0c4c8ee8b30881b36b444b884120ca23fa0bcc7df263a1a1c0bc8c0f081a24bc9b09340881b1a1c60782af1a7204d42068c090cda0fbc34384af0b4e16d43408c0317da1f9c29c84430ec112be15792ef269a23b4849440d87de1a1c18984af081a19b43268b1122060a343c3440d86261f0c3f087f9223a1cfc3be8767049e4a4c256850f0819303e15788d51a7205cc6d680bf110a20c476b88ed053a0a3466f906482f319c434387df263a05e474f8c0f0fbe4c744534c0fa63a1f7c343867102f23a7c157934d25de3054478931323ee169c2da8681181e4c7c3f385390ce63a0c51b87dca3ef0abc97788f1269a424e98985ef05723bde4bf866a914f0abc46a8d3902ee0b2c18988a70b6a158c33887c30fce1a046268377146e417a453c671114e2574194928111613a7e6d68835111241944784e47851a439a6d6c5b3114f0abc69c814d25de0ae49a54179855e1f7c69c8135263a05e23c1d3230f061ef41f785ef0b663b3c1b885710a624c4c2e58c99022d05e6343867126461e143fc87810fd24c9c0bc83131b5a16d415c8329114e43ec4824dad8d022fea69cc5ef1d3e16d498c417987de19c434382af269a4bbc2f788d525d616cc98c813502f23b3c99183710f06) (q (ReplayFast.packedGroup 6 0x48342f986230f9e1f443b987e90cf6194c5b584d7238514a646093a9241a13e44ea88bf129a18b49d3904d16a20cb45a0830d09322e5429481b7241e29729d4c42f241949de93b867aa4c30a4c88e4fc7929a18342d38dab0c812e3602a838a821b3f2c08693a914b904369308b930a461a6c142810d16a217cc46088bf1f8e18645c691770fda1abc312829315954ea60868b51062a06bc46252618a4606bc46088bf0d3646fc4a68285274e3f1c5a88a5d062a14a47e5c499172914a69308fca8983136c3e1410d839e297418f8b41117e23049d384fd13aa07340d7869b086a14a408684c116ea2dac8b0c4cf08c6041423e916102d14e9e192832301914e96279852ea74706ec26a85148097012c89453a18bc64e7e6bf85a4a547025c04a92a2a73b133426b8bfc9aa304b40938d50a7371ba435c5399839e356298ac4d726294e5e0cd872ca72b067c0c1539388e20dba9acc1fd26b148f6156923c9efb08dc12e4e6f89e2474269fce6f1aea3df469f5391880a172a9c7c6070bc54e3626b84d319014a8e05b92a2a6ef026c9bb538b81720a7274bc68b046e3a5a6b3c14f1acd4e26237866aa70f031c14e5385a4920b2a9c1c1e1048d4e0615782c6a6ff0c3c987537d88ae190a9bcc1a50e594dde1af8032a6eb2c241048c7aa6e7038408e537186d60fd29b7c6650aed329e9ae8ed5194d4db618992f2a6cb0a0410c5361886e0eaa9aec2ad0cd54d6e0a584bea633191c98c8640a6b3446c15b9354a6af0adc3355355821e0b1a9a8c03900f14d2e3db85cca0bb0d7415b4e81838247c26c3d05d1b0e3a047ec5345890a44e29a0c5730cce15142a382cb2677043c01942b785620acc01942b5856a0ada999c4890cd547ae2378fc8a0bb47ac82e5319885e115a15bc2b700654c362168456a60b003c440479d80be1e7297fc1c12523134c221851aa5030b3416582ad05e147ae11382211b1d46561868e7ca17f36ec83d8225205542f60a38182a0d311cc15b866aa0bb405c7408da4a07701541c582ad245d03be07780f10cd540be2d485a09f93137c25e4fb997aa022c56c4ecf83aa060a716c683213d370622290b29acf11dc25f4d4d888e0824813431b863638b24a9c9531a9a11d41fb4d3986f63c8a639c46309964bfa5b9c53511b52d26229928a91bb14d42e54149863e0abc0a4478386fa1d6e26b90be82932dcc0a49069065223743ad87831692132c1898d389693135c6b3478389ae19bc18991eb0f051d6e19490690cde4c245a4875b25022daa5a4cb49099a19bc18992810f061dbc3ed87850fd21ef41f791771d662da4118894d1f920c2a5a4cb630cea304c58348dd82f20ca48348c7311ba0ca48348ecf09ae2d22639cc05168e19d443785350f46236c24b8bec96e705e44c1c4e126191d6e2668c7289870bc416244558cde21ca0a4c2af0291103e27c894c829305e4270902f1b8a103c22a898d1952118c3ad930d0292130a3adcdc5252247f48ca414988a6073c2708697116e052482e4455a05e05e46e2840f23fa0c7c0bc8dc525223b3c3378b730ede1dd43ad440fa05e05e46e291fd09c2323c63b83ef081e10f422a8c4106f240ec205445588aa4c32207cc8f1b8a31dc1f791fd081e073c69d848b09ee125c24683f914320e246208379217a3ee479090c50766049c6e091d31d85103e6e28c7707de14d4343866f18120c4c24b8c4106f21f6c4c187a70eca103c9474dc589e23712817c49902f13b2e315920c8987130c6548463099605e469d84e5090a125c8178c69026a3b2a455c8ab1a394bfe9a887e0a4eb3b5c131525582f2483e27086969d970dec76584aaa3fb133426b8c76a32b323c8ca8c30a3d71de43ad519586fa0c4c82f5103a09a1a6a873c1af122d095e2fa8256a16312541d3849e9ee34da47b8497d8b9625f425650538d0e133493a4cdf8cd60d6e2a5835a993b19d46094c97806207fa609c5352161302e23385588987054426191fe96e70c4c60a4a178b5e4c12280c3e50951130e0a8803109be3714237850107ee130a2afc71d0e7d14661be87bf0abd0946238923c82f305e41288a170a3231e418f8179195e1a1c60b866d06522dec26b9280946f28dc23e4519863e285c0bc82511826134433681790a32308c9858c9d19bd146626881790a320ca433686870f061e143bc9281055e4c2c5b9846308fa03fc1658c0b2299146628c817906524c2c60682af169a19d426884630cf61f9c3b9847d01fe47f2609c4d31802320c343866d06524a045b34a1784a214640bc8c87063e05e428c8cc30d0e32cc2688671142e309a605c1352645285e189911d051a2caa128c31f20a6439c12883292616325c3378c0b0626285c882920f2239285e189866f263a477450b8b1298174c2c60d8c0b169614d433a9195055e0b2c07f8c12a0a70c7c12891eb21ce4c2c64b930b263a414a356c2910d59414e1948b650cea414a873c2510a3232049858519063e4bfc92a425184a2439a3b0c60d129a19046d5863e84a30c7c3b0825088cf1e9c233476186521344985876111ba0c4c69c8d678cde2dd487d92810fce19643b98d6691bb30445a8867506fa23723b0c68726320c4c3b0475b86fa1d6c8818482a6330ca415784d126163b3c5a4cb490cea422633d90bb0fcd12be969868084ab142434d42518a32) (ReplayFast.packedGroup 6 0x16ac2d489bb10fa28b29dbc4450c5121f643e8a029f8f18342d385ef1f8e18fa9dac6130d354ece21d84331af54ec6309859e9fbf11bc9b84c29985208dc5d14f4f9fbe3d3c6c54fdf9fbe08941118fee9fbf3f7c113901c9dd706540c781971dd5355e02d805d00c2355a6d5cdab0d35210626584630a6a0df42ab83ef108146962a491a4912318cc44850e18c0e35ea707c16702c2383a6b1c4251ac5435633b904384120a52397c72f21dd3d1633884d90f85388682190d50b02438270bce1702ca05847104e179c2e059c7a24e879d0e37ba73fce7f1bc93a1e74a81631d0d39fe73f81631d153d360b381651e9938e61128e38a72300ec9c853af844a1c0a9d6d17d04310396072811ca75707b412053a983da443a9d2c58f0cd54e461138076a71f0d5c20e839c806f00dc03c526b818a1162736c42924d5354615582fc9a7b39b46a88d3ca5bb049c6f549a79552269c0e08a7ea5a715042d4857284f7079c13d8216a58b0ab41748053058d4a5e006801321d1491e1ea9140a30f109c20d85129c5317b471442d980ba017c16c4283850608728afc719092904ce0998482a2171a6c281909988660fd2180c6230602155a848c5490b3d42361749174a10f0c443e1502f85d246b280fc66d09b60c544394ef59dea172a7edc05726ed3f0e28191ea9f43457c25548e58d1606e418888e49f2b12440f646c780b61b1a7a9d17d04353cb601c80e302c2034c0a1939b00f13c3604c827b01913ad620e835707350916071818f028507be122824103de178274dc3dd1cf714849864e798852029c00f83f49cdb04b40958e6c9c53150c2f14d438c1219024b7c6090bc525b60328f5312da3a6c0958e7892db04a40968eea92d30f942f0496589a6350a4b0c4c909aa2182461c4471185252e1d890ca92671344491491580d20194479c46f0a06125245ac129024e3602446c4d9261d21966c785811b6520e606a80d3067d2056923807a81430284446447f80ca39ea050c0a108fd15f6969867a852b0aac16a40a1801e2454050857d0b6a258414a896504160df4499457d852a2594339886f0afa02843d1829512ca03040338025002e34ac4b085ef01520c847ca8e390146219434b84df12960fd482183ef12d218244b3457d81421ee414a89650cda02fc0348067002e23cc14e8313051a02a484c901d2116342472585f30c1215f43e1939112d10a56050800f122a081e2d7896a81432054103806900ce02844b7811709ca0a2e80585a081433ad445a800f122a20544b68e2912c202842f9806900c619d433d87ed0d5e1894311843d07c60dc441c929705160a5275ac96d014217cc03380651c2a0ab44b78eb505cd205610380a10be625b400789150b6225bc40a938f11693ad617492c511e520564b68207001e24542d8896f1c52258405085f30cea19ec3f387ed0f461abc312883905163ad414ac28703e608847ed428b92da02842f986750cf61fb435786230c4a1f9c3dc8207102a105c145861312d20ffc46e428b85160a5433a867b0fca1c9c3f387a3252e155c0fa81f90442197c29b901305b13ad6972861312d138a61038e290b563f0a714ce29040d235e2a0806900ce40ba103c20708ff25bc007849b1229081e4b68965014217cc339867b0fda1abc1038e6111e5081e05089650ce619ec3f687b30be60c847ca85870fca1c9c45a865f05a902867d0820701422594339867b0fca1c9c19088b51f2a0b54155831f11ad03a62598696814325b4007891500ce01a42d185ab12c219b4103881500c601642d283210a62199c2a488b512d219d418f86870cf6442c8cc88d71d6a1f9c3f687e503e607e415586af0e4e0b1416a87dd25ba0d141a18221040a088c050835301d235cc667862508fe064406d9090840f019c03482071e8e25842d1896d001e24542d8896f27524e9445a420792da23cc14980bf054a20544b290991e1a3cb44b785c30ce619ec3f686af040d3c367868fa192de3cb64eb81169e1b25944b680bf054a019c4798293203e17d44b4896d11e62594339867b0fda1abc387800f122a02fc1528293213220549d589610a8617b4103822907aa3cb2103c00f05264264034806500c6016410393ad1b523c3484683db215a0f542fd90871f4241f406b8191025600f48c353ad8b02189284cc06900ce4264845858120394eae33c806900c6155410585bd18ea0dc421e83e2a75325b44798293017e0a942aa867900ce0b3c9d4896927563e542de901ca75701a403385490b494ea633a82cf0cf2019c031929903e60bc46c353a58d021fc419483210e8e235c4798293061a0ce29c7d2c5064223ca962c681052649e2003c417000d4a260939288a34b17ac9c74aa195424692737c4dd1cdd359e26f8d66a027017480951b980ba46e290ac1a92429471e2c092ad238e0842944c19126e534361da803d00f11c0e38186bd00ee00141074b758256001c1d991430fe600440018d0c9023023c4084a5d8d161344338830d1fe514a633792c4821b2dd4086830f1681043608685292512297448bc4f9122d4a265ba8315063e2d425bad3a516d6131c4ea8499172a04342948fcb16ea118c2708a5d020a11f43bc92890cda1fe29d2c10d0a52470e27c852e9f9713749d24b9380aa453c08948c1836e4582294c43d092e2d742948b931f96)))) (q (q (ReplayFast.packedGroup 6 0x3b12768d3df1da2100c6f953df88120ffc6f853dd8b4a17029edc44119814f6602b83908dbf0c5426a86de9ce70c5473950918c0e4242693cd2704f6469271cc1a5061534c67258e391a614f5e6ca8f4ea7ab4f549eb81c1037229029ebcaeb036e291a9eac9bb136606ec4ca4eb19d76352c1128eb0a7a703e40aa53d1862a0c3453253cf9a562bda9e6c2ef17d94d2e1d983af1b8d268e2f583ed0c12268c34d863f09ca148408b5049846e4122965c4d32151495e04a809724ad456e223851aa0a30c3c11b82910e5d38fe231810508f9384687d915b21dd238611b809b012a026404b80a31c7e38441f7813b11c1217e26d84d710bd1cd639a930e9263135c266893092e31b0c474897109921a2405b8095012e241c0ea830d030603fc4a4867125951e1e1f7878709510eee1dd92589f6319bc7d84ea9846e17d48284ca381360264651459d8cce167238dcf7d046e4d2c38d4e87a3ae43ba70ece590c8d386604a8097030602dc0ea84e11cad361626a83110d1606ec7544d2582ca3872691ce191d0d34866918d851a42092c6924d85849e094c6c24e7389aa39ca90dc0b9016e00541994d9d85d61a126c1c16303891b0e04c80970d852006400921b0289348e6918d8304b236728aac54922a9130634384c0a7974f2c26784cb14cd4f2e53484d917754f2604c809b04794f1e343930ea78b140c34d53c38cda1f4a9d0d13f2702014c66752f3862e13543e1519181c20b428c6c0e9144d40ce90e8eb49ffb10a422c4f41a322155a686c0d71a193b5e28491be92fb0fbc266897c9acb167c2d283a70b89333e11f81fe92ab19dc4aa49a38bd618244d1863e982716cc2f79033134736ac320487da1363d041fb44bd85d6476a233c5490c26178a074c87d144a12f43098a290a6a17cc2338a11199e28ac4dd80e905de27d414986250f9e1e8c70f44bd999e28ac43e8a25137612f434d81f7051e268c18f89f506264bcc39f8697098e14a24d1c9bb03ee278c4d18a291efa3b5c97249a38a924e842f1874989224ea22aec68b061a4472233c46713a2333c515887d144a26ec2bd8a2d0cea0a3c0fb90fb18261f9c3d1855c88cf21f451289bb03ee119a2c5c37d1259119e43e8a25137603a417582e9145a27d48848ccf14560a4c43e8a250af6119c2aec55d0ab2194433d87ed0e1e1abc11782290c4a18a406b8d0d04e2106c35b87490c090b8e2d284851f7a0b8c33540e990fa28944d18a2d0d0a16c45018d650b16184c51484bd0d2e3ff41578669098e16440748a11231a118c50d850309be406e2628cd709293ff6263866b08c246345084d6581d2268c51686850b62280c25e887d144a35ec5148d650cce1a5c26382c5058e07cc07f92e514221ea41bd8ffc9acb1a6c80d869b1a660ab4242866a9a670a048c1821703d20b12074c4bd07ca03a46b2869b091634cc2a485e304f61692699c3e51aca1a6c24580e9213634cc7de85a50a960fda91ec1f725c93ef614089629acb268c51686850b62280c43e8a250be6184c514853511ba1eec453c7a511b503a64d18a2d0d0a0ab407486130b164e2445340e9a13612f434d8d651a6648f407483fc9a670dac25b83fc934712f441d80a1134628a42a486130bc635ec69989d1055a19ac1b591ad22ea014c0f080ef006535962a482ad0cd612f43098d7b0d364ecc25b93709a6712f44d18a290c2635ec1f2869b0d2e13942598a1b1aca131c3bf84a908c628424d1c5c71a660c5c18789a302f2278a699c87d144a19bc9e18d331f794f0e26384bd0d2d45f60f9913e9efb0c3c7be4f2583da090a25ec87d144a28441be84bd199e117c1c48a2b14061114716849e897b3c941d384bd14521524309917c897b3c9443e8a2514220df434a892d0f421edc9e1869b092a12f40d4802f0a964d8c1728124a78713942818841143545f61d390c58cd63e562d2917d1f2912f62e3887d144a17cc30c88dd07ee0fbc50d850309793c9643e8a2514220df4332847108de286c862849f1e4a28a481ec53507de24b442087a109ca1edc81e4f25874e184c88585a50bd2079c1408f251afd431643e8a25199e28ac2378a1b08e228441be849b1406117c1c48445218a28a424293b4a18b171c1f783fb21894f062f98cdaa77f1a2c9dcc311261d4556309859c9c5b38b48654f9585020b8c10b4ccf90fa2894667837d1421333e6678549145221f4512892d0f4e1fb47ca868114593e5666786650c1a25342d686851f2a122c2d14f9585020b744b14d3383ee26ea667c94d0c1a333c51685ad1a65333e43e8a251f2a17ac5148ccf0c1a16bc9964f9590fa289430689bb262628a44b7894d1f2a09ec80dc48b0b493e564b7827d0c1a253419493a11f2a0902667ca0306f2406a43ecccf145a028441d8fc70cda4ee443e915513ea0a9c1898d0910e6135c5085155a2aa21f46678a2d014220ec7e38a2b2772150417489d121f61fb435786250be6167c13d8343063e38a482789e3046e28a28aac87d199e28b4050883b1f8e28ac9dc854120f60a9c19089d121f61fb435786250be6167c8aa9181277b0ac41624ccf8936028441d8fc71456280c22293b9277a333c51653bda772028441d8fc71456280c222845f10fa425c34293bb85de0a9a9dcc0a110763f1c515828f1375340e681869a90fb028441d8fc71456) (q (ReplayFast.packedGroup 6 0x3cc6ef808f04da037c21b8431087237d46f88df9032e12942e486cd246a1d7c17984210782346c1128deb210a37a21a8c2711bca0e740098de701e6377c07b838d1bde10dc21884391bea13146f88df9032e12942e48351162d0e361df8df304e237941ce80131bce104c02f80f31bbe023c136838d1bf210ec21a83df9bea37c40cb93f70e9e472475a438d83ba104c0798ddf04da006c08d85810e0e3cfc3aa8197071a37d41ab84331be10efe1ce80131bce104c1388de501e6377c136802708561aec2168def1bf237d42c081971e7d0e7600092871be60e7468d80d501a637a46f0834723a90e769438d951be505166f58d0b1bed004e00983df1bd5004e20982711bca017c0798ddf011e09b400d86c90d961d3c36691af231e1e3c8e4875f112237e40a28431085237bc6f98581071a004c08d92371bd20e742e385ff0c3e4ffc152439d805a090a1c6c413073a1fac1c6414581e6377c047826d082609c46f2805f0d9246bc366875f112237e43a791c901be006c0168df106a2092417981451bea10dc2168def1be616041ab9213073a0e36a008d1a86a337c46fc8413011e09b402f86cd0ebe1d3c8e486cb0f1e171c4b38351094a37d421b842d1bde37cc2c083570bfe11141ce4351882600bc00d83f106ae0d446f78ded071a0efc6fb48918826037c0168439087610d46f78df51be212940a28357112142d62ec866a9f9b00840138001250e03242178df284e34fd413849738b3219aa448c3f105e6500a138c02d042d09b61368265005a085c9f7826d8002009c132826d00420322136cde504e237e41368de704ca00b430a82428fe7176c335478d8f1a13ba1efc2df249d0e7e142806300020d0c1ef8fcd05490d969ff8e5c800750646f2400183ce000c1d687f31be64a1c4b98def0002379406283b51bda37dc85a848b0b22123c6fa8df91bba0d94a10827110220e7a001c7f31be6000c20c8df512e606362458dee8007079c001808f073d000e6fb87f312e637bc0008de5018a000c6fc8591216a37b40c6826d04d2379c6f488911da106364b98def000637e42c887f31be64a1c91180011bca063490b82251bd237ac31983c92281000e3f98df3250e25cc6f780011bca017c0c6942104e21d3c8ec80790006467c2478ddca50f035c0f352238af625cc6f787f31be6031491183ab21a60d749438df0a49b37b485a8df6a44725cc6f79207879237da4b9c973284d46e61d780b492e71fcc6f9819f1bc2105c06d8b7503cd0d9621183651bdd1fce3f98d951a351fce0cf81a9034a37846ee924d12e6450c3f949739bee06b46fa9421035237740d2924d033e37840698973240e37bc1b28ddf011e00046f2805f031a46e43644365884e107c6fc83651be146e60008de5018609a48dc5207834a377c04781ad1bea06a46ee94211bee00046f2818d0186108c3ce91b892e70eb41e88ded007a25cc168436586ca0d228dcd2071bd11cbe186872e864f03540f3d3f91a35000600093f527f900069fc8ddd0002507a006cde71bc6092c6f44001800237e4a0581df03ce378ca148de68003346c09580d3031a5094a0e800d0002000c01d91b91bc609ac1378de9064e379a006d421001a034ca0e9223073f06946ef400da7f2346ca10800c823f1b843aa839e801b030c0068073a7de0872006d4271bee164c6fc85951bde109468d800d1a36030c10b81df1bc6089c6f4829d1a3637ac11383431bd100366f78df90af60634167811f0dc21d541cf83a100e6003400891b904de4fc2a05c0c328160862a14c24b1bee40dc6f45421a85250846f054298256509e0d48ddca8430674a108ddca84b10942138def2847122c6fa54218256507e0cf8de0a83b0b3c9fec0c327fa085aa0dc2cf042d0c9e8c08327254150662ca8df6a82f44cc68d53f1a7e2379a109cdd507550026004800b04255056140827d1bca379c874824b1bc5384e04881dd03b6384c6f18225010a346aa09c8051bed504634c8df483d707a40f58e00a81f04aca06c1251bb933ee0cc8197032637746ef8cfb1bc1502e2c98df6879b0f346fb54038b8e09221efc019013637c46fb912907be500c6f95409876614846f95407878a37da921d22f248550166f582e11bb9500e3739286a8030eb489443d9886a37c46fb83d9250d03769fb8de901ba089c01d807b0d6e1d2ca008de5060a5012a00d3f71bd20374113803b00f61adc3a594010af6500aa02cdf9086a3ad46f854039bd24afc1258de6a803484c6f8843527e637e29ffc3431bd54ff60ef81e905954fee06b807aa7f310fc6fb53f787660ebc68d86e71bd91f168748de50f8a47249f9857b22fd4fd61708deaa7e70ecc212839ea7e309ec9f7c2dd1bd50f061ab83511bde37b41e0804a9e7f024479f53eba472377a896d12d1bed48de11082251bee378c68d90e9225a37ca874cdf7060a021c68d430581ba09c411283b31ac50766134805f21d21b2c0ec81dd0f1e379c2ff9237221e171c18291fea49f4fac6f0924f27db03cc6ef8197091a37d29f5c18f0e32377a9f4c581069e10941d053e78a4612529f2c3bf06912f363438bcca7c7077c8d653e1858a45d4971c05302253bc618782ab25c53806243866a9bfb37f4129824b1c0137f66fe824f1de14d6e26f935a979b1a243458bcca7bf428c6d84ec5a50e) (ReplayFast.packedGroup 6 0x862004c1932551000e01780031bde004c6ef80f901f600242098425084610746fc8df51be212ec85a83fc801300840138001001637d403f8009226a37e2004c00b1bea01fc05980131bbe000c6f7800d1bba006c010922d1be600246f08b75282d002603f800b1bea00840048de9004e06841a393868013000c6f780091bca16040058df500fe02cc0068ddd04da00840139237015a06446f093f91b6a346c1828df280ff00246f280031bde01fc1428df90b0209dc13e8de91bce48dca0a8f371be61c1c3aa92ad27d237c48908dec80ff01fc0098ddf001637d425d8df1094200246f280031bde16043ae85c904fa379a059c021004e000494380c9085a37ca005c02d01663794140941b01663794140800d1bba06640098ddf01f603e413680df001646ec04880931bce37c41848e030bbe19aa005c02d001615ec10c40b393ae02cc6f4800d1bba06640098ddf04da037c00082791f9a03cc8dd80f7059e37841a38333029a0742079c0131bbe00bc01680910126379c0798df081ef02cc6f482791f9a00346ee819904da037c8cf812b25ba0e7c68d40b3803602cca0b40f58b0248dc05640b3864e00346ee8199000637bc0098ddf04da00bc0168225015a16046fc8df7016602440498de71be209fc079c4350bba09240a983fc816700346ee826d033237ac06f919f237604ac1678de1068a4862056ce89252e0e82009c0ad002637e40108027000209e47e680c9002637e40068ddd032a023c0018def00ba09b42098435085e1b346f88df30eaa03ca056c0131bf200346ee8195011e000c6f7805d04da37a419380ad0d9a1d540598435085e37c46f980f386ae4fdc1cd40b39bd20c9c0068ddd032a09b4047805d015a1b343c880131bf21a646fa800d1bba065401784ef094212941fa8df0815b004c6fc80031bde108ca08407f850a37e2009c0091bca00346ee8195011e000c6f7826d0b021094009807f1bd20e3407b8d1a80ff09dc009c0031bde00246f2858101be00840138001002601fc9438327019237cc6f4842d085237ac6fa8df106863e04400407f800637bc21280091bca16040068ddd032a023c02e826d0d961b348c7875500fe37a491b811a80ff00346ee80091bca37ac0018def084a0654136808f00ba1b2c3c7858106860a7c3014013800637bc21280091bca16040068ddd032a023c13680df059e46ec005c0031bde00346ee80df0042009c0009287019237cc21684291bea36846f84009805a0a049f78216800702cc68d80130af60024167800d1bba09b40178021004e03d46f28deb000602b40cc8191032a04646fa8de11bbe10dc1a280f901f648e44018de71bd20774112820f23521adc1ce807e800700346ee800901ea37946f580b31a36000c009857b059e0174136802f00360084013800101ee002c6f487f5068637cc1999287254a03cc1118df71bc616342c8866b1bf203ec6ef808f0d961e3c30285c7229903ce01780270042006c006800904da004c2bd80030166346c07b82cf000237ac0058de906860ccc95287f51be64a1c79f8de7247211cc07e400b801a37746f580b31a36004c2bd826d01be0c9c112800b068a3784095870322860472005c0130016165c13680030af602cc68d800901ee0b3c017801b0042009c016800101e5002e13683270006004c2bd80b31a36089479f8de700120b3c6fc8df702420764005808f066a4faa090cdf90c3e18846f983c5241a117a005c32703b20a640058d350e4903de13b827d1bd2379c19382251e7d03d6a0c801281670f3400d91288007006c00191311a35000e0098009059e00346ee802f00360084013802d000202cc001812b284a37ac6f08df90b2e0a141a280f39db60cca059c0131bee16542c88de51bf2089420d8de9028a37ca001c0b10166004c2bd800d1bba09b406f811d22861c0c001405fa4be379a009c02f0026481c1d5401380120b3c0068ddd04da037c00d8413086e10c42158df51be237cc0cc8093250e37ac8cf92072252253c68d812b1bc100260068ddd04da037c0048413086e10c42158df51be237cc0cc8093250e46ea004c01b240e00248948d1a8013004c6f480091be600bc9038473075600346ee80df091637d40cc81212286017c09589391bc1017e193857b001a377413693af1bca25cc2cd80f91bf2377c21388108013508c943802f240e0eac2bd8473001a377413680df033210648dd808f0012377c6f280f912e5001603d80050419004e13b8270801b004c02f8df904fe006c13c8df701ea03dc01686c50019017e009805f04ee37a202fc05f1bca00b407a80f71bee37ac17093a50435017e00d805f044a48dc68d8def0fee37da02fc32727da004c06380f31bbe023c017848d1bea109c02f8d1b071a37bc0ed857b079a0eaa0edc38d1bde0c9c0ed8de3079a02121c6c3270b02076c6f190e9225a37ca02fd3ed00be03cc6ef808f04da1d3c8e486cb231e0e346f7858102373a3408d438da7da03cc6ef808f04da004c06380f701ea00bc1c6839d875a504a1c6d2170d8e15ec01e924c86a31e343644013802609c6013802100020322009c2711bca017c0798ddf011e03d4136802708260e740098351071a37bc1df8df90d7610ec21a83df1be50efe91b8de91bd60c2c842438d86a209c46f2839d0026379c0ee841300be))) (q (ReplayFast.packedGroup 6 0x1541c7459b8b3637f46ff475d8b661d723afc2e705024eb23aec5ef0ae51d4e26b893c8e9b3e1c77c812b1b1d1cee17591ac8e4b0a4c83d4723a3ca11f238dc2ad194d1c1e2f993c485ab45b416a40ad8bda02b210cc2190bc51c0e34582ab0fb91b763e887b112a91b368f88ada8d970df41bc8c3e8d8b0f6c22f46bb882e2dd235cc19103891ad60968f2c8d4b164c141469f89fa18de30c869a8c070c4c1878a628c0301a482e45ff8ce23fca2f2ced31b85177e4068f208b3702746fe8eef04b23c1a2cbc01d005a044a2cac2811ccd0e5e0c883968ab31024201908e89274aec249837715f914ae088810f06b513d602a87fe89270df495d443b8d16421a21cc5b50ae502c63a686b9073602c403c442d975e07045cc442788520fd20a2c145082e3fd2210c187009a061220dc053009e06221fec23725c103c60788f6687e3173497c82fa87bf03b40ab43d9a0da0b2a1e6c6dd0d090f1623b847522350f0628a879309510efe21a898a867b43bc35a833c873f13d49ad439d8b5a1d821c6cda520ee0ed4838436586ca0e346b982231f090e3611382211ae10d967bf8d6f044a3dea193c02d003607fa182d2750ab10c06379857485c3111c311429f8b6617ac6c8805721290a660db8e7c84f34b9c2ba42718a8216ac99a426d8a92007c00e85a5042e09ec063926e84c34b14817425382220b2a10cc23105f508460db833b0e8e136c349420f836e2312106c3a71c4d07ae3b3862483cf19b426b887283bb136408288948017002c7258e2f049639020edcf191d7e04a46db41d9834e1cb20cdc19b03a506860e08f74831b14cc18040f7862e406207ac3170146136c13040f38bea188a06fc5f31c51037600d810f264901fe3388c7280bf17d429c871a807b036406e400d808e44c2005c00b209e094c7f7400b84b2093c7f24005834a4e52001c2752302423414e40018002000c03f8dee800300f46f380031bde01a4000925f03b2002c6f28269064e4fe468d805b000a000c6f784311be2024c366873b001a37cc21c8df90c42031c01e8de70c02171c2438f24807b00346f98005000637bc0ec800b1bca09a49fc8d1b044a0c9c02d80911e7e4ac43a7857b0f1e476401a8ded06ba00f48698cc71be237e42e486210c0100f69fc8d1b03b2002c6f28225001a37cc8ec80351bda000c1de8dee806b00f41da93fa801b003401a80031bde10ac02f8df708b2496431b80df1bea064c2958de081bf124c29290a480bf000c6f7842b000a01a40ec800b1bca09a49fc8d1b044a0c9c00080df1e7e017a06fc1d900163794134832701be37c404993f91a36016c0028df91cea1c8c0018def044a00d4000857b224637b401e848f2366377409580f31bc100d6001803481bf000c6f7842b000a01a40ec800b1bca0c9c000925f1bce37dc1e290d30af6384c03fc48f091637740cc8df4800b000c6f78069000250946fc80051bea106420f8df31be20a148de4005831a000e07a8003000203dc167940d00fe4fe468d81d9001637941128269000a37cc06f83270d3e00040cc81911bea37846f594091a8103de0028df327f2346c0ec832700163794134822501be00346fc869f076237b46fb82110e0e1cec8e38df1085239b40d085c720c5037e2c080de81eb108c6fa80051be610b49fc8d1b01ea0eb4a04845681eb00146f981d90016379413493f91a3608941938d6301bf00346fc407f83b2002c6f28269064e01fc6fc842501e901fe002800d1be500161ca81d90016379413493f91a3608941938001060a00141d984171bf201fc6f3809904fe03240328ddd01be202c039407f801637949fc8d1b03b208941828df9072a0014142807f01be37748d580971bbe065ca0840df8332504203fc00b1bca024420b93f91a360ecc0ec8269044a0c9c039c05b1b11002e140800a806b501c6f7400b80ce07649fc8d1b0002002c6f991bd1be201cc6f78035044e378c8d88dea80e7002c6f98067000210ac064802b1bee16541e28cf0806b002c6f9806703b24fe468d800107ca00d46fa842d1e1a03246f3800d1bf2172403980df075a01fc6f192af1946226206fc42d27f2346c22e9409110501ce0068df70c6e179444c4035801637cc0ec8003000201cc1d6800d1bf200d41358357083a024c19393f91a36016c3a791c9074209ac19393f91a36016c73a87230d6e000c000857b255e378c9c880f31bc2037ca0740f384d614b48ea83350532187c22f4073883a024c0058df303b20c9c9fc8d1b001a37e413580f70d4a1b1c2bd803b255e378a01ac0f303325032005cdf703b24fe468d800b1bde105c039857b0b2637e4135862103b600d41138de30f8a180a01ad3f91a36051401a803d007637b46f1856d2455076e9fc8d1b0d6e1d2c9f941d986ca37a20d0c3d108b1053613b82a4828b0ecc9fd412184e60a7208dc27705410376135874e8167105c1d79272800b37bc6f280051bc603746fc830503cd00161348061250e104c8748df9086a10ec6f88df501260d5c9fb92c1000600040cc8ddd27f2346c75a87530eaa463c36080b30009037614383d901ba346a07bccfb01e70664a0240df82565012059c2cf024902b62a1857680ff09ac1938d631bca019c000826b0496358c6f38f0d1bc9004e1ae93e4801b37dc318842f07b61162005c59503d6) (q (ReplayFast.packedGroup 6 0x45c0ea845d09ca23ec98247518ea21a142d980bf017a005c01188eb06651d464768685017e02f403280630b7e1d4434d84e50666045c291882d1a7e23c42b5913e8ea31a1447685bf017e0a9414580bd093220b40508751022e07542728e2b11ee226a47dc0a1051623de773937a91e3008400b920f022523b634280bd002e008c2db88fb09ca49ec475c1ff227d20a605f80bd227e46b419946218b721a12145c8eb0936125c48280a111da403448a88f11a3a0dc423184c905162404475849b120a01a403286810fce1884272869b2016125430482bb0cd223fc95a88f68c431fbc3cd87e70efe347423184c909520ffc289428b922a23c4145894b120a3dbc27c80a1099202fc30f82a500ca018c340882911da1f9c3f787730f36334428a85130d3203fc69e812d024e18846b04f6f922a23c44758497215a20a4340896d11da1f9c07f877319a1252e14588eb11f7127408b428b91d60a2c24d89048517252c47d8dcd051623fa6e6c06900ce152430985a48517252c47d88eb051616ac47b84e500d2019448a849511e223b4230866909964bbc340428b929623ec272806900ce0a2a4a5cc990ce619ec3f686af11d6125c17080a08fbf19bc78f454d8a9a37644a590d88b3b199c33485a10fbe167219bc057066d09fe2f085e704fe4eaa2a6c54d269637327b5c443088e2eda7b3c31714a13d2e3098d029e7f03ec9924f3b8412366a3e6c7cd0c491b4e2fa86d30c453ce636b849483bf151c0ef85729e6f24b486888dc9d933efc7b981611d913cce2188fde9e63060c0bc872c9e5f0a4c57b4e1b811a024c70d44b7896e10cc9b8411f823e0472725cfa71c96058c7b54e51a15e427c2018e509e5b19bc3388c869dd7135c26d8a9c9c170d3c03084252395381e335847588ee11d4019480d9e4e3ce42048e0a8bbf20342ef8e0708123cba08ac11503223bac0cc8f4a9e4b2ccc1488af49e433f4c7e285811f253c7615280c708b93c3626991ec9e0f2fe454981bb18a93bce122939b00ed3afe290845e9b07360c2974e31834a0c1c9e94d0f818a117236ac5b913451b4e1ff85ca8d9f19cc8cc45c9a2ee3ccc970434da19e41842e490c683c7136c26b8a868217135c8024003800645d416382b301ab06a4092400381aa000c05282cc80070b34085938103c641dc001819f068e09dc718833283c74e040f181e1221d078e728824f20ad042e75f8f191f5e03549c082cd058e19a408580a51ca1042e0c8812701c2343c688803f02ce033408591970da60cd437d81c50c06134c779911c81ab035416382b32702078c133c1830316137c9bc41e3a1e60b3206ac26701a901de01c80d3025a01da06acdb703c645d438c80d483c73afc6db8039059a45d40af93811e32076c07081e302161b5435e9183204e494494e907683c70b1c1599175039204940f18f1884cf489416641e3859a078c9128db683c73afc07082cd22ea057c01c810b0daa1af41a3907724a2460c81340d5858e0acc8ba8ebf04ce45d49c092d100ca3afc7b780e3011e00e402d82c705660b340f1815f02161b3c78380cb01aa394483b804f00064a84019902720ae0d3496b4f079d7e00e40af8f6f01c6042c36a86bd058e0b3403c8f07213e0ec424790a69e0f078c02b81ff0ada42e2779c24f2752415a133c12d024a06747d740918122099c3a7430586260a340fb83049ddf135c1be87bf1c3d167e333859e9ddb139488c42d585aa0cea76dc1b922c13b4e09d8d509d1b19bc21d4e89a3464352704ce0921a939d66a892db21a939b61d584949c8319bc7914e3f86ba37b41d547618b5e1d82378c4e5274505a60dc816925be1bc26bdc6131af538be0cf927a9c33199c332812301f9384e26c813b08c63e846a846ed80ae1bb2701c4d5200137fe5ed84d514e937f626984db155921c67a287950ce20ddc22185ff0a36059c4384df99d3a37de45a8eec9beb4f4c8ac81549a8307040db8a6a9557350460d8aab036e28a24d5ca2b13fa06ec4d54df3801e3bca6ebccbd1bae2af26f8c99d14ee07045454def8c124f126f6c50924d137ae309926e832b063c0ca47918a921e426f4c4cb1c7d1ad60c786b49bcf13448714de585de38620a4c555029135be1e18d6e9bc7105c8dc44398bde10e26f0c5ad2121377e2a493b0806f032c01b424582c209124b7c5eb12dd37762f690949b8717ac870415d834605726dac673261d198e33886629b43133499f496b8cda3e6a151c2a32429095e34382568a33135c28c476192d61d826c4c4d122d5360e26e91509aff134c7984d7189964c9a6b7c42b127101be03793728e7b014c39e4195819a360a072c19501c9358e79d90a685030a0410e4d419a8206e40e08a809a833e644fd4d3589a6422268dcea722f1342e2688cfba6364c3a44bc4610cca225c23d46df83761b7a663c4d322b5329e28188550546237a639c7c308961e5466d8c990a252dd61b888a0962f475c6a845078a0e46fa4b9c1c11fcd253e10a81f0912b19c444a48dba4f219ea44cc4d72175077633881dc912304142be48838a662552408c3170edd202e18a926090070c543b748018cde14cc89d88da8fef0c3498747f589e61a6a3f5c5a905d91f167da8f1d025636f23c9d3a70a0e444a282c50526b51e463098d7f0bd11e3e337867118711e367ef866a8ecf) (ReplayFast.packedGroup 6 0x206c418867521f6040c3f6870f04060f6c1158dc91ab6047c26a9152823f064c211811e8407019c0318e37107e366a093c06700ca018c0dc81271a9e356c10483db1c6e21b20d8c84f0372208a0b4c0631afa0f6c6c0411d8042005c089811d00ce018c039801700460d0c34b88ed16ed047e4118209023d0476034806700ca018c28780db12da372c6ae8d99100e208c20b819101c208148cf405980da23dc16b806900ca209424b80a1075a00e40b480d700b2143c0968511108e206c418882300f206c487d86b70fce1d2c8da877326e60d64795405991ee0b5c412806d02d2125c05e81d300ce016408e8f9080b323dc16b8065104a008400b811310a60b2c036816901ae07cc24b80bd03a6402c05f8225095e016409485831dc1016601c83ad00b2211c403881b1062208c41f80790d02040c10185ab0d6e1f9c34e87cb0f460dd429b855a823b01a403380651dbe3e2c0cc80e1025204748a1800682d3125c05e81d3201605a423f80bf044a12bc1ed85831f4912be71b894b107d11fe03388391f1d05a601c900b00d2019424b80a1075a019c069812d108e206c411807909aa06c433a86b723b2454c3a591b526e605a44958efd079e108c05a8efa82d3208c403806900ca016441f82051c6e1d3c1ed84231e5101b647b82d7104a008400b8113092e02f40e980a100ce018c0b4847f00da3abc745850f1d5911fe69b8d490a1e351a0b4c0bf00ce018c1ed8eb11fd60a82036c497014201a4032849508de25842308021002e044c05e81d3201611fc1ea84af12da01c40368169103221d4463895d0372081410184e71d2a39a4749834f202505a6237896108c21a043f3877308fa217449781691a42233a257c847095e20c223fc06900ce3a7423f85a11fa1214e03480651fd92096805898485af23dc0398021002e23ec27288f7092e348448a80a105ae206c41888251046214c41a42d791460b5c43a894711ce2574429c3111c250b5e4b0867521f623fc3f289330e4e06e44298861055619fc09382d69147213c45188ad118e22c40828168930b01cc033806505d226149ae4d21863e01ca47bc0731a420d1434b88f7068e01ca690c91500e61a5c05e8021063e1cb445b492b80ce0194781850f1e0123ae034806700ca018c6cd8f0502563c821accde311d60d6423d48ff90ba4efc46748fb822642320eec46303b923de0338063002e008c6c390bf11db15ac0ff4869851e49da409c32100e51f2e434883c8f0f14c40348067122a402c4ae84e508c60fbc3c385f31c410a2e4a38d1d11f501ce145881311fe01cc3418e3d0f963e242d78991052616ac4bd866f05e201a403388ed0e7e1d0c3d186af0c4a18a42f985a50a62155c19488e7080e1572476cd6105151f2e40988ff00e61a0c49585c1017e02f40338063002e008c14e81ff0f9623dc1b247cb817e204c14e88ed051601940318021002e1f2c089828d1a791f2e3e5828b11da0704050892b002e008c0ff80bf053a138486e82430152166e03280630b3604ac690492b8f9601cc40988ff0d0623b4007828b0b6a17bc49586810fe21d1c8f881b71be6483c42c47cb91fe0a2c3e580730d0637dc4c347cb91fe204c03986830b7a02fc15288ed051601940318e1505263aa40f982c30ad6158c69e833f0e7e1d0c38e86af0f964ce411885f30bc63a62754c0bf054a23fc03992470d0616f470a80c1015a187474cc0bf0046090c1458813052601cc47f868305e20ca471e898d1d52239a71ecdf7051538ae3f8874726d9385647f828b00e61a0c4c88df78d021fc43a38d61a6da204a682c56b0d2d23fe03180bf10260a7403380731e9e0b0c75888ed05160a3447f494b80ca018c6fb49119f0636041118f92920b01940318127025a357a480cb7702ce34c247fc06500c636bc0948f1091db01cc409882d09360bc41948825108e19b447680a1122a20d4264828b051a1572476c4971059204e40f9305092e204a475c4170735226e2688d0490270a2c05081c110261a043f88747252520e61ed8f929027227c24d93048f2f06cc705477b8b7a3d3a3a8c6730bea236a0d0c3db0c8501ce03981a1106113a61868d50834301cc3a881a1108d09a63bb853325e906860d088eb0141068671e828b00e6208c33a90fb0fce1dcc13480ff2702209418681a084d301cc6688915106906862688915106a1a24987407391360a2c47682690ef601cc71e88ac80e7204c03280631d32019c3a683ad21f61fbc3f8879b0e8e06842118497122a028449781c1099213a46ba851b01ae01cc19f41a1a1f61fbc3cd8497122a02840d0892e8ef723b43bd828b04d20e0c07f889b092e028426b879712e520a6157927a8ef7139413488ed070603fc032889b00d2125c05084d1092a1184257426991da0e0c07f806500c63a64033874d11360eb43a8828b128e20a416088eb014213440e08ee31aea23fc27284230332402c335881908c211f43bd8747067e20e4039c269044a01ca47fc38301fe25cc3ca877319a223ee48a895c91ef125c0ea48ed817a0754475c49711371d444768e45113603fc7c4800f11ee23ac3f348f7801e43ec71e88a891d71dcc66888ea91db1d447c4828b035e003c71e88a9062639f2475c9151221226e03280631a7e20b23a8ce15017e1a143a885ad054a23b406080bd0932)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18121a3c5331e810cee05e8bb118be316416ac30f1b6907ae86690c7094a3dca0d8c37d1e3d045e0538e63009e02b205ec68f0d0e045c1a38bf70706314c05e8179152206ec19d87450f3606c4378869a836302f434383470706314c1948b5d036207ac283811717ee196c327868f0d3218346308953152206ec16a820916010e0e24c838288ff1a0c9d043838d0e0d1c0d881eb07063184216c60d27890e0e343834718d230f408b8bf7017a1a3432c832916ba43ec3f387ed0ee61c3c23e80ff1dba07cc7238b0086cb170c452435998820df462f4347836237bc0f542d7845619aa150c7e318c50a2e0dd8a028457003c25141eb817a0ca40d882af03d611bc11593c50e321fcc185422b88de140c9e284950cd618541b441eb83624f143438c67022e2fdc2f986870d1e2c0414981ea840b45a49d141b18d121a1c624822b189617ac10282d70e820a841438643087a06c4621868d0c9e0a2c62689d722a50a2e0078689017a0ca45ac832b0d0e31241158c4b0bd630d414589130b660e746228af9043a311c1c4837d041233ba16bc00f0d121a1c624822b189617ac48980bd0cb6193c3f4872b0cf631341ce832915f2311c8b18b5885431a2408b8bef0d1e0ce2145c6890d0e31241158c4b0bd6045c5f7868d0d1e350c4d18287189a099e763896a84571a2408b8bef05221a2430f81b11886045c5f7868f06721d0c35792630c510816344811717de1a1c62480bd0be6184c3048c4718960ca410241b18d121a1c62480bd065606c4103c4fd222508165ac8af90407195c14987cd12a906c60078689122602f419680c883431fc43a3811f85220ce208ec54f2131045e18f80bc821317ac6a140c1a3a21c6446f40bd801e1a2c05e8b990d122eb43438bb5119a1e4a05fd34705c102f63458687176a1a245d6864f017a2ee405f84df018243745db8eb71b2503063458ad3035e1a243458bad017e137c05e8bb9066a1a1c5da89dd085a43747e58bb7087a31d205fc68b14ca02fc0db89dc817f1a3c346868b017a2ee4910896a817b1a2c5d5868b017e2ebc3438bb50d122eb406084df1e2e02f2060c68b13ba02fc19a842d03ae33943418cea817f1a2c3448bad0fea1a1c5da8609176e17cc347829103d502f63458bb10a1a1a1c5da90dd1ed6117c1c4837d1a2d02862f5864280e74d6c93d4069a2e6146a033c69b0be60bec32f85cc80cb4e5c0c540598d12445a011c00f02224cea010c549273e17a200bc5e51a51003e007807300420bbc89f80bd059a008c00b8cfd039e138416280591f964924054818680b301cc01082ef001e0b3401180590d0a23c431c849d1ce1008e010807305de003c162811709ca214a007c07300420bbc0108499001e008408b84e50142204c01181f300e601a403288a9092a214c4858461058e134407f847d0eee1dc43d38727063e232c033892121aa2202033c02111ae373448d92e51249008e24d80218046227c40988790cea008407f8067110900860108073068602fa033c67f00cd02fe0118021103e01cc1a38382804b193c32c857c8043008424b802480c70fbc79a40218046221403180230042118c033c9151111008605084d11026019c33d87e70ee601cc010834b035e248c27288530e45019e33a8878804324544098879103e222433a867f020a03fc425807300420c7c1a2820280c7008c44f405980e6008400b91cf022500969828023804a3e240128059001e204c45486751c8a43ec3f480630142019c42c84e100461a5a033c66d020a13642be86591021018e01292708047003c0128813115219d40348067018224a487d828f0fda236c3d985f3004617b47bb8a1d1e8e2482011c0bf054200940338063002e008c0ff85c51e9d030600785ef0bd6246c64e8f7680b320b4012c11d092e204c46380250eee1dc43b986af0e4e1e5402c8207130e19dc039831f2086239a02cc0a102d22642012c11d108e125c0508947122a257440988c700b2131c34a80c100ce0194031828b19a20dc41be897b0212261c104802508b626442238d9702523c02012c0c1004a24541fa89470b6a0aec6ee8787131904764098059098e125c050806900ca018c08e8823122a19d4418883521f61f9c3b98d1d06e2049c1be8845107a225c2da849507c6139421e9152823b2454060802500b204741fa84970142204c263811f115a22c475381b109ca0684039869b0be6214c805831f08c6131c34a822b040a0d2c16280ff254211f433f85e70eee194445f87bd249508ae03980bf00ce018c011831f06860814161818106ca09042cd42058042080e76682668363144c28a88c3040e22ec3398d350cfe22e42da8904823f43ec3f7879b023e06862638073035e05f428a84e510a60d14163411fa1f61fb43d986750d2a019c0328063023e049c4a182071fae24ec0d881a10e9906c62f986090b0e14e449f41a180e623ac1a181a0824f1fbc3cd87ed0d5e05a208fd0fb0fde1e6c3f287270fda1abc08f812712a2081c4ac816992ca326417041278cea01cc18f904311a5047e87d87e70ee601cc66880ff063e02f4010872d1d9a060a08ec49709c60162081c3db205501b66ba8db90a1e36da02cc8f7092e02841d680bd00d201940318021002e0b5c80581d30226209442982cb058e07cc0368059023a05a40d88127108e) (ReplayFast.packedGroup 6 0x3ee1f784cd061a1f847918e231f62475c1b98381047608e42fb81a7060603ec8294303827a04fc8d341a788920a5c859407f80421e3c03f81a7076e0c0c6258c6709570fbc1be84ae86071e3c010807f034e0edc1be84d70606244c6268c491e4624b418683110f462fbc54487cf06422d6433a8d351886128e27c81ea86071e3c010807f034e0edc18184a306fa40f425544af9082326479b44ab801e249c634832116ba19d469a8c53094f1a7c9d3430389ae1e3c05e830d0fb61dbc3d387e906fa24b470f830318d1128e23184d7127a2fda1dbc4d7017a311462d8c5f076e2fcc251876f0fd20c8487d8b5a8947317462f832116b619d4510832116b619d41888a8d07de118c09a82f70842313c22387130cf613943f3910d0d3510862708697039e10841f3c0a91ead0ede62e8c4507de118c26b80bd061a414c3ed876f0ff2446409a813b0eca1dd43cd84e5151a09a46278cd1198e35fc07f81af013a060a134c00f123e1a6c34f828508b233720f5c00f0d361a7c2f982851eca33720d3c4d7176a2ec45d68463127901fe03f837d034e31341058c46834f135c23185d7127a318203fcc4518b6317c62e806318b100860f5807f04d22fb47f08021034e16fa134c07f187200840d38c3b187e30d42668269026a1e3c05e830d0fc2475c2bf80fb8cc20bf203fc1eb071201fc1be80fb0c72312a07dc07f06fa135c01081a702ba04d42318d1d0ee21df425584e50d3618549bc802f01f639b203fc269004207ac0d381350f1e311462e84a309ae02f43f0807f0eb61df427284b50d360ffc9e04269804216ec0d3d3b50a920edc0d392490cd507ae28a81eb07ce07ac134837d09ae02f42538c4708c60c3c82f44a786fa42dc3d387ed0bd245dc626433b88be432a150c30d20bd09a626b833a83d72ec45d58bb91fee2eca010c2a1070607ac9da861310921d2401041eb83d616ec25782691876131c3c785dc84d30a840f58383095e131c2dd84610f1e129c1be84fd18c609a423d44fd8b060df426385bb017a18142ea44af83d60a841c184fd095d15fe2668511269e0ffc2bf45d5988e14445f744fd89fa3a0a2ddcbb10bca2eaa0f5c1eb0a2b1714103440b913221aa103d1551bbe44943c841eb8b760a840f5820707cf30d46208c3b061e19cc26685d482db028c0b64383a6e212dc889420789ae0a842dd81eb08c20cec1be830f017a417a0f5c38917622eac5d68bb917660df433985151a6a07ac5d7820726e10a86150869508160e0c15084c70f1e0f9c5d58c3b0bbb2bdc2df86850b0202f43f0872721aa0bac5ab4581861a4f321f3c58106fa17741f38c4a8bbb0e0c2c0837d0712177431cc49908be310c2238e2c8bbb16043c184630542131c2c085e506fa0e2430283e50b7e3dcc17b8d1d20c21dc42ee877d26521a6a302c37d071216fc0f58ebf0a3a34748658777088e1e9c85b8c508bcb0df42cdc63917591606150838317621e3c253c4a3098e316405e87e10e4e16fc57e868521aa0bac5ad44a3861a166a1c1c2a10d2a0e0c205c5490c2635ec89290c4870716ec15084c70f1e02f42058bab1872310461d867307062fb42519125261e30ec61f8311150e138422f8c37088e3de486c82f720de177419090e50da2160482344a3988219cc61a84c7017a4c3c2998673187e02f41888a8709c2117c61b844721be3de425382f523410e0e33984c70705102e2dd84c707121e3c05e868d06fa3dcc302865f08c60df432d813b0bca131c20584a28d1b131c05e8bb118be31646da8c5918ba317c1888a8d09c2313c09391768cbf2edc6358c63027619cc5498d3509c23152302cbad189a311c33987df1a6a0c4462184e11511179654784e108be314422390ca881702f429990b70fbe102c3d044a3898e02f485b85110f4e2fec3f69176881702f417a86a70ce619dc1908b60870702f43fb42a187064494251909b07ea0db420582a08aff4d4c64c8058881719ac3098f9485431e3c1508c350816160c5f6440b899a30fc05e927e85431e3c05e84d705422eb46228c4706fa42dc3d285e485430f9432f82a10afd0f9e3028c6285430df423184d707ce44dc68e813b0eee1dc43d387650efa42dc150840b09522a3c628843d09ca34ea2bfc78f0afd197e32d8bb08baf0df430245d5817a4c3a251c383224a128c2e2915489470e0c1c480bd0b76128c5d68c45186a3134623837d09ae19cc7b987df1a6a0bdc62190610bba4832251c0bd099a128c2ea85bb0712175c1be8f7320c2196c17b875a8cb70df431ccbb30c0b42dc2f4d0390f51175e266833a8bab175c34b4383a7520e0c257c849017a12bc424878f099a17542f48bab061e30ec05e87db0f4e4f3a2f4c4cd06fa02f468e87770eea1e9c85b8bb30bcb0c3c3b743e787ce0c3c05e87df227a07dc57f43e797320c4c1f345d590921e3c5d8857f98ba15fc2cdcbf30b070bbc40b457f899a0c3c05e934f088e313c3e187cf0afb4ce429bc5f324190f9e05e87df17650e0e9d48849071202f425784cd0f1e02f42dd833b0946171c05e846306fa41840f58f73218e0f9c28a82f90d3217a486785310a9e09bc7a09361218615fc1c1938e8a2b2ee45d986731a6a13e45d74511861a1f7a27ec5d50d2d12be5d68c45186a311c1be84d7061e1f7a251cbab18820b5461d4383a24e)) (q (ReplayFast.packedGroup 6 0x4f2150c421054211245d58bb107120df456982ef0d0a0c842d68b3717660824699902088932ec421082a10f1e00845d58b9911321ebc26b837d15a6140c34d84490c122cdc5da8d9d1e4618ac76c93d088931a6c4a685f311062eca210c2a117622edc5d58499175e102e26b837d1eba0ede3ca87cf02d10e0626b837d1a6a0dfe32886531c1a155a181c89910dd0bd621e90e685432ec45dc840b17550a5e33382b1221e25ba11dc67322a507be63393b518c5069e09d8b16827b1894048c29315f9016605e8872804300840488059001e069a02cc0590042024409f878f027a003c14b823a827b135c05e8c451762316c23183ef03de04f41908b5a83df0bbc818413d8a7204f209fc609019f17ac34d811d04fa07bc1c193a881230164010878f012230d461c84cd019e30f45d58bed07de0c3426680bd140204fc27c8c3704330704914413f86061a6a09ec2ab0cee1f1c8e087bb2679033e5d58bed0c1204f434d81ad023a08c413e92bf0666182434d8219061a02f495b409180b200843c780cf012204fc1508bef061a31241be84d71e450a861be84d7017a118c25582a117ed04fe5d684ab176902461be84d70c1217ac09e869b035a0474118827d0666166c04887a10f5217a48eb877917de0c3417d866108f5024670f853101221782067cc4517622fcc231830d019e253409e84e52232316a067cbb117e60c34622846309ae31640678c5b0a7204fc776869a827f0fbc18680bd1325033e5d88bf3061a3114304869b09ca047411892bf019e195417d8737241a1e6c5028973189d033e304869b09ca06b42f58bb117e60c3423180bd027e086406782fb0a621cdc2f087850a01086615482eb091a0b9a08ed075023a25ba09fcbb117e60c3405e8b5b06660aac13e80cf0a6225ba09ec60d05e9033e3e391c10e660f9417d823120e9016601080cf00b204f410c860d129a0c84191813f06fe30d46268b590cea34d42078c4286ff003c14b81a7921e069a14bc4ab141e07dc580413f8bd615246e193b3224a04fc1fa4219801e086411dc913034d086609e878f099a086411d8c3d06423bc45ab423b847612ac634423b88c6133449e837d017a318429986731e820aac1908b5c8433003c1f681a79dae4e9a09ec78f188a30e462f84cd08c604f462d83ef034e31644a6832109ca2d6c2548f8d0f01069e2318c5f0a7219cc19081a716b504f66228609064204f42a4894d1b8642648928323027f00c4883413d8c1217ac1878c5918be0c845ad8675055630e4231878f017a45dc3f387310fba14c410c4059819e00843c78059188a30d4626837d17de135c186813d1e46312209ec37d017a18249068d0b1885016606780210f1e02f4266813f00b208ec61e8c4117da0fbc18687f90f0a04f461d894d09ca12a4329930e84770a5c4a684e5047621045fb429786fa1e3c14b8bfb17ee1b3c5fa43038be63ec214bc30d06fa133481e80bd1e3e318202cc4cd019e00843c780bd052e31045f6830d0d261ce409e8c3b129a370c8d284e507ca08c402c866105f50a5e0108609052e0bd62a48dc3224a0e0c8624297827e0084304829717f62fd43398d35241a2fc214bc23b019d09a600785eb0c1218fc08483ed1b5508ee1868782827f133406780210f1e02f461c8c5f17e6118c186813f18b60fbc829911909ca253462c86730a723f04774413f98be0c3423184cd0c1217ac09f8c59129a370c27283e5095233e4784413f899a04f6339830d017a19f2067c02117622ee45d68bab08c60df40678bb50ea62eaa067cbad175634743bc87ef22ee43ec5d98b370a92370c048c2ad070619aa03fc00f274d019e007869b0c324e9a010c0210f1e0bd4033807f186a0df462484d7061e3c8a03fc06700420bd4975878f019e01fc2558c3f01222fb448683ef099a02f43ed87e10ff23ec43de86af0efa1e6c2f985f70bea368434d8321026a04ec09e832309ca2a1c254842108c2117c61b8963181e111c12d851723f240fa048c4ab121224341f784cd017a1f843ed8fb11c461df43db86af0be617dc11d8da10d3604f409f84e5095211a49068c3710ce096c1c082970d46024203fc07f00ce033c2558c3f121e0fbc01082f525d60c342c08bed0d0a16fc07d845f060630da11cd343186d033e2668067004201fc17a8389017a30f41be8463019e417a07dc00f094d033e0078c3d06fa249c975830d06222fdc54882ef141e34740f98777059a0b143d381110cd2199c85b82b722ca3182033c02100fe0bd4975878f1872316c07d8c4507de118c2668c5d123a246405e87e10fb6414c88c91d70f6e1d94357813b027a04fc2728863151a1a6c62c85f300ce09a42e5823b0472313c29f886709ce35fc12d837f019e469a07dc00f188a0fbc62e891f017a0c345f982ef06422d6c192832301f631641db869f01910ede62e845f189e0c0e22390ae81f714e433b80fa85eb2ed45d88bab09562eb20d3c70310dd03ee2fa846310c6216c3dd82f50f8d01fe010807f186a2eac61e8c39099a0fbc07d8fb10be60eda07dc0bd0f1e30d44868c3d187e242461c8c4101f62fb429a8311150e0edc2f981a706050ede61f8c35187a0fbc34d920d26d2117c61b84470b8a437a181c3ef187e3bd44be843d2686139469d8c36834f2fb41908b5707de0bdc7598f8d0f75) (q (ReplayFast.packedGroup 6 0x1cde018801f03fd1cce26b8c788a0b11bc28247238062090238dc4cd152d1c4e18a84c088a3114406446f3a63a4c3a378c01f25351b4e26584d1178d1b463168e588d9f1a5432046cb81da056a353c61b0c32032234ec3151e891a66078866a8d1b11c42bf439781da044a01dc03b072d07b60f682468cfb19bc97b46619baa201232fc27d0239196e11b8ea28cab06dc6c9463f9ca642e420490a08c7303140e846379ca218dc20083ff1c9918de84e84091c9d005e00b8dd107fe102469645098642486c03f41898a1218da032c065031118167e185d3278917fe0549379030d17a630a80c88bcb1b4c49645dd846e1cba002c00524f5175e0d48494866f0af419b41e3816e030c0f145d5834a4aca2e5c597059516ee0ab83df064e3b7202cced700fd0086010831f00b1166e76b80c8860b028c182405980b23b5c010832d0d860cac064400f801e381a23ac00f08e9160e007873c8603003c18043c5801e0f12078c00f01e116060078cdc86b7003c1ad457f801e337a295c00f0a55155e0079356873b003c1ce453f801e46f229dc00f2485145e0078fda8a2b003c3794511801e3f1a283c00f1b5514060078c1289fb003c8f044e7801e413225fc00f268112d60079376895f003c9ac44a7801e1c6a18dc00f063511e60079102856f003c15b4477801e2d2215ac00f05690e16007838488d3003c9454449801e3992210c00f0a750a6e007829a85fb003c88d413d801e447a064c00f019100ce0078032824f003c87e40738f721eba02cc05917da01cc61f8c371402070457b8447052618a43eb80918f36331a039c05917da1e3c0398a01150e30fc26d8315017a1f0c39f82fd15ed01ce24c8059188230fc270890f017a01cc4458681099a1fb461a86af09e61124210407380b20c4c5f6405980b2049c5fc813d17e5016603981270122016462e8a9314160c5408280bd0d9617fa12dc1bb1b25016602c8073024e02441c4845f08d202f43c783150f861f3c23b8a03136a0a4c12d4477817a1e3c18a81b7245111a60eb8df115160df42238fba80b301cc09380910f1e016217ec29304230c540db834080e71e3c093821118aa01cc50542118042049c10893150f1e4c2c1be80bd06264d3c3ad844718850b962a79362842331746278a050382331c3cf874715fa0a4c19f41278932049c26b878f04222fcc2538bfa84231e3c05e82e5152a084450642e58f1e0b9426b84a685cb02f45468a0504230c54108412789ae0084985878f017a049c2538c6b24fe2fea093c0210652317c6228b5b0cea19fc07f82f12701016605e8c5d17e6313c54681bb062a42a2010c12700b20084283846f0a0637bc9e2894d05fa13146fd8fe907ee1e3424a802f05ca035217ec1a502aa11dc6fa412780420bf4281812687e3137c86e439f9fd2131217ec02108de140c9e28fc326b637ec9ae927a8543003c198910283df11bc1cf9210812313642688a8a80e7134405e8dac80cf08dc1f840598042140c0f78c3f012230dc9a1890f262a01cc02c82a10f1e1a6c2f982fd00ce1a1217ec0bd0b02336a0f7c0210a060084039812705fa024498a837d08d2102c5058a93020a3bbc241865d03dd11a65018a8b020a3bbc29a853308d1049e23783250642049c34d446998a24ed462942fd80e60c94190869b01224c5415080210f1e31746278447140a23942378a8d024f3f2426f8d670d2e04942e98fe90929019e03385be8123126402c407380b20a84010878f017a02440938c3f0d962fe426b830d093231543b787a500e6297482f80ff08f20bac0f9897480e7140c2378bf9017a01cc783922883df1ddc3d384d7127a42dc0f7412780b2049c24c931483c7003c062926b19b9049e0108503024d04f62058bf0824f0164150878f017a126418787c30f9e049c5f68c371e5e096a093c78f0542016424c80bd0d3617cc18787c30f9e049c1708bf0824f0084150805901221e3c24c830f017a1f6c3b287e123ae1dbc3ba837d20be120c230866105fa04d426284bf07ca137c91487e302c22a2a048c05905421e3c61c8bf3017a135c1868c5d0f861f3c24c8c4f0122096a02cc05908d230fc620813d186e0c845ab8675024d04f62348c41187e04f448780590542008405e84f306422d5c33a867b0fce1fb43f287a30d5e1c9c187930f03c607ac61d90b72086124a253c37f095d11a609e878f094e11a41ac84d7017a417c3b7865d0f4a387a257c0bd0ede4c3c3d286511c3d129e18782a086ff1a441be837f0605016615080210f1e02f42538c4117da0c3402c931510e5016661f8c41061a01640f184dd09e63104487844916ae43ec3f686af0841129e09e82a1017a129c98a84af061a12d463586cb19f512d6150830d00421e3c05e84b506b2315c433844707ca3f0c7398a94896b1e3c98a8058895f2fec1c08bf0894f04f4150878f061e11a401084f305421e3c05e835917f6135c288876f18ca1e949da892d18d111a626b805888931fd423784651bf64d7209ec78f00420a8461c813d17e6317c62e832116b619d42248c4f024f049c33d44498f1e00841508c39027a2fcc26b8c5d18be008426e84f3123e0c845ad8675054202f433d930f0fda0c443578a8d084307ac060413d98ba135c05e830d0f861e543ed86af027a313c66381c1140904f662e87f50be6) (ReplayFast.packedGroup 6 0x29dc520899b00ea21ac3778a7e90d714e429b895490af180c3c9c8c7055e44fc9c0879323fd210e33c849e903f05b440f88398d0e0c4c9888831898e235240fc49702da16d433c82f10d9a19d4343881f106224f410f48318cf20bc40eb8fb30cea19ec3f381b9126626345ff481f8b6a17bc3438a7b10ae29e443789590c06210c163914d0f2707f41cb46ef8b4e1df46dd46cd82da17bc33c8d7902da17bc907867905e205b42da85ef24aa1a1c33a86cd270607ec82d88bf1a3e40ac377878f01161d143c988308f1f0c4c34388c326211bbe6148209046e2b42366c5ef0cf24954178866d1c864a041b880ff11aa131c33d87e70ee61f0c241893e85f72b9c601890f041240920b6c6750cf20bc40a4867b0fce1fc439887470f1e05b417d897b0d9a1f8c53646cd853206dc36642fb90d62e8440f82ab05f505b643586750cf61fc43a387e70dde1a1c157913f2702453407f813502da4c449b688a882db21ac53e883902d9083e18a820e8f1f19d40a4867b0fce1cc4343878f14421d2434393111102135c43c4a218cf24104157914d02a21334941497d8cea19ec3f887470fce1cc40bc897b0fc62b6c7408bd28f1f19d40a4868712fa30020a4c6750d0e19e41788149253207cc89f8603262207dc3c74a13a1f61fc43a387e50e4e19d48ca8295067208849ea41498292275a506c675060619d494c8687127e4c440fb88c293af19d433d87e70f464b940fb89a786062b9a4c9c67312b126462698c7c931b041426c80251e89134660d817909a21ef4494930e8ee31dc408949878a06138a4c2c055243d243e1f78bfc8c73483444f842f0c72470a409c1790d0e19d44098959121d17263dc86870cea05e42e48985130e256460c83fd173d261e3438959102526166038c0307fa2e6a2e4c81b0e8a17d42e4824d0c4925f676b88f909ae244c90684f9241e0a1431685809227237c98748d3a1f61fbc3cd87e712fa244c66388d2829319d48cc814906f200820a4c14906261a1c24b85050de5087e10f89f492fb47a4988497ba08a27924b9d1d3076236ea25fd34d097d25be54181c1155925464a88f9f1cb6305a1b4cded06d1142618f850892db0c3473a46bb81a61aea4b2c5ab1e9108362d5820c92c3023c70d495d8cda3cb227fc68709fd239602d91b2902b135447244c980b6205214cc30d05310f0626483c081ef136c07b495989a24c3a4a9c2ad27c105161d98144867b0c3419e44af895e214a4a8ca7d134a0704553494b80aa33f24a3c317061e299a4a1c317061e29c249fc313061e2e6a497c92f062a0c344cc493d862e266a49dc31714a524ce18b8a7a925f266c18889da925729ec1888b9e92530c4c1878ba4924f0c4c18b8a80924b2f0c1868c06924719ec3f387a316e5248644580252611247e86690db0762376a486c667121a0ada48ec4651fd222ea48dcbcd263a222a47dc8fb1115246630c807e922b301c4468a8292273094642869d1561243e6038b6d191a1f8c5e1490d87521692485d2d508de15fa484c90909b2132c52b490996c6133c52a48ffa20a23fa369c909220a08dc369490991fe08dc5dd84c91779241674f8c7891ff496c63e48fb8d16193c32c868714e22f0444889e891ef0c3c55f48f1861e0c5c51f40ef8d2a19ac0778f3e8cc7118c33148ed861e0c5c53648cf919e29b418a8ba091d730741868bd891cf05e440d48df82f21d2246bc317061e29ca469caa7062a305a467c30d062229f2466ca2509aa2692465ca1309b22692463c1fb0b95230e26b84d3161122fe10693311e9122ee278885886cf00c41b381269173049401783f69163297c55c8a83208a29ca138c1fd04e122b62ce83a3056d1c6e26d84d70e3522a626d8a4891470e9c8af9232913f23f4906459f8cd2258c2cf4897861a194a3a2c3130e8920c6418930e911339fc7078d251e792216345868715bd133626b84cd18dd220626b8bbe8e930c4c3a44873982e134460045058a0a140c93d46538ca64c3a436c4d710d9194e32986750ce621cc983487996ce320c8228c0090eb0ce48fa4873a1fe2e12437c66705620acc15dc38505751cce269873290db136c54d486b86260c5c53e4867862e0c3c53748619c6206948e282c690bb0c3c5cf485b89a6135c5b248598a0a11bc6b3923a90a70b141668111056d213e01182ca9097008c15b82c6908f0c4c1878b34908b135c801484194a613645a3483f858a0b1c19392e28b970ac42e5483d89ae136c52a478f89ae1e3a41cc4db14f9196e155865a906b06ec8f848318d161a1c5f0482d899a134c64a482589b613345514823861e4c4240fcc23046e2e8240dc313061e2e9a40cc30f1685205e23982fc902705e465c8c1d17021f8c5ec48078d161a1c5f347f98fe633ea3fbc4cd16c51fce32c847a8cbb0c3c11b905f0cba13fa3f1c2371c2107be98581ee8f9b0754913818a847b38a411e861507e91f2e07781128f8f013c029818a83e30b740f847bd8d161a1c5d247a98f4237ec9e247a18a0633ca3cfc68924fd1e4e26984d718f51e3e26d8a428f1b03b48a64787964213445874273848609cc72a4785934e06dc0dd8a268f0306ec948477d810a012c2bc477985fa15142534771a2ae03ba3adc0a313491d261878ba08e8b0c3c5d14743a2ae41a239ec3ef0276216a301c3170c05)))) (q (q (ReplayFast.packedGroup 6 0x19d433d87e70fe21d1c038812f11324db4593412fa6da2c32038c675006a19e41788af1025e301403882a7185e0a3c68081e680e301c426881498bde483a097c929055e44fc9c0914d01fe0544602867f182101c633d87e71846226460240358cda00d403889c90d021f9c189816d0982265a038c03502da06cc18986810fe21d1c0978149051a0844038412f83661a043f887470fce1ee438e803502da0c4c343867905e207a4097828d11160844428879314a208dc288825f14b614e420285d083d31a043f88747025e0a34989821114b104be189812e836700d40b6893b0d0e2104445416d806a05b434087f10e8e4db434383131116052426388d50d021f9c5638899158505b601a867905e22b040b68b53054e1a04989828f0fda2d3483d87510d5e2d3c0d9862482db2b043439313169a17bc92a88471062222a0a4c6810fe21d1c08f8acc825f1a043f3866d098228f2038c6810fe21d1c52f8293067100d6343816d025e00d4038901f0cea19ec3f8874726da2652038c6750cf61fb435787e90d0e19b44cd89b313fa24f41478811043e189426785f30fea27ca01ac12f006a05b433a867b0fda1abc33c82f103d207ac1538071055219d41138857098e4f1a038c2a70cea19ec3f887470fda1abc3d9867903f20a4c50e87250c4a05242fc80710b56127a113c687203e0a64148913f1a0a41ea0fcc6750cf61fc43a393d51b2507ae09780350cea19e4178885703f107a6097803502da19d433d87f10e8e1f9c398867905e207a43c988b1036e47c40f541e9825e05b43ea86750d0e24520decebd0929054e0db896e825f054c09786750cf61fc43a38313023d04be0a9812f006a05b433a867b0fda1abc3d9867905e226cc50e89f9054e0a3c312907b036717cc2d5920d093d054e097803502da19d433d87e70e621a1c33c82f113fa270c153828d208a4a0c83d89eb098e341482040718b860bfc1d683e107920f546d2907320e201c4705414983660cfa097c153025e052433a867b0fda1abc2be412f82a605b433a867b0fe21d1c3f3873126da1a1c33c8b0f208a4a0c57084cb20820abc0978b1882a7052401a816d0cea19ec3f686af02a606f41478226837b00d40a486750cf605b40a987ed0d5e1ecc33c82f110fe2b9c257802f003e125c89481bd0d1a0ea415788bb15a22ba418784cb278d06f657285c315de36ec29c85f50b0a03ca0a9c67905e22bcc48184af005e007c09e849717f244a403a8dbb0b861a3415781ed174e08dc6cf4149806a05b433a867b0fe21d1c3f686af0f6619e41788149054e07a417d8293143a1c9431285f30bf2127c1e48965075a0f540a9907305fe41c40de879706810bee3c7814883d305b44738812829300d40b686750cf61fb435787e70cf205242e4415382f21d140a4c49f0b56083445f81e903f6130a059c30f12b100d60b686750cf61fa4343867905e219b401a80b30292054c4d289f71196200a0a9c6750cf61fb435787e70d0e054c17d82a916161a7452441538cea19ec3f387730d0e29f460088f9020a37a426c847d181a4c3c2308e6f08ca233c157913f2702054c4ad858285f719d433d87e70cda1c4c55842998fc628fa0fcc845278d07ae526829915c104be0a8914c816707ac0a480b3006a19d433d87e70e6207e409793c71102133427481351cdd04be0a480b3006a0c3456d8c75088a04ba0fcc67905e24e0407f80b303d6052401a86750cf61fb435787e70ee607e4154c293044f14dc31241f9961633440f78b1483d70524059803502da19d433d87e70ee619e41788c850d0e135c987830d17ba4e0407f8cd11b8a327a0dfc303136d04be24b8020816700d40b686750cf61fb43d980b3184a2bb450e812f184104c627981ea825f19d433d87ed0d5e23e425140b382da19d433d87e70f464b940f9867905e20b1415489a70fda1ecc17d8a1d0562199c33492810cea19ec3f387e50e4e1e8c49683710f72248c010830311de300c01183a306de0f9446e85f322f6169201ac6750cf61f9c3d187e90d0e19e4178866d096200d4059812f25ca26944668802825f07cc89f892f2622284c4cc84d513c502ce343899b13ee087c972917d125d00d60b684b10d0e02cc01a895111a500d633c82f1006a19d433d87f10e8e1fbc37187ed0d5e1f9c3dc87a30d0e4b944968f6903ea07cc0fc913f02620a4c63a82110c4a17e42fb812f10ea4c42097c30d0c764a046a08a6b06ea03fc2269013025d04c687b8dfd262102ce0b684b10cea19ec3f7879b0166309460b8951198d02ce33c82f102da12c401a86750cf61a1c3f387a325ca07cc89f80b303f207d43dc8f69125a14d409886870cda47d43e1413183e644fc33a867b0fde1e6c37187ed0d5e1f9c34386790cda24ac94082c501fe0aa43ee835305c2111c66385f90bee18a40df9013044e04c2059cc1d21ee22f4541403583ae4f547d985c50b7a0f841ed83d5079215ec6ba8faf1f523eac01a921d016512c62588179141a25f226ec447177912c633a868713ae21cc48942fb8606301a0b6c2fb107205b217dc81f0cf20bc40b686cd0cea19ec3f687b30d0e210c377885705f622344f842fb82da1b3433c82f1103e19d433d87ed0f66210c37787e70ee6103c90682831dae17bc25888d509ba0fe417d81051bd24c7c24146ef8bde) (q (ReplayFast.packedGroup 6 0x16921a6c5370c010c76377805885d3499c7ee41cf821e044415f85150cd5027e2708feb063a34ea01dc03b05d20ecc04f87e3039e138490788d503c615bc2b285ed069a10840c2434d857e4d8c5c6409f876600ec174809f0fc6073c270920f030a17542f6834d08433b74165891d2491027e01d83b308ca027c177810f02220b0c18085150aee1a5424f803b039e0afc087811105de170c485831f08411196177870111a90ece01d82ef093e0ecc0e78916876700ec177849f1cb20ecc18f85f124d613840e7834d0c0a10849c281848843043c08885fe8767027c02c434d858643cc9cc43459ee200bc1fd427584ea258a18ec4fb09ee0a6a01dc34300750c6e2688b3085a7163470041639f9e0ecc7e241159dfe37e2073c563018319ac9b1881680770d1401d82c30fc60af404f82ef05d2460c06081fd03f6029c16980e7022a0c6c18e871923be39bc8ff914f179a470c24784c70a9a0d347588d3116ee1e3c3158162869b2c1457f88f11b690c7607380c106360e4c01d82bd0fc607f404f81fb05a6045427c91c3113e1a546f6897f09290c6e3f1803b01820af40fe809f03f60b4c073811500b24834217889e822b150c2f68ef681cf027c01d82bd018207f40fd82d305de01642e140c181821c5401d82c30fc60e241749183057a07cc04f83270e6e02948a591df022a17c407341159c3a1a5408a8645084214ba08ace1d1ff218b418d846526f20e2408a85d1069a124c7588d311e9a1d6c4cf8a0f134104561c487bf09263ac418e845281cf008472c87dc81831c5401d82c30fc60e241749183057a07cc17783270e6e02948ef85a1004203042a6848b21a60eac23280c50826055c4b0880d022a039c33f88891c961e7440440e78fee1efc45a83b51a95030601d8737057a0ba43f191830e2a0bbc0f982c3064e02948ef85a119e214842938e590712247c18f920d01824de42e980010cfe1efc2498eb116ee0c74073478f92023ac20dfc9bd037e27122d0c5491c02168238ac7e305de207c2e2468d83f60b4e2a0868c82c737642048dc68003348c40483b11c2e000416981631d091afe2f586468d1b3b5434680328c5704b44ce451d876a0ecc83e44f19da23b14761431d863a04a40968edf044a3b8218ec31d1d1e0894745431d9a7a04ac1128e6a85a73a4c1d88e948497117c2c240e79ada374c38a8d5e807700ec0738d1504963b7413c85cb1cc6091c005424b8076039c3f18b930af24cbc2ba86950cca15141a292010496122c678852e849713e424a40fb8b224832073c03b05de1f8c07385c3013e03ea073c5ef04960b2c33486670566039c46a85770c8614740098273a3be1252125c5ef172615dc332854501ce2354321851d0692480424a403b85de092c2e287e30a1a0ba42e5827305960acc1a2838924ba477c7188f4f0926371c7ff8f271f7e3b2401d42738b960bbc12585c505d20d141c4925d24023d3c2498dc721063c9c81a8fbf02561afc4de89c505a606fa125c5cb0fc6092c1658edd0cd2199c1598273063a091c055800a84e70d1407382ef0b820ba492e91df04e61a54315848b0a5d09ce07386970c8614742c884948497172c3f182e9102609cc18e8247071249747a7824a863b17ac70e4273857e027c70e85eb06360c748ff82730f1e03b41a284f11b05207e20785c08497124c7ff908304964182409c2ef0b82103c3f1481189162532401c443088a2c823fbcdd91cee3f3a3f8c48b0a991f8e177849e8fbb15343eac3691c011efe7df8dc702563c9a0f1c1ad03c51ef62ba82790a8e15140114797885611723c9cc6b088e315a229c8b51abd0c6e229831a8f1f0abc8ff831d07bd1d46505844714051c96221844514551c4e13d86a51c5118ae31593dc8d9b1b346c746ef8d860052371c4a300411b760cf81d28d9b408c1d990268d3b117c2a6467f934a26b44cb899f0cea397a31dc0550f9518a602991390cd6160c2a281fe8bf341cc83883b11b49174650a8a31141e287a1c7cc97071d172602a83968b3303fc15f8a368b0b153401045518aa214b41a544378176246434d8437218915f66d383af1b5114de02a80570599027e17486c3013d128e6b184a3209636da282d1d3010a0b3211ac0c7228e08d2268c3ef163513061bd87bf128112c626c84cb1549128e7f883af1b61113691f8628880b19bc69c43e1858a0b1c029912e87b3166417343758936125c55d8ccd06ea0c7c5f44375947232ec0dc8c8f0ce21a2c18892ca8683252c166433f8dba0b8217dc105055314cc77742a189f20a8214cca450996290a113d30b0a09087e26b87f6841f134c5b841f996722cf41c08b3e83d706ec73e41e989ae26420f3ccd91b1d06ce6688d1d01fe0dc41ec416d8b5622fa0a8c31310b9052609d84e8825f241474f84cb1925047e1818bbc80e31a1c9794035806a01c45658b5113aa1a043f8874723e207040868b7e80e300d433a867b0fe21d1c03889fb26da2702038c6750cf61fc43a3803500e2249c08f820f06720a34525411f80e200d449386750cf61f9c3b987311502047c3de8ba5180a37a4608812f1cde04d46a8412f950219b49798c1a823f01c433c82f1055e44fc9c08053072e4532038c6750cf61fc43a3803500e204bc9b683130cea19ec3f88747023e05244718b1e823f047c597412f806a) (ReplayFast.packedGroup 6 0x32443c18caa8ddf32845ef8c8708c61bba1efc59707bd198e19b938d184e2d546168c09175230541be85330cee0aac33147258a3248a22c7c95d0b1d0e7e281846f24f612540d2839e8e37123493d47159a2a05e22adc55b251e14cc664447788ee360a380c5231c5d1bbe186889489f71f7c27d46158c2a1b8e345868717d1185628c938d12ba1f6c30a87a7038232cc65d858b19011b7e6598cbb19024bc43a9433d846e0cf236ec9ed147627644ff905114711ab644f84f9018a49ea33fc315061a29d232ac4470dbd163e613858f181118566df8692803b007c00e86170c2a09041fa85e68ca306940ac464f9cce1a6a31bcd3d1d1e35cc0948ee08c571c943a84475979a4c7423a888a8c033b2c90745ffa1321a6a2efc7ad0fc11766115803312b617842f386170481174e340866d034113362e885d320fe13322e8c5d10e920c7444545d18ba2194432786730e8a0d322e8c67b258e1f9c3d185d08ba7135c63845d18e9247cc3a241ef83de1a022c3c5330b0d13ce327868b0ba22f7223ec6810cda07be301871b03431fa43b786890d160bb40d08b9c826304c40f7434788c60df41a344558b2a4ed2229c68b0d120bb45ce8a6904b62f1a203c6890d16193c18e8bbb1a6a2f1a17ac4471ce5099e028852e819f18246f780ce843f1a2432c847d1775082e345889683df17640f78ba117ba2204148826683df1a2c445886d03de1332098c5d902621154345864f0cb225ac33d87470fce1dcc10f85d30c9e1a2c10583031735082e327867b0fda1abc34586890416193c181421f85ea087c2ef42f59786114c23e421f860617fa098c1310c55082e8788d93177613cc17a4131826207bc9ce4131826207bc6c641318d021f9c3f686af11321804457821f026243c45b48407041518ae4228eeb107a180633a86ac8bff277c32a8a668bbf298c4ed8891173517663a4837f127d175e0a88749070224fa2eac4d71779174e5e1837d0ff117465ec8d3517851686336846323cd120e1be848287bf47fc2d083de836f27fc0db8a848b43030c1218e3889030df42408e1e8b1f06c461644f186264d4a00bc4f1002e04a42ef458da1a64a142f04569998a49fc613456585221cba2abca33190e32845ef8ab31182309a229ca73178604144f54115822a114c6a543eba4520fac60f455194020df4502454f846e2f7a297c0a900c90aa64fb89f1055227e21c7cd75071e3ea21f3c52d07cd146618783131751142664884cb195513ee7208cc889ef323c11b8bc4896b30cc1868bea896325c44af447591be24fc28c892888cb32042238c90886f0de41bb8c86884312c463b84cf153d0e7e245839e87e711143c943b3815a17b425a827e862f0c5c1898a84836f06e40db8c1e871f0ec47d5428b851627ba1a6c66f1f6d095630a825486972e0c5578e1319350d0628193c508ea48cc1f985d90aad0cde344868b17a10c76344868b17910bb6344868b179d0ba66668c0f19890ade6488cab1156331213ac669035a175a0eecab7146a322c652831703b909866628ccb0552324211ac37d192105f66dd8fb302563c6a08dc447216503b655e8c9119562fac51d8edb1979035618b830f133100ee044803a813f474c165403b86420354076803b109a473c04f811a81f7026c04a863681db1bbc02c80ed0dde035401d84af0a8a04f424f86850cd605f4166856d01f505f637780d5007603b4257849f046a0d2c342813d0a8a19ac0be86970ad203ea11ad1490dde01fa0f2c2c1018103b63778059007608d406a803b03ca0b1c088810f058a03b437785c5220205f434b82610b0616fc8c1848712320eca130c4710cd6153c2f841e58076079411ac685093d079633386690b7e10dc28440fb8cce19a403f909b1bda0dba076c31d01da035401d80fb058e04440ff838f05da079470086e281f703b417682c1066e460433380fb0e6e00ec24f8685091608d20e6c37718f103ee2c283410b7d03b63778059007603541628669059a0444377849f0d0a09d42df84651219035606a803b01da423413080fb06960ab44a983e108e64f9c15b875e81f703b401d82ad04c2423481787cb07c20b9c95e8541084103b618e80fb01aa00ec377811b0696073417480ed27020b1c43086691cde4f9c1a68ded224a029422c863681db00ec06a86ef01f612641608053014a20fc34685c302262e4c01780ed1bba39bc1fd85510c6d03ee01d82c50562199c33482cd227e035424c86ef02360d2c8879267230a4f9c1a684f70aea03ec2e144f78b8a002a1e0c463078113164ef81b914cd12ce24584b288430ab441f43d9861e0c5c53a42eda292117206ac03b01aa40bc8468261055a127c17687cb07c20b9c2c7917e856f0ab43e583e107b10356210803b093e1a1406a848709160adc27b85bf21a6158c2b5866b0d2e138c71884c489ef122c34284b38b221a6a15bc03b09161a141668cfd003e08d61a4869a81ab127c01d8421046a035436e910081ab1a1496784f70b7e07f409e85630ad615b4335869705660adc27193930966035424a44f7a3061a142d4883f0cce0d0681b85a4846b00ec24f86850842117c1668cfd0682007c02684f70b7e02b411a83f70c6d13de16286670cd243141668cfd00322462232d0370d09108601d849f0dca0c74156895307c211cc3af43b386b6))) (q (ReplayFast.packedGroup 6 0x331433785351c0632f490682670be6324439e8caa834f042c87b801d04b600d43718abd034e32f470186711921069e085801d04b600d4599920d04ce19441539111117d042e00e8271021a1774284810b150a30c461384db1c820df4604410b84e2177400e810d0dc6042c8fd895d034e0a4c4058840834f293c17a8b22821b152430984551ac9042e284920d04ce17cc309810b12ba2f340d387c30d261f843e787390f6e043446e8e6109a109c62ee87130cb22a1448386e30a12007439a8c1f088e1f7c604816d0b5609c4338802d03f62dd418047358bba196457a871304ce19448c582a7051e22aa32cc65905261774389850902161b8c88e86710ac9196632c8713803a096e2a0861308aa259c12d85a48bbb007419ec0350a92184c22a85a51aca259c12dc3a90c26442a08dc671023507ae1889310822f0c440d8401d803a1ab401a8117172e2fac5998c331bae3334146833c822f00743568035107e045c3898c2c822f007435680350bba20fa00ec603003a07ac08b8ccb172e2fac5998c331bae382208bc1eb003a20fc153860323f6045c5d48c2d183e2d543458209051e111c859866f19da077c6134117803a07ac41f829323f62104153825b08de3d4c41c80a5244e045c3bd425b870e20c419b81bb0ce21c920f5c01d04b607ac33686031bfa1cd43a0876f0d162f645d3883514e51cd633687e922ee32d45f18ab510c230aa0f5c60315e62c8456681eb1499096e00e860304b6401c445868b0e6a4d7c5cf4735854e0bc442e425b803a3c3412d41318ede1fa4988917715910076133801d107a099c4188671066e1084328920d050617cc1538131051e1efc2788ba916aa2a1460a820902763d62098c33724fe2bd200ec1310f3a1a2c1338603003a209439a401d8f3a1a2c90685f304ce180c00e88c9051e4f0a00ec6030cda1e74345826705321dbc3f485ed0a8613e493d81a91c5e483400e82f122661f2c69f9177137d1e763ce8be315c22e9c71591768f3b099c9e5920d0be6180c46686890f3a2f2c56b820316752336336876f0fd2233487d8b35051a4f0a466c66d09e22b42048cbd3167e29b44f290fb037202443f748cb97b20c4455648ad84e216ac45648c98532242441284e78cea139a12dc603111625ac345874715a22b6412d8a3e88a7180c445896b0e8e114a32cc0350dc62c445278af509b21962460c6e3051e49fc45548bf97d62af46668c33195608dc09d828d1ec122ae5428ba9186222ac60a48bd8a6a22ee0fb834c916b30c4147904891630a3c3128cff259922be1538b3115c6293c7928b1b115708dc09d8f6091532b6451f8d1b1361225e5c38b6b07022dfa431c5350a722c92039c86300e62872448c38117a9223687d90811439177e5e286710bbd1efe28487be867f2f945f48bdb17d614cc19f45df8dc62f945f48dff17d6177c50e48898436347c9de4881837202fa43ccb6f03622e4243bcac307022b1243acb671d1a2952439c0ad1a2a0f542e144c597862ef42628cc690a3232465242fb85f627623dfcf550f7d20c64188c0887670c0c34593b914a90e1e1c38bda836f06ec0db4387983e326c5918aaf0276214214bc2b30562199c33482971a2a02b41d983870b8521b6147811a804b1a2c3438025178121861468d84908707ec15d47138e3e30c22eed1fb0aca1774338884283bf17b410d871303bd1b3e01a8b9518621b3c55d483190622a7a2adc1f710c2156a435c0a31549133e8688f5085330a6426784d9160d218669593da867f17d419f471f851e17d431287cf0fa21ee43d883fd143a2d1212fc71f0146097a42ec2931a01216658e830316110aee28a82ba90af2a142eec28d0bb921465c18cb712da2f6a426c035110a2bd48fd8658908b00d45aa8c2d186628746184843806a1b8c392880b1bad20e61498655170620e465b483f907e2bd22eeca7514c2177455d46cf97d232a43678cc88cb32cc45888acf15c608dc338865890832a7c53a855d8ce2157241fcb231622293c5718f250ce23612086c10d17d120f66558c331666332c5f58b970d9e2af241cc209014638ca418cc7716de322c5888bc50d9f04ec4b644e7851e236a14dc4e705361b3a40fc5f50a720cfa130c10504c102fe05f8cc690270c8c94f46ef86fa32020ded20d09f206f233fc3ef1f5915f690283370dde309a133ce6f034a48420f1c26700c9052624b81e2821b043455d81491951142633f8a8506222ea20d3c8cf034d132e2b2850909962de45e888131829147628e857c902f1a2434589e0902741446544565978a2dbc6048c9109ee1592406c95d0dc647ec5e28b6f181213dc32c4809866203223fcc95d0c060cdc210855703ba480c3b747f7a15625cc85047e398622aec5f48ca9191e230451c462da31609f43ee4437a41a13e476b86110c5a486c2c04359886e0d623efd1fb150a307c604887117f5120632b84808fbb182432747bf97ca2adc6528ed31721069e19b8bdf15662e2c65081a70fc1153e4ae86e30fc21f6c3db87a70a9e156c8f993da8a9f330c6628cc125c2153c661479d8d121a2c5ce47938bce178430b929e8f1f263c43b88e911c2257a32cc67f1d0e1f82240c6890d16196418e848117751e0e7f488588eb72fa45e884ab17891d465198cb317be3314223806983820c3403444b5896a) (q (ReplayFast.packedGroup 6 0xd42f7920f096212bc018802f003e0aec24f410d997622f4591408b803a022c0168035179a0bc48fe812512ba0434258849f0262214c9c182a70ad212d409b8ba9116a2bd2098c3a70a9604c4238834507aa0dba09bc6150db904c62a583670cd616741d1835d06b24282092c01d011600b401a82f1021a12c4257803102da127a086c1250039022e178808b005a00d42de8d13179a043490286630ea204dc25a82930eb60c3427d90b3088206c4232410d805a1ab2045c02d003a0bc401a85650ce2146436e84cb11122f34138812509621f0c09e87af03da0d1442281b70e4a0704098402d805a18243ee865f0d3500b6178801d005a15243098455021a169465183a9095d00b600e8125005a022c4ae85bd240a0cdc17886630ea212d409b8293054e41ea09bcb2d15c62c4418681b081170074092802d240a12c419b82f10a8604f42f684af0cd609fc1538519006200bc14b82c106ca145c6ee83db2752000c2f184650be619c404588b123ba30ca045cb3309e22bd2016c2f1003a222409d85bd024a101c98e86530116249401688eb04160e04612408b803a049409d8137080e0bc444485bd263a194c0a4808b169a0dfc5a3408b8cea022c6018303184105261058c7503f2111c7dc413b826e0bc400e8889024a150c9e4813d0bda12bc335827f006200bc98e829706ca145c6ee83db0ba6054440d88471a9a1d1209bc66d003a049498e81370d1e06843404137826e2bbc16a8ad0826f0c4c44541258292484208bc76126f9024686a8ca4803b007404892e900b2007404893c50c2237bc19981a9073d024600e921b00b20074048840f243614444a6850b066609f48d280350a122f344ae84e5026e203408b834a8123024400a801d00b2024208bc03508420bc4328862d109a049442b4091827600d42848bcd05e200743288ed707f209840eb8387022e2134048885684c304ec00e8ed707f200d4178920d09f20a0c0db80350ca218b405582710d9e08dc82a8f631c764164252886a836f2f945718b4517a22fa410483ef204904ee09f801c826f14245d48a751c062f6a098cb83196e326c65d820907de08dc808412583ae06dc7a18f9719c604ec17c92b91951045e5d48a7517a22fa40dd867e8123075c0db8f4319c604ec7018c14805b2f8c570808b1685007600e803b005a042c0488125022e03b2092c189074e11bc28193b51146125419288b8822f00743288091066e04c401d802d074e042c08b813722aa16741ba8251024904de00e865101220cdc098802d021604dc08b4125824a097e4ab93d9059507ae2a486130f22359209bc03b074e0f5409c8375024b04945528a9f09562aca092d00712ba0c4409281370ede1e94496837d088e205450c413980760e9c2a4861305c64ed209bc1251902326c51686ef0dbe04ec08285490c2609b43e58e84824b32cc6508c871db628ca08bca7517b62f145ef89ed037222643ca8cc681230074098810b01221a043f381a7200e257408b867504bd045e0d3868b200e4c3c9df88cb153a0e045584091803a042c0988091200e045c345868111161f9c18888751132296208bc68b200e208a048c10b03f2024487d87ef0f3619d418184c4805b04c4092802d19222af41308a3a805b007400a810b026216f41408125022e07ac09b8503278a096c2f98325005a0cf409c8a6117160bec5b7433d946a2adc4408cb68273082433b846f092a0e542c487b50d66435209bc651027204dc5308b8316de2de476d89d88273329451a8c8b156e3b6c65b413785561a2c4ae91fb0cee08247af8137154a2a7c1a38ab2826f1a2c1888137027606c4650411792ba47ec5968ae3149e2cac588868b022d04de1888139026e04ec64d8ca11446111c4288f1f0372336c8b3835308da17ec3c584ee83d72f945a28bdb17be0824223833f208e095422d4125803a042c098866d200e049427981eb0d021f9c3f28727034e097c803866d21aa10ec55a425f8876297a0d3cbd917ba0e045e14125803a04c4085825f278a17cc0d3402d99ae0494016801b0681069e80381a7067a1a2c3298311070a296c52c867307650e1687d87ed0fca1abc393862321aa111c554433d83f2024487d87ed0fde1ecc3cd8883112213120d3d007034e1a2c32983111492291c1c08a42834f069c56c425f803a04c40858407200e194c476837f128d07ae6fe8ae1159a07ac526421b8bea0fbc2238ef4834f28fc45489b109ca06e434d85f3017d04c600e803b0216231c0b6821b002a069c12d82470ca204c4138825f199633346558b9717d62af4104813b25f9097e138825f06032e4438f8b9484bf09c41ec85df00e60f6437191fb05ea1c7c147823719162adc12f86710fb50bd664782b18ce221b2039ccbb196e326c1f7807284e31b8c5968acf15c62cc45888b1b063619dc29c867108c6196a098c01d0076231c0b680150216069c0988dfd100e235c1338b8f1702264c5b64267900e4c42098c01d021600540d3825b0262099c4338943111a0c3c7b34267979a401c445425b88de140c9e282850c3a37b421a901a826300740858015034e2214803866d11e204c20d3c03b0bda150c34b84e308de19ac15882b31c620d041c281fd0159042e24b803a803b042c00e81a7067a30ca0d3c10b21ee00740d3810d006a1b8c6668beb157a) (ReplayFast.packedGroup 6 0x37a03fc015055e052418f807f0615052600a8149029f0c7c1784149855e1b0c89f938100a6078407883990cd618a42a1878c8277111c4e14139854e1dea09bc317181e14a4618873f26d904c630481090c8611442e041259666293c57a8b231e4a195208fc28d051e30ca08dc31304ba157c9b641179662218c5278af516560c541a6410b9a0e4472083c2af061638e42dd40dd99ee34241128cd2816715341f1802080ff0bc49c0913f00a60e5a039d1391d55010e20d9324803b137c0a780dc802b007400a8043003a005426f86050d2d010e7e185030f0500c62f68ed8805b2ccc12b8b2c802b01cc03f801d005a04dc00a8031007602cc08383230085041e19b8271022e041c11b895d02160fbc0868b8b1982321c15585390cee118c751410d899e156a085cca116f2329463b88990249041e6478cc31ad232a2059c063022e02cc6668cc5046a07dc15b40b3a40a0cdc187895d0202043445e82f480e700740168015007600c409b807f026201cc2d58541115a19ac1b384af265a17cc90280b3199a32445f58cab046e0fbc2e787bb0eea04ea059c02d007600c409b801d002a01fc09880730a8216ac99688ad0cd60d9c25785f3240a0cdc083828f02160c3c05981190f9e111c31341198f721f0c338864b191e13dc2e640b3861e481464d8c8119760fbc059410ba40a2f6c5e284470c4e1f3c06f87730b31041e9028ae316220c6c598830f016719c474b407384e201cc1808b9680e709c419b810b061e041c0398ccd192202cc6654073a40a0cdc03982f5051e1c7c08d8c8a82172fac5f2871f17d101fe016801504aa01fa083d205195631dc1588c9a820332cc6628447061e4c0a045cbc517a235a45ef4063a40a0cdc5718b1116362cac231830f21fd00c6016803b003a018c1918031002a010e30685af064a4cb42cf84510a5619141a182c6806304dc016803100c6042c04580430202225c34087e70fda1fbc3d186af0f3624b41be811e8203010c0188063005a04dc0458189070219d433d87ef0f361fb43578169128a01fa021c03100c6042c5e6802d026e022c98e804316ca0dfc4454043826e018c074802d0062042c0458bcd0d0204043f388990cea1a043f2872705560b643f387b90efe1e8c98e866d161231fc636893518fa4c3c29a9109125a0fbc381804303ea0dcc75988dd08d61a8417b85f70f164b64256811909d9022e0c486810fda1fbc357879b020e19d404586810fda1abc3f7879b02d225e403f410b827200b2045c31d263a31e45e98c930cf64c3c23187e70efe1ee409c8caf26460fbc17b84a91932173a031c02d002a016409b803100c6022c34087ed0fde1abc3cd810702160e0408fc16916d9042e5be86730215041e5c4816916f5022e33a867b0fda1f943f786af0e4e1e6c045810721aa047c18181691911047e1818c7a820f069c0b481018cea047a045c7ef0f361f9439387ed0d5e022c080816921aa32fa080c7e50e4e4354656408b834e4d7c5e94063880e022c03182ab0cea19ec3f2872705b219ec98e8859037e040418187ef0f361fb43578169161d040633d87ef0f361fb435787e70ee6224c5858b29164a2c542d082e1088e331c6688d1d06aa14f48c39277036a00f408381010d45042e1818b6480c721dc5634031805a00ec00e80310a8216ac00a8131040e22b45e6866b06ce12bc085931d00c61a043f38773029205b433a8819123505b698e937e82932f0c09dc59901bf03041654063805a00ec01885410b560054456866b06ce042c99685f3040e0fec8c5806301be0c3c48d40df89ce4d7c59e4063a63a2f34031937f0cea23dc48d406395b22b7c55f8ad70cea111c1f7891b24ee09348354031806204dc00e802d002a4c74031813101be04ec5c7830f04cd04ee339830f179a1bca06fc0150262018c06f8be2826300ec46a85ef0b6a21bc30784bf269a0a6c42180a90392043c85e40df8ce64c745f38bcf178614e41f784630cf61f9c3bf87b9267a12a2031cbcd263a04c406f814900c60a3c09d40639676018c5a0413b8ce6223493b844717ad037e56f8add15b22b5c29c821a806300b409b80310d164c74098403181be00ec09d81df002a00c45f18149a6be2f52018c03b027617b42a1931d0ce605b401882ed179e2d0c5ec820912b245dc3f387ed0ee61c3c0d981f31026030411482bd049a403a018c14908c600c20b6c673178613744344149a2ee1f9c3f687730d5e11ec1b880ad102638a42f9936681bf4c7406f868b0292208c564414981be4c7433992ec81bf00ec09d85ed15ba2b6456a8ad715c2111c8bb87e70fda1dcc35781b30c46204c06f413b8b6a09a209bc10b005904c6187888a824b1ca486a4117978a2f445ef84ab17d102460488aec81172afc56d8675011502ce29c846307de19dc338865a81232bac1c08ae681172b5469a8ad8806b2bbc5758ae715a219cc0594031a6be2f1a016c01d05e200b401a808b024a12c4018894d0312142c199827703aa024445b872d24924d52048c60d022d00c60168035011600c409282f1179a22243318ed707f206dc098830d12ba47f43e1876f0e521dd409b887921aa024464593db1a3904de5c590d5198104c6186895d23fa2cb45678b1116362cc443186770556118c88a4125803a022c21b920e80630074178808b005a))))) (q (q (q (ReplayFast.packedGroup 6 0x120c0aa8b10821b00541569389002a0ab4335846102b6002c012802d027e0b2c07f902f017f4e34371851902d22254086402d808e005415682cb0222043c81785ef005a3b642588514804b04fc00a804702b60ab416580ff205e02fc0128531023e04be26f87a8823f2f3498e888b127e3bbc3a44025802a0ab49c48015055a04fc0ad82cb058a40bc98e900d004902fe00a800b008e056c15682cb0222043c817802d0a2a4e2c06f85b5093d00b62f78439207615da005c13f008e005415682cb205e0a9c0ac85bd005a137c05f866503da002c0ba8854817f00b400a82ad271100d608f8f24805b04fc0ac85bd008e0054156902f02b60b2c07f8bcd017e199429881ed006a1464902857d069a07dc0168b30806b2f3415386810fce1fb435781b3025e1b4c47f9313209e1e1c148803483671ee43d18bcd1116239c49487450bca1d220acc015205e056c02382ad05960b140d984df254611bc0e7402581fe00940ac41b3802a40bc0ad813f008e0ab41658111021e2f3405f851509624a8c263888b11ce0c3c0a8935f10f502fe00a82ad02b64c7409f866b08c22f3481782cb01fe0b140a78519112a28646408c911916323c60481c10bea02fa0a7c6810d6206ca09fc047029e437426f813e82b30564445414f808e0054156815b029e0b2c0878111205e137c95181b584564e220a7c015205e0a9c43985bd01be21cc00a82ad008e0b2c0878111045619ac230814e836703fc2cc893f11161a2c10f414f802a0ab44ae902f02b60b2c07f931d090205b428c8063029e15f20b6c5d71115056e0238015205e056c0b6938b0c02037a0b6c0150542056a086cc77190e2f140868c8e82d32cac59887531621056e0ad8015008e483c81782a70b7a037c2f88331241e0ab41658111021e0b14115816d0e5a483427c82550c2e05a20b6c7f5001e43b40f8416987ce16020adc047241e005415682cb0bde17b424b889f0b8640ec05d87bc82b3166449f415592ba1f6c3d3855a829f22543ed89811915052617487cf0c4a0a3c7924139a62e3a8206fc09901bd033e2f680ce8233145400740cfa7921762023c0150652005402380cf0232052486080150272033a0a4c5410f9607f409cc2dd23590466067801505ba45d2067c0470232033a09bca17093d033e0678047026e03b49c18327002a0c840a48953027211bc28182df216104e6076815b0271052609b804701da033c9c18327002a0c8419881551cde06ca09bc015055a033c02381fd0d1a4f242a087cb06424c5c237847d037d033e02380cf0233183450b840f093d033e0a48597019e011c00a80ed048e04642378503235a04dc90090b0823304643328047019e03b40a486cb0b2e091c00a902f026e04e65e6895d0c062a843ed87a708a6155c457923d0fc504de00a902f008e0ab40de82a3235904660a480150f96006402380cf1aca186430d8808822f05a49ae40ed8a92184c6b240df812a002a067c015055a011c98b84730292044c00c818906620cbc0644047808e45fc02381490b2e4d92023c015055a033c06f8015008e0cc41978ed7019e03b408b87710032032208bc0cf0de203b400a80470662471476b83f7022e235496184e2822f0054197859704921bc4817920d09f246b41518117130a4caa08bc5ef0de216d41a48b9326de1252084cfa71f2608847c140ed802a011c76b832f06620fb40644047819e0054156804701bf0b0c1f082e6808f00541908603019e0ab406f80ed0de2165c3b882470aa6011c9c481390d962f340b640ed81be096c06780df002a0c840848597048e180c3658aa1179a045c45780ed0fc6077414785f50c4a04643e741179542114a084c4970c722e4c2e186950af1037e00a8321054e180c06782ad05ca06d42de80df093e045c9c4850303de04241e58ec0822f00541908aa10392114c2ab81f7107d037e2cb85bd054e13e424b8255221e0eac7608113009a002a067c01501be05240f9908d055a053c39b8159019e01cc2378bcd154207d42ab8137022d07d65e68aa10c06222a0acced7241a125c04285c1004243241d586d10a99053e0a480df1dae0054197833103ea053c97480c8829f0054846860302b22a843fd93c9029d07d606f85ef0a3e052406f920d0c120054846860302b22f3442f814e83931fe455085d081bf052406f832703e6005484682ad03924e240f7c503278a0cc46fd81552465072626687f881bf00540a482ad01be423430181b7200e23ec12d81bf802a1e3c0acc77902b2129a06fd3c901bd06de0fe8015055a13e424b85c31a8a377444f80bb1bda3b043bc41599c320cc40ac41b392ba0a9c0f78421036622ba0bbc54902ee19aa0dac5430c7602b20d9c8c1117d069e9e482fd015905de9da84b7109105b614c888b115d0496917825e8213075c0848f4f27aa3c340928ceb1115053e445878e82930054846928080ff0c240c14015802a01fc1578149063e130c8c1814f061605d40b7817705e2490408780ff26161b0c314866508e204f40b6817921ba09543e48deb093e16f41788e01034e365431f41a7854e05f41f190bf055210f40d0cdcf138505b600a8149063e0bc4361814f00fe043c15784c30c5204f4238866506560c2c0b7832d09f2125c23b85c500421d9c70087f6829f00540a7938082d312442d240df8a86) (ReplayFast.packedGroup 6 0x124440240a1801602842f785b3024249542a18ddd053e0e2c15793628243078412092a12706182c2f5864081430e640a4814b00a600ec0f08121029e09049c1860b0141053e0bc93810d061afa0a5c4e121ba452a0a4c39900a600ec02781491ab2072c8ea41498076048402981e102923e8c120414982f24e042f58683263100be3b2802e828f06a438d413f860e492209cc28f051a27f208dc28d023504de35285950d3504c65738aed15e212ac574412f8c6a141a061c0c30549048e38081d6823f265426c89b6818f031c576411d8cde19c4585411996be117208bc1a1136504368e98085009609e2085d0a302560ec478a4101a046108c8144033a2ea014c0fd8033094d03be2d4868481db0a341488b2881bb270c14889b2806b23f434d40338cca151415a80350065033e9669366818f2b9c1bd8ae4817f1a2c34389e8817719bc26b81b081730de472040a987e632f42218c6a81332b9c6688ae88123135c5ff408b87ca08c42f3407386f21542037c6710cb9019626b887080bf0cd43c2404786f20732017c6af005d00d6091875e805f25dc41b85f312d100a63b98028805b134c85940298fe61f0a013c6790015008e33385450a8e213a00cc19900dd005671489670482031c4c5400b802a0ca40238019003a011c26f802700160054156890b08de140c08890b105be45d200cc0230032009c014800b005a07fc0178965093d00be00580230052006401681ff0a8200540238027012e0c8405b807305860ab407f92a30d2a44cc0ea802f0b2615c41b8933302fa20ec419882b14ba209a017c0270016083424f402d8046009c00a82ad008e025c19080b700e603fc25892a30d2a0064005809902ee4c74016805f124100b698b85410aee0d8487c40238016011c00a82ad04a200bc016894d0c1a00d42958023042a045a01ac00b005e00b43068015004e45d416e8136805f0054190800b008e0ab400d810f08e604e4940402d804e0054190800b055a0944023802f022214ac011857f042a118401a80ed1aca17cc888894f03e600b201ac215055a094417e820d129e40ec0d3918a805f009c00a832100160ab4128804722ea4a043bc895d03124de41fa81eb005e1a6c27282dd1aca0d6c0278183035e00d402fc5d70a3100d65e6931d12360faa017c00b002a0c8402392810ef20ab4128818907ea07ac9bc93d903e6186c01a804f0306067c27e80490be600541568321004e002c01792fb1d7a02ca01ac5f30016005419092810ef20ab4128818907ea07ac0f980270afe00be230802d979a257498e80650f86246c0a44027802a0ca4013800b008e483c016840f0be100b6309920c804f002c34f8047241e138400a82ad269a150420780ef004e07ec2b7802f05861a6424b845901f5009e0238015055a0b2c07f920f0bda462c0058541129e0b14190934d01de4c5c23084e112161a645e68931029e146444a8948801700541948027008e0054045800b006a0c8408880ff005a017c0f98ea108c211bc23a80be811700540058035065e4abc01382c30642011c088810f005a017c3bc938b0ff644cc0458393217e10f4410888f110e226c43f408b802a0ab40058063865e4abc17385632665009e00a802d004e1d0c00a908d008e002c016803500be0cbc03184df06623b5c9bc80c900e702547674065925224fc3a9874880c7009c00a8047001600b415680650e6e11bc0394027802a00d41978063004e0cc42cd4063808e00d446a84df00160054846802d00be018c05b80a880c700543bc800a80bf0ab4270833111aa1cdc193807300be04440ff80290541017e2708e570086019425c8478806b00d4023808b002a044407f805f005a002c0f9832100c611d498e80908117011c00a908d005a00d400581f30116131c26f85d1012314642a7408b8016005401a82ad005a1cdc0398665064e011c9c4806480bf00d40168983008d00d6016800b002a011c1568035021e0b0c3bc80b901764abc30e82e7091a1a6a01ac01500160c84045802d008e0ab49a681f30122131c26f8331019e009c06e90691c32048c239856302e60cbc5e69133093e040421e83c3092a139401a888b02a208ec3a24035854e00d431b8a3513da28ec02f8a3882030f8c1d280c881bb0054005856720d1033e00a802d0662011c00583210ef202a604a81d51e610246023801500160c8404581fb055a4d34021802f028e02a40ea818a811706dc005402f80ca395c08c402d802a0ca40058047002a00bc016832f21ba17ac1f6860909be0cc434d813125420472031c00b08de3a82016c015008e002c017802d055a0432016c047002a45d4005802d211a00bc2de81f3055a0a9c193806309be495c021814b0f9a4e24298822b0f8e06bc16e808b0a3200d49c68d090216163a045c2a70bae302c4628733012203740b64063802a011c005802f064e00b484681f3055a019434a84c712ba033c29885d10a320cdc031834d0202022a067c66b07061e4a032c065009e14ba017c2ad269a07ec2a193c9019e003c017910f047900b6156920f0bda0c9c016810d82220b0c9158ea109120b9a016c33109c2395c02193790fea185c2f4400b802a0ca400540258bc219ac1b585fe8017011c00a82ad059603fc817815b027e002c012802d021a04bc4ae938d0dc614643b7857d0eea)) (q (ReplayFast.packedGroup 6 0x1840af81671c6a39e473184bb2042203c08080b480c310a4030810308ad0186021850d0a4207140c99028808b034c0068ea5007201ac214804300ee01e41d6880f08b20d7c81587170c7a361a01ed023035e003475280431eb6038c0b0818f008a363c01c80d3007a1bec37c91d90dd201e40a18113101d00f60d79023008a363c069800d1d4a00e47ad818f02c210a402181c50a1a115c1d683cf00f2408435b91d90e9646d401e80e5016a3be40d58100808b3d6c214800d07ba3a6c22b90290a4e03ac71a8045030a029a01ec53f007a09dc80b403d801a3a94071818f0dd6050c250853f050a40b401e9125204500f60c7808f00c2109401e411389424482046c50d011a14b47c3408d811a108c030800d1d4a010c0c980cd02ce49b40e282650df614fc36d81a326e63be2075c00d1d4a023421180610a1a010c071819702ca14b47c380cd032a49b437c82650dd2050c8c484a105e608cc2138723201d0146200838b00a238d2050d20d0c62164424c85c2801b0134006405587a6363a015d02d04d6405a006c02b02060032015d0270056028402a902101d610249298e3481d7010c02a90211a1a1af437e8f8701b6057c2048e3502ea3d6c0c781c50a1e073481440559f0e036c006804307ae0ef46c7902300aa057c0758ef9091a40a40c9850f038a1bf400340eb801a0ef481183d70d76363a02ac00d077a408c1eb8d8f00aa3e1c08980eb039500ae813800d005605be810804f87aa40aa015c0a10086013a006c043005640848e98d8f02f63e1c0069027009f343435b874b236a378c811848f1df203947ad816f03350036006817b1f0e00ac81091d31b1e127c02181812046013c35b874b016a104c22b404f8086013a0c0d1d30856117434289b50c7a06fc1608d86801b474c0159021001a203c92c902682f7474c24f802b204206040e4800d101e05ec81590270b5a1bc467841c98086060401d81b9851626720c0c02b204206e48138fe3035e05d40c041b9835e07240dc8181830222ca0dcc02b037240820e4c02b204205d40dcce3508060ae47d1853f204905ee0159021001a203c3cb902680572e341b1802b0712010c5c9849f03ca024422f862b204d02ae2e185c10c7a0722050d20b1b1d00361d783b5204600346c7409ba06600da027c037230a38d2026c4990015010e0219027020601347c38043204e14b40e8804d1f0e010c813852d0156117c055804f1c6a010c813902b0c7a405c1278259201e02847ec404f813601347c3804f02fe010c81380ab028b117c804902a8157010c0819026813701347c380430a5a409a027c043204e01347c3804f0a5a074a027d2271b1e01347c3819d009e3be2021c0430156026a027c12903c1010e0dc9023013601347c3817b1d4a07a46c781291df2010c3829021069e05fc01c86970ed612240a290bf1b0e013c2b58ea08087026c021807b8e0a4082021c09b009a3e1c0b88f5b02f63a940f48d8f0a4640a40cb850d02523be40ce8039037210f436680e3011e408c03d804d1f0e026c0bf81e902f605c40218f0f1b0d01ee1a780d7082e01ec36384c90d8209941ff8e250eda1124812844f086a17f481641e9a44e026a0dcc09b244e026c0268f87037207868c28ea483a300ec0eb41b99b1e04a40f4409b813601347878f86813738d480b81ef03a238d47f19021202e015c0dc902501360d7c127900f03c2212a0f7c2591fb107467f190210dce363c81583d503a23be40948b931d4907461ea804d1f0e067401d81d0809b01340f6cd8f026b1b9c810808907ba409c204812da44e38d204ac3ff204d013603581af03da04b4752874d01d6122499981351c6a025402685151d420b1209ac0eb266612241f082c5022204d4015809b204a40ac20185630722408209ad1390b0614ec1b68135204107b6156806b035e04b475292410e9907ae333863a83d3123c77c41dd8f1213aa0eac0271389073e3738d8e839b122c811848d03971aec77c41c98ada361a0dfc3c9090e19820dcc4011c6906de0b390eb251106d681386cd20460ebc0259020830f122c81441358806409208dc309201d02767c38d8f0e9a04b48ce8ea48123008c3ae4031a1ae34aa00ec00b03720244461828d263a401c348801d03e607dc399873b10b60ce439f8731006206fa00ec1b90122230c803801d02f207a40db8237023500760dc809111860a3498e9007098e1a4400e92a3036a216c19c811b0e7e08c438e873104c602747b681b709d204d43178186836b0bac15691ad22ea014c0da41bf83720244803817903d241140db41bd8b6e3f8203ec2ef00fa00ea0dcc1b1001502462698090836f134c2ea41b385d60fa20a5c14b135506c624d803a834f034c93641a18ada0e220bec2c3022905ce25d909881fb199433380fc82d305a4005416d8c26058a0b4c49918aa00ec5fc8c3f09ae19c458180bd20ca282a0b1cd03004103b60768c25051e2bb20adc1631b0103e6335913901f2145a0acc061012610743a7415395da070458e414b92de06e40a98c1c822f0b2c0a5859d09163b74166800b02960b2c2ce8155022e0bbc93d82cd05960acc8ef819f022905561e58088829f067c245927a822f002c0a582cb0b3a0b3433482ef074e1264245894d029a3ef43158f4f022d052e00586830599052617589748243) (q (ReplayFast.packedGroup 6 0x40b400a90270916123c8148ef901c2066420a826504d63ae480b4015a0560044215804b08b100460088d9500123e1c00c80111b1e00ac407902b0a5a00dc71a83ad0d8a18f40d08014806f14b40bf90090d8900ae0068ea5007200640af8007204a408c1ab80091f0e010c04d80b11c6a464c0b8803e8023004400c80091f0e00dc71a817f02e20eb436686ab2251004601b8e35204e004401e80d7005500f6003902520463ad43aa86c1006e38d4008800d1d4a010c9a8802b8102363a00cc02b0032409a015c0091f0e14b40048f87002206740e94019800e40941ff902108020232008c00d1d4a3be40708007204a408c20e80091f0e010c00c9027002240842018e350106203c0549029020600f2008cef90032409c811802b002238d201ec525261900460e780cb001a3a940708007204a10740048f870126010c1e7852d08be4c348148199233e0044815402b8032409c0048f871cc605fc1e7852d02890066003902508020ffc03d8e348013010c01e81930012409c01b80db0a1e38d400c90211cc6057c0e286fb008200248138019204200ac003902506ba0142020c02b001200dc71a804119b21b32020d1d90012409c06d800d1d4a010c09a93511b1d00ae0b78019800e409404a8009807a064c0039025001a3a940218009204201040158019075a0f741e18d8f2046034c03c91d902b100660049021000e409403080090032408c0278083101d00660158007204a00f420f81930126123c00c8ef92286017402286c8809f00ac0068ea500124084020803d0326001c8128043009e05648ec807903d9011606981e6805702bc0068ea5001240840208007204a010c0158ef9026a363c2479023101e023a015c00920420034752803d251200ac6c780451c6a33640068ea501c2001c812841f00860eb41e380a9204500ae8a186bd0db61bec0578265001a3a940049021008200f40c9804300d601e403b880f075a40ac215801108ba14340e383350512482480b40118c7a18c40154009807a064c0068ea50086028400483ad00aa3be494486db22861bec35e801104ca02bc35c81c30a1a0cd41e98d8f00ee0a2480b849f24121a12008c03d00aa3be40068ea501c200241d68007204a107c0c980930086467c069801080ab00241d680a1000e409401e841f0326024c0068ea500860f4c6c7805b0072034c02a8f5b034640ac24780a7204612841ab815d012e23940d381590a1a47241d0857b0156117c05ac5b30711025e04b8265019210bc816826f0235029e1e9902b00aa3d6c0538007204a0f4c6c780d300b600f420f819301260d42053c1a3012e0994064842f205a09ac1379017201e18f495540559b1e034c0068ea500b602840039025007a107c0c98093008612947798245235e48c436486f704ca070c19a8289053a405a004c0a71eb6025c05a81a300aa001c812803d001a3a94021805b0072034c03c86b70e96002413280c908563ad481140b5801a3a940218ef907a6363c01c80d300f21adc8da9288814f00f40039025001a3a9425286b500a902860068ea502be059c046ce631c6901862018e34807b40a4245801f007a06d4814801f1cf500f601e9028809f033406981e71c6900f62459023000e4094006803d1d49007e027801e807b123475a80e31df1007e0819021000e02548124007800e007c0c34007800e38d40308f87007a00da00fc0611f0e064c0038e35001a3a9401b8429019a010c1e1848f1df206dc2868456800f01847c38007204200347528043011a409c06d801f018a104c21990290142064c28781c502be05848db80a71eb6363c00d8d0d01a2055a00fc08d204e01847c3800720420034752801f091612348118ef9082e0ebc05a80e3a28a4a2200fc0611f0e023481380db000e408402190290832064c28780a1038a057c8db80a71b1e007c68683f501a31adc25081dc8143010c00390210df6476468681ec811b01847c3803d1fd20f0c8698ffd24b20284848406180c2409c00390210086034435b8d0d011a363a068c00720421d2c8da8de32046122c00c9028811b04b4003808c81530b4437087550169001e38280071c69023e81980788097012c7ec863d202e09643828e34809715b41e88388807f33547ad4037a04e10248108401000e409200cc00d1d4a010c24791911df100567ec8259202d001e027800d1d4a010c00380190916123c8148ef903324dcc8a186bd006e073a003c007204e10a401e89391f0d001e00380118096363a003c0d1011e408c20b800d1d4a00fc1af8043000e01e48d786b70e960e6c00880a91df2123481480e31eb6065c0b2898902821284179924526420e241df801481c70d7c811808f01a2010c0068ea5007e01e420b86b70e960e6c00880a91df2122438c902b0dae158401040a98086001c8a180e505a23d6c0b99028811f10f437386cc8033122c814808f075a434c8928fe91e6612842a480f90032409c7fe8ffb071100660068ea5008610642478ef908860062047c48b075a434c1af843107ee15248928e6f23a20eec1c583890d2a409c02b92d3114a009c2d380a8811b4084204902700c310a40818938808b003475280e102ce00fc02186d9251100f68118429007a01146c783dd1d36115c814808d0259011601e9023001a3a9403580d3008a1adc35e874b0dfa) (ReplayFast.packedGroup 6 0x1ec01d89b300ba047c4db8995005e00a44de837b007239044e08def0c1226e434d846309ca00da046c05d023e00e401489bd0cde16e47f089b30daa12744e093d50d0e48a2037cddf04f605da02ec029137a009c02689bb0087102c4db40398016126c01d8313136500be24c89ba8053075424c89bb03aa26dc00e808d007216dc03d802f132a010c1bb8029076d010e18a8042805f02344dd81d5007216dc03d844b0b5226fc4db801d005e270407985f50a721f5c77a879b07ca144c27291eb1ae226e2017c08d03aa00e42db807b003a26dc2a185ed06ee3b644dc8d1d005e1dda01cc9bb011a187c4db867103aa19e409d806f132a01744e086871ce626cc177803880bb075441085431a2a017434489b9078a0f3202ecddd06e234540f985ed0a8601bc4ca89b70ce20172037c08d137626dc338801d03aa126c03d8377011e17b44e081790d0e26c4187806f19321bd2047c1d5093625fc03d89bb136e1a1404789b91ae236244e084e50a863d2c6ee858d229e09ca047cfc3278a37ec452408d936e19c40ea89bb004e17bc2d9849b00f6268c4e08687011e26cc43e84431ae239cc046408f83620752046c9b91f862652021c1b1136500ce0eb93d50085009e0268b21004e2ccc0468af3006629340dd89c303ae023c58781051d221a0c74e408f81fe02345798033149a023c0b4804d16422c3c26a878106ee3f52019c9c3011e05a40268b21161e0234579803325fe0ddc3ca87731a3a089c58c408f804e126c599408d804e06c4599408b837a00ea019c027166606c40138b3305d645d4579802716660bac156804d16422274342849b02d2270c0e08055058a00cc2a084a680ab474c2df84f505a60e3c02a84a280f3188403c4083834a04fa037c68700dd00a63388028810316a4997407b80762b9400589b509322bec00e81c100762b94189807b017a48a203dc67115ed01e68ed802080ef039c010401f83ae007a016c447005900962a18609004901ae00e855d0019017607a808b01ed0156296811880a33c446d781291d75013e09c80dc808b2224015403f8016126c0278051008a2b644f1803f0b6617bc5d780750efa01546c5405180ba2f6456c8045175e0a4c4f18075045e1c443ec93b6808b01ac0f9803f11b200ec013802317b61d7439d8ad9175e2f640288b9f001a19c400e815108be0112035c1f314d600ec5cf831515b2009c5ed800d0ce2007401f8baf00d617bc39d845f17b20144022406b94d6009c5ed803b173e0c5456c801d001a2ebc035837113c6041403a8d41026501ae01f92d317aa02b42bc8bd70d0e0034338801d007e16cc56c8bd9052617d43e9405d80762e7a025cda50d0636ba022c44515b22cf45ea8209052637041408cf4807f2ebc5e98ad90076278c03a800b00d62cf4006837b008a2264025870b0eae2f5c1dc805d0bd610f45ea8209007e466c116404580a20112035c2eb175e2b645e9800d06f6278c03a8067214236c404391d30291019e17582ad00b714dc3ff404b8f5e003459e804b17aa19dc10485870be612ac9e28bc68097009c5ed85ad00b6012a028c05117a601745eb8b9f17b20a4c03387a30f9e4edc02540678b16003202ec05d00c316b42f586071bc2349c320405d82a2014402e8bd280a32e7c2d4805117b20a4c4f182a709362ebc08680751b5d01765cf8bd90526003400e93011c3e19bc32b911c808b01145cf405b8d0a15541d6805b001a0dec4f1805d15b201d46c586e71ffd01760fb8ad880b72ebc5e9800d06f6278c04282bd15b201d49468dc680ab16cc34282eb09362ebc56c85b313c601d40428b3d00a22f5468f8f3a80a323642884045808a013e0138bda808b2f6414980450097126c5d7404597b22f5459e8209276e1f44386822d00ea278a021cfc51f7e0ec46c040418146136c22283791142104432b88a70ec500fe44191e3216d00f6121927d1c0900e634289c4806f08146f3402b8412001a00fcce9245100664328dbc802b0bac83d40118936002a006c00b001a06c45ff400d803200445de801d0d16003463c866f002900660088bbd0d160074640866d002b4dac584400d801a2d940088bbd0d160c4c00e91f7002a31fc93f872f0672192411882370e8231f439585ed08ce4dd414a40158b6600345b28011177a0aac1898937134614442808c7d18f617cc29c8066802716cc4d140118016004463f800d16ca0cd449b8b09051a005400985ef06560e7410e9375053a4072009cc79161207dc337828d002600345b28313003a006463d8693161207dc0088c7f051a1d1c3888229040237840bc8a1104222a6200ccb091aaa473200acb09051a00345b285b30b5a31e463d937503ee1ff48e64013802231fc34486570d0e31b463e89a30bd616cc76c8b0918f20c1454c401180222c243448c6d001a2d949e2868718fa17cc309820318f50046148861f001a0c4c19a801d054e004488e8b650cde31e42d49375050233b2008c01d0c3e0cd415382911a0e49fa006c01106260074345801318fe0a44206801318fe0a443458335003a0bac00640138d16002c5848313003a12f48ae8c7918f614cc45d401186522ef2006c2a719fe49fa004c39d0501001e00f8007204e00440048d6f1f0d001e003902502d6003475281351b1e00440048f87000e4094021902b0026)))) (q (q (ReplayFast.packedGroup 6 0x2c0088ed70932115c005800100060bac008849900c2089c15e802b010a003c1618de5003243cc009802100ee17bc012887d02f2051c00b400f80060af4005922f0936006a000c0030016000402b82bd245e018400d85b9093a0f3c9ec81fb0ace235434a864709c64e2c007401b80ae0e2a000c01b014a000200dc00b00c247ba000c0010022002c00182eb0e320af401588f30932194419681570dfe138c00d88d51d4100060008003057a0cb41958ed708d10006005849b000100de7728d7702523a4a000c003057a0b0c0058085093200ac01b800100060b0c00582eb00c248640a389a30072007408a892f134a267c20289a8807317bc0fe857101fa145408a881c806f002c001808505860bac0308013004216cc0a3811480573b5c6ea88110755006690c854c8007002c310850500161b94001936527c60a02001c00b0c421a142d98389000610f403c8019055a0b9c24784a28033002c34285b300c200b4015863300321a6c9c0913f090a014c750402d828e49049c0402b80160184001843d1dae013431086850b660e2403c802b0946122c0168031076a01b40234031806e0e32016c389005e124c9ef402b80161a140cf84a3091620a40df40198c6609dc32740038006002c34286310d3614842d986e50c420184015801900623e8c327402b855a1214246875e8033002c0018d9500c21a14318869b035a475429086e5091618f403c8281091a00b401587c527be00641c7800b0d0a16cc03c806106f2054a00ccd5700ea35d46d28d531b66027400c819104d6036421293e905fe1aa2015c00b1b2a1a14318869b0c421b94245863d0b6601e4017803900e600ac51740398bf200de00382251b6100b600580030d0a18c434d852109ca16cc03c802d13a6274400e89cd0a06144c1bd9093139d00b600586850c621a6c24686e50502365403081ad23aa148424585b300f200b49ef837b15862da403a8018805b2d345bd81c1071d000e005862100f200b401b848b0072000a01bc02d00161a143108079237e00dc1568003037e00e68e984a2806f002c34291bf005a188403c8037055e06fc28284a2806f002c03086210dca1a1434d8633050249ec0cf81a9011241dc78c80071b6e3ebc112812b005d00c6157805a805b002c31080b50d09007e00f804d007d007e0058071006202fc00f89eb005a266426a803700b231ca01bc01f13d600c44f4802d001624bc03e8321005e279c40f89c6806300b406a800b093600e401b803113c900de01b800a8073007c4f5800b007227942db80130896143422f86831a2200b44cc800b007227942db801300ca277a01cc00b006216c44f38039102e02ec4ef403993be007c4f5844706fa1c1c0c640318026007c4f5866f005a01044cc401f805a266426a800b0062007c4d186d5008616cc00989e713ca20046f7881680630184497401f93d200b44cc84d50016007c2d985b913ca02e4009401f817e00b44cc800b0072135428683350376007a016c00b006227a401686090d36139436a80131bde27846c489de805b017402c800b13d6004401681b113b500b619a8313052200b440b84df0f421ea42378503044e434c79c40718936004a02ec03113d2002c7a589e5008627ac20589de808716b44d14031808600c44f340598ce2277a021c04313ca277c255840b13c210b44f540438016126c00986870a1a209c681851101de17cc4f589df003a112c338804319b500c601889e10016126c0098d7113bd00c62bd85c70016209c26f87a10a06426c01a849b194e1a1402c85b3005e276c01889e48087002c18982ef13b500e603089da806300c49b640378bda150c68a897f079900564e8883b0b6616dc2d48a2b144e00bc33b8209007627d414982290e161c243b987270f5a0a5450e803f14520abc2a185ed0cd611bc060800d0c9a286a009c00b002a282401b81690026008201bc00b007627bc0178293002a2824189803713ba00e44e58e8902da281a01cc61f054e27bc0178293002a282441782eb055a00e483d85bf0a8619ac175813c807300540b68a08806f00dc19489ca806f187c15389ef002a282401b84c71e2e008201bc0370be6058c167802f052602f45038209050233b49b54037859e0c4c0178293002a282405e80211e9617b450381df0d2e08242638ced019d005600a89cb006e00bc01c8169051e002c9b387cf0fa21cc43d88a1d0042281c01d85a913de0a9c8228d0713ba12640218a02802b005401bc03700410056017803902d20a3c005802100ba281c2d487eb054e005202ec02f007205a49b387d90e8e1f3c3dc83fd13ba0c649b689ee806f00e40b4800b0be617d401b4039807217cc005882f0a02008201cc0390041010e01789ef0b8e14340bc899d037201c487a403980ba010c01c803b13dd01763388a00808701342698a0280730c4c0268335105e144450385390bde171c05e922909fe06e411b925513b900de6818a06805f002c24c89bb005e009c0148043137900be005802f09ae26da017c02f006e138424e8029137a43744e08535011a01ec01c8029137a0de433e403793760234269805d137e457401b408d805e1a2434389b907e22702030c03b05de188202ec029137a00e4400849b00f500de4d789bb005e134c01489bd0cde01844e081791de226c2017c00b011a) (q (ReplayFast.packedGroup 6 0x19c0c481bf0d8a128a003c08723a625d2002c00100160014007800703620bac60b89f515d61a140d985b1004201d4175800d00ce46b41bd80871b61001e00581b100160044140800f000a305c4fa8aeb1696306410480070d06003401b807506f64d22008c00f000a002c03e80e9182e2bac00b80250d0600740068011057a126c010928d010a01d43ac4011801601f46ef8c1b182e045c07f8010804b00140078017001601f457580010d0a16c40198005001601f457580e9001e1a142d8802100ea005c60b88f5010e00341bd8db10dda015c946890d04ea1a9a00bc00b00fa005c00dc685026e460c89f4017801601f460b868323620074006811701fe0afc0378c1b0023130401b400f8016005c00d8d030c36003c69782170102126c990400f8036150400580ef0b52001400f8aeb001e389c008810d1c020af47a7401b803e005c00780050002002c140801a803f022c005401b983a2bac5a58c190412001c34190672039005e00b800a801f0004005801b002e003a00dc07d054d003e000800b2776001400586850b6e00ec5758b4b008a3062002c001066a0534002800b001e005e1758015a35a002c17580ef0d0a0ab4031400f800a003c01f830d00360cd40058147002e0a0400f80150d0a0a340128f4f058618dc8c68e8913a10096373920b04f207f48994015803e002c00b8281066a003c0a38005003610fc3418d8703e60054146804b1e1604ac7ce4017866a002c0078147000a00fc00d80e90b52007400680251c4e053c00b40258016340c30d85a90a820c343458d2f12c615d42309336802f002c07785a91c4e05540be8f4e800b003c01f830d0d160cd4005802505d61a0c0a3801d000a07cc00b801f244a05f200fc3350c5d005e00f918c800b002c01282eb001e0cd400b803d0082489c3178043000a0acc16540438016009434182eb002e0a0400d83350c5e003c72e8109007e00040a5829300d5010600582eb05021a0c00d8335000205347a7403d80160094175801705021a0c007801b066a0afc008802123a613d40148f4e802f002c01282eb022e005c24d91d2802f0094005800f00360cd400b80378936008200bc00b05d6045c15f868300020eb427a818900523d3c7de845d002d00a61d6800b0d060bac00080c31e3a1fc493d4025801e006c19a800100161a1401285b1005246b409b8033822e474c015c2a71b0d00a60058685004a16c4043801b01d2008403a833500020a34153804a804b002c00083e8803f2894299834c801f000400582af0d8600a40078685227e039c1f4400f801a0004007801b066a0a9c0bc801f0049003e00586830d860abc007854301823452007c00b0d060cac1948029043a006c19a8001001e2dec6588cad04120a4c153901c801f00ac337800b0d060cac1948029043a006c19a8001054e0a340078f6d0066342480e82091702083c93f4033996a20b43cf8c94801f000400d828d066a0a9c005868300520ca40eb800e8057002c341832b065200a410e801b066a0004153802b03ae00cc146800f801e32d402f8d18801f006c19a81f7001d00ce0eb82a716f632b44a880ed22e100ae19a823f00161a0c36182af0056043c08880f105ad00ae19682af1dba333c39b916f27b20124015866b0bb61a6c03f848b23aa02ca015c0010016199470080b30936117a014c329055e002c0148f4b02ee11fc03740178cca005c005402980360cd400082a702f2007c0068025803a4a9a00fc33503ae1a1c65c8aab05263382004c00b0b6216a43418001055e4e04282800900aa13d46d881af0215006e0058001004e126c03d88031b9d003e69587ab0e2208a41048b4b06264c02002c18b0306001426f81d8801309440c4859102421a6a001cded0425000600580030d06003c306800b00060bac00480010b96497440885a2801f002c00182eb0502018400484991346003c000801f0022329c1c48025028e006c01480890712075c7a7802f27aa124c01b4029801e00840058003093200240008061057e474c0158f4f0065009615783df1db9007e34a800b1346002400085cb007a126c00780090002000c00f82af1dba041c015920111e5007e005800305d601840048499003e261c93d401f8016018434a84991ad64c6200cc115005d003e00580030b6600042f785790dce0bac7fd82810eba151c333853100c2002402681d71b2200f40078287271614042f98019028e009401489111556045400f82370b9a1f043908f7d202a088c6d1402983ae04540144039a7aa056a012c5ef0b6615e424d8b9280333b742e4830a801f002c2d980010bde15e40048647079e003c5c98edc801f002c00182eb000217bc2d985790c8e0f3c7fd82810dce3d3c0148061001201340eb814717260452004c0010016018400480910b664e2c06f40098002002c0018061001e00249c5868301bd003e026800b0bd605e4007849b0111003e00c804d0016003c092849b1dae008401584570a99006e005800305d601846b59264801f002c00182eb057e0acc34a80612592089c9bc40098016000c341800b00060bac0048001001e006c9eb86468037002c030812f20f20a72007c00b1db2268c9078179179a1a5c2638061005e047409883130432003a00cc0030d06002a00bce0109361612007c00d16262c742558b1e8003) (ReplayFast.packedGroup 5 0x8e005800305de001c0a386830052003a00fc005001a002c001868305de001c000810d010215d4153801d8502037c22f8f4f00460052009c005013e0034003800300161a0c17780010166343c895927a800b000c15e87d5000a000c042800d00161a0c000824a800b000c04291b1057a0b0c00680070016007434182ef000a00040fd8ddd054e007c36191ff02f2030438c81d70cca0da431b8495005e004c2728b770a3a11340a5401f8016000c1778001057a0b0c1538683001a02140038147003e19941b484950c5e44ac31b854d0025007e90d80c0801b001c001800b05de003415e928d0ace030433580b70d86121493d400d801a006e9178b8d059500560eb803900f500360038003001238fc14086e70cce0afc15982af23be23cc7f680830a1600341c4400f9e9e0144017400d8016000c34182ef000e00042b982a70d2a3d3c94a802f024618da004c00b0d0600241b48e01090e0f3415f81168013002c341859d04a2002498b9321024d00268648767022d000e003800100161a14001807d0b5216c4010800d001e002400a804f09660a9c2fc81a11b0d0056003800b0d0a000c006807d005a00242d485b1004201d40078005000200546db844b029a361c3178d3f1aea01b416080530382052c9a282511206212a00ac0030016062434285b100021172004c00b0d0a000c2d485b10042001c03e802d000a0004013802f0896007408e8009002a2b6c0348aec802b0004013801500350026017800b0d0a16a42d8802100fa00041579381001201540e080c68037112c56a8ad111a21e543b440158002009c3458c73061a102c573400f8036002a006c00b0b62021c8e981168007002c00083e90016001c1408685000a000400f85b7005a003c2828227000615b471f82c5059a3fb407f84e5003a0a9c6c3802700f6200c00685128007007c003800f00161a142db822700021b14282802d050200141538003094601ec00980fb1b0e12bc09e8563002a0b049c984951a7e076c1f284e5035e08e41e0926280070da400190d3002e17b405682af0f25005e000848b1bda00d2007c01f0002002c00382810d0a16dc0078505000a00b400b802b03ae0b0469f813900260a9c2b686c5014a18ac25180311c92434c2ac40178a0a0abc0eb8027005e01ec9ea844b1a7e0b040f580ad0c0622143628f0d19ce3c4a007c01f00020a9c003802d00161a142db8281000a000c47980150592474c6c3800e802b158c008c0c10d86486a007c01d03ae009c017807b27aa34fc22580ff0a3600363ca87990ee61abc8788098800f002c175801500160bac34282ad000206cc2d88021000e))) (q (ReplayFast.packedGroup 3 0x2247a7849310060cea004c00b00060bbc003800d028e00141438683001e004c373800909ea1ffc14082531e9e075c00c4013801e002c00187d50d060004044824a801f001c00187d5000a0a1c005868305de0004086801b010200742ba400d800e000c0058683055e3b7492087d511e6003468a871507bd003676e91d300060abc3ea800b0d06000401084f50d390016001800b0d0600040068005001e0abc76e87d523a6007c125400f800a001c001800b0d060bbc00081470026121c0aa87d5057e05347de800e8027001400680070006002c34182ef003e008400982bf0b3a0b6c0118d951cba425c84183af2115) (q (ReplayFast.packedGroup 2 0x4a341254005800e000c00482bd0faa0214002800b0d06000400685670021003634e807b051e05a2004c005050e001c001800b0d060bbc000800d028e002433382bf0566045c140800f021a34542ba857308be3d3c00b8695002a23cc0f1400f8712001c0018009057e045c000802100160a0400282870d06) (ReplayFast.packedGroup 0 0x161264005849b0016000c341800100120af404287d5000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37119 : (runProg 6 (evenMask 217) (s37119,get4 s37119 0) p37119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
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
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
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
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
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
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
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
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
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
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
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
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h22 h28 h38 h52 h64 h72 h76 h84 h90 h94 h95 h106 h107 h108 h127 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u102 := (R u38 Z1924 38)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u54 := (R u62 (R u38 (R u22 Z2792 22) 38) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37119 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,Z7546,(R u1 Z4 1)⟩,⟨Z917,(R (R Z4839 u76 76) u106 106),Z917,Z917⟩,⟨(R u38 Z1928 38),(R Z5611 u106 106),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R Z2849 u63 63),Z6906,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4142 u84 84),Z7709,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z4987,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2161,(R Z5772 u106 106),Z2161,Z2161⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7056,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z444,Z4458,Z444,Z444⟩,⟨Z1472,(R Z5134 u84 84),Z1472,Z1472⟩,⟨(R u107 Z2438 107),(R Z6495 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3501,Z7222,Z3501,Z3501⟩⟩,⟨⟨Z696,Z4698,Z696,Z696⟩,⟨(R u38 Z1731 38),Z5491,(R u38 Z1731 38),(R u38 Z1731 38)⟩,⟨Z2632,(R Z6791 u52 52),Z2632,Z2632⟩,⟨Z3737,Z7405,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3980 u76 76) u84 84),(R Z7589 u28 28),(R u65 Z25 65)⟩,⟨Z971,(R Z4880 u76 76),Z971,Z971⟩,⟨(R u7 Z1993 7),Z5638,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2888,Z6938,Z2888,Z2888⟩⟩,⟨⟨(R u38 (R u22 Z266 22) 38),(R Z4184 u84 84),(R (R Z7746 u28 28) u52 52),(R u38 (R u22 Z266 22) 38)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u86 86),Z5029,(R (R (R Z1231 u72 72) u84 84) u86 86),(R (R (R Z1231 u72 72) u84 84) u86 86)⟩,⟨Z2295,Z5826,Z2295,Z2295⟩,⟨Z3319,Z7089,Z3319,Z3319⟩⟩,⟨⟨(R Z519 u43 43),Z4494,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u127 (R u95 Z1586 95) 127),(R Z5175 u84 84),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u108 Z2485 108),Z6717,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3534,Z7266,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z740 71),(R Z4743 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1791 u43 43),Z5515,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2663 u123 123),Z6823,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3775,Z7437,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4034 u76 76),Z7620,(R u1 Z44 1)⟩,⟨(R Z1070 u86 86),(R Z4908 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2038,(R Z5670 u106 106),Z2038,Z2038⟩,⟨(R Z2926 u128 128),(R Z6980 u52 52),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4356,Z7800,(R u71 Z329 71)⟩,⟨(R u90 Z1322 90),(R Z5089 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2345 u125 125),Z5855,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3359,Z7145,Z3359,Z3359⟩⟩,⟨⟨Z620,(R Z4576 u106 106),Z620,Z620⟩,⟨(R (R Z1632 u28 28) u64 64),Z5427,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u121 Z2535 121),Z6740,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,Z7296,Z3616,Z3616⟩⟩,⟨⟨Z777,(R (R Z4764 u76 76) u84 84),Z777,Z777⟩,⟨Z1848,(R Z5547 u106 106),Z1848,Z1848⟩,⟨(R Z2716 u84 84),Z6857,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3809,Z7468,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4090,(R Z7665 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u22 Z1101 22) u54 54),Z4964,(R (R u22 Z1101 22) u54 54),(R (R u22 Z1101 22) u54 54)⟩,⟨Z2083,Z5698,Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R Z7020 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4408,(R Z7842 u52 52),(R u1 Z389 1)⟩,⟨Z1375,(R Z5112 u84 84),Z1375,Z1375⟩,⟨(R u126 Z2390 126),Z6307,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3430,Z7191,Z3430,Z3430⟩⟩,⟨⟨Z653,Z4650,Z653,Z653⟩,⟨(R u65 Z1694 65),Z5452,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2589,Z6763,Z2589,Z2589⟩,⟨Z3672,Z7332,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z843 65),(R Z4818 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z1864 108),Z5577,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2766 u125 125),Z6886,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3840,Z7501,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3898,Z7552,(R u1 Z12 1)⟩,⟨Z926,(R Z4845 u76 76),Z926,Z926⟩,⟨(R u38 Z1937 38),(R Z5615 u106 106),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2853 127),Z6912,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4158 u84 84),Z7715,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1187,Z4994,Z1187,Z1187⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5780 u106 106),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7062,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z458,(R Z4473 u106 106),Z458,Z458⟩,⟨(R u95 Z1487 95),(R (R Z5150 u84 84) u106 106),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z6527 u52 52),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3508,Z7232,Z3508,Z3508⟩⟩,⟨⟨(R Z703 u94 94),Z4710,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5496,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2638 u52 52),Z6800,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3750,Z7415,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3998 u76 76),(R Z7594 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4885 u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2007 71),Z5643,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6948,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z4322,(R Z7751 u28 28),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1235,Z5037,Z1235,Z1235⟩,⟨Z2316,Z5833,Z2316,Z2316⟩,⟨Z3326,Z7100,Z3326,Z3326⟩⟩,⟨⟨Z548,Z4502,Z548,Z548⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5180 u84 84),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u108 Z2493 108),Z6723,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3574,Z7273,Z3574,Z3574⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4747 u76 76),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u107 Z1805 107),Z5519,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2694,Z6832,Z2694,Z2694⟩,⟨Z3782,(R Z7445 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4044 u76 76),(R Z7633 u28 28),(R u65 Z64 65)⟩,⟨Z1075,(R Z4915 u84 84),Z1075,Z1075⟩,⟨(R u38 Z2046 38),Z5683,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u57 Z2933 57),Z6987,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z4364,Z7809,(R (R u71 Z333 71) u72 72)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5097 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u62 Z2351 62),Z5864,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3386,(R Z7150 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z628,(R Z4584 u106 106),Z628,Z628⟩,⟨Z1649,Z5435,Z1649,Z1649⟩,⟨(R u121 Z2544 121),Z6745,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3620,Z7301,Z3620,Z3620⟩⟩,⟨⟨Z787,(R Z4800 u76 76),Z787,Z787⟩,⟨(R u108 Z1852 108),Z5560,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2735,Z6864,Z2735,Z2735⟩,⟨Z3824,Z7476,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4098,Z7675,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1135 7),Z4971,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2100 57),Z5703,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2963 121),Z7038,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4416,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u90 Z1421 90),(R Z5119 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2405,(R Z6341 u52 52),Z2405,Z2405⟩,⟨Z3443,Z7196,Z3443,Z3443⟩⟩,⟨⟨Z675,Z4658,Z675,Z675⟩,⟨(R u65 Z1701 65),(R Z5468 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2598,Z6772,Z2598,Z2598⟩,⟨Z3679,Z7347,Z3679,Z3679⟩⟩,⟨⟨(R u65 Z851 65),(R Z4822 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1874 38),Z5582,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2771 u125 125),Z6890,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3860,Z7515,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3927,Z7572,(R u1 Z16 1)⟩,⟨Z942,(R (R Z4861 u76 76) u106 106),Z942,Z942⟩,⟨(R (R u38 Z1950 38) u54 54),Z5628,(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u127 Z2860 127),Z6920,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4166 u84 84),Z7720,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u22 Z1197 22),Z4998,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u107 Z2226 107),(R Z5786 u106 106),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 Z3193 62),(R Z7072 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u90 Z483 90),Z4482,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 Z1510 62),(R (R Z5155 u84 84) u106 106),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2469,(R Z6551 u28 28),Z2469,Z2469⟩,⟨Z3515,(R Z7246 u52 52),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z710 7),Z4722,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5501,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2645,Z6810,Z2645,Z2645⟩,⟨Z3757,Z7420,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4010 u76 76) u106 106),Z7607,(R u65 Z33 65)⟩,⟨Z1023,(R Z4890 u76 76),Z1023,Z1023⟩,⟨(R u71 Z2016 71),Z5648,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2910,Z6959,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z306 7),Z4338,(R Z7756 u28 28),(R u7 Z306 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5044,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2322,Z5840,Z2322,Z2322⟩,⟨Z3337,(R Z7105 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4560 u106 106),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5188 u84 84),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2507,(R Z6729 u52 52),Z2507,Z2507⟩,⟨Z3591,Z7280,Z3591,Z3591⟩⟩,⟨⟨Z762,(R (R Z4754 u76 76) u84 84),Z762,Z762⟩,⟨Z1822,Z5526,Z1822,Z1822⟩,⟨Z2700,(R Z6840 u28 28),Z2700,Z2700⟩,⟨Z3787,(R Z7450 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4064,Z7642,(R u65 Z68 65)⟩,⟨(R u22 Z1081 22),Z4952,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2062,Z5688,Z2062,Z2062⟩,⟨(R u57 Z2939 57),(R Z6996 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4384 u106 106),Z7818,(R u7 Z338 7)⟩,⟨Z1355,(R Z5102 u84 84),Z1355,Z1355⟩,⟨(R u62 Z2360 62),Z5959,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3413,Z7158,Z3413,Z3413⟩⟩,⟨⟨Z635,Z4630,Z635,Z635⟩,⟨(R u1 Z1666 1),Z5439,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),Z6753,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3647,Z7309,Z3647,Z3647⟩⟩,⟨⟨(R (R Z805 u72 72) u76 76),(R Z4806 u76 76),(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨Z1856,Z5564,Z1856,Z1856⟩,⟨(R Z2744 u54 54),Z6869,(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3828,(R Z7486 u52 52),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z158,Z4108,(R Z7689 u28 28),Z158⟩,⟨(R u7 Z1148 7),Z4975,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5763 u106 106),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7045,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4438,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5123 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 Z2428 107),Z6425,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3454,Z7204,Z3454,Z3454⟩⟩,⟨⟨Z680,Z4668,Z680,Z680⟩,⟨Z1712,Z5481,Z1712,Z1712⟩,⟨(R Z2607 u122 122),Z6780,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3707,Z7372,Z3707,Z3707⟩⟩,⟨⟨Z859,(R (R Z4828 u76 76) u106 106),Z859,Z859⟩,⟨Z1897,Z5591,Z1897,Z1897⟩,⟨(R (R Z2821 u86 86) u102 102),Z6895,(R (R Z2821 u86 86) u102 102),(R (R Z2821 u86 86) u102 102)⟩,⟨Z3864,(R Z7523 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3967,Z7581,(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R (R Z4866 u76 76) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1986 7),Z5633,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z2868 127),Z6925,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4176 u84 84),(R Z7732 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1207,(R Z5014 u106 106),Z1207,Z1207⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5820,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7077,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨Z499,Z4489,Z499,Z499⟩,⟨(R u95 Z1580 95),(R Z5169 u84 84),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6665 u52 52),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3524,(R Z7252 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),(R Z4737 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1768,Z5509,Z1768,Z1768⟩,⟨Z2655,Z6815,Z2655,Z2655⟩,⟨Z3761,Z7427,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4022 u76 76),Z7613,(R u1 Z37 1)⟩,⟨Z1038,(R Z4899 u76 76),Z1038,Z1038⟩,⟨(R u71 Z2022 71),(R Z5666 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2917,(R Z6969 u52 52),Z2917,Z2917⟩⟩,⟨⟨(R u71 Z325 71),Z4346,(R (R Z7761 u28 28) u52 52),(R u71 Z325 71)⟩,⟨(R u121 Z1279 121),Z5051,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2334,Z5847,Z2334,Z2334⟩,⟨Z3352,Z7122,Z3352,Z3352⟩⟩,⟨⟨Z605,(R Z4566 u106 106),Z605,Z605⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5421 u106 106),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u57 Z2518 57),Z6734,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3596,(R Z7285 u52 52),Z3596,Z3596⟩⟩,⟨⟨Z771,(R (R Z4760 u76 76) u84 84),Z771,Z771⟩,⟨(R (R Z1844 u44 44) u52 52),Z5530,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2709,(R Z6845 u28 28),Z2709,Z2709⟩,⟨Z3803,Z7462,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z88,Z4074,(R Z7649 u28 28),Z88⟩,⟨(R u22 Z1088 22),Z4960,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R (R Z2079 u72 72) u102 102),Z5693,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u57 Z2943 57),Z7011,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4396,(R Z7825 u52 52),(R u7 Z342 7)⟩,⟨(R Z1365 u28 28),(R Z5108 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2367 62),(R Z6195 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3424,Z7174,Z3424,Z3424⟩⟩,⟨⟨Z649,Z4638,Z649,Z649⟩,⟨(R u1 Z1674 1),Z5446,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6758,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3656,Z7321,Z3656,Z3656⟩⟩,⟨⟨Z811,(R Z4811 u76 76),Z811,Z811⟩,⟨Z1860,Z5569,Z1860,Z1860⟩,⟨Z2757,(R Z6876 u52 52),Z2757,Z2757⟩,⟨Z3832,(R Z7491 u28 28),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z163,(R Z4130 u84 84),(R Z7694 u28 28),Z163⟩,⟨(R u71 Z1165 71),(R Z4981 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2145,(R Z5768 u106 106),Z2145,Z2145⟩,⟨Z3071,Z7050,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z430 65),Z4448,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1464,(R Z5130 u84 84),Z1464,Z1464⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z6455 u28 28),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3470,(R Z7217 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z687,Z4684,Z687,Z687⟩,⟨(R u38 Z1724 38),Z5486,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2612 u122 122),Z6786,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3713,(R Z7390 u52 52),Z3713,Z3713⟩⟩,⟨⟨Z880,(R Z4833 u76 76),Z880,Z880⟩,⟨(R Z1921 u102 102),Z5595,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2829,Z6900,Z2829,Z2829⟩,⟨Z3874,(R Z7530 u28 28),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,Z7547,(R u1 Z5 1)⟩,⟨Z919,(R Z4842 u76 76),Z919,Z919⟩,⟨(R u38 Z1931 38),(R Z5612 u106 106),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2850 u63 63),Z6909,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4144 u84 84),(R Z7710 u52 52),(R (R Z189 u72 72) u76 76)⟩,⟨(R u71 Z1174 71),Z4988,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2162 u44 44),(R Z5775 u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u108 Z3117 108),(R Z7058 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z447,Z4460,Z447,Z447⟩,⟨(R Z1473 u31 31),(R Z5135 u84 84),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6509,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3503,Z7224,Z3503,Z3503⟩⟩,⟨⟨(R Z699 u94 94),Z4699,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1732,Z5492,Z1732,Z1732⟩,⟨Z2633,Z6794,Z2633,Z2633⟩,⟨Z3738,(R Z7409 u52 52),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3990 u76 76),(R Z7590 u28 28),(R u65 Z26 65)⟩,⟨Z973,(R Z4881 u76 76),Z973,Z973⟩,⟨(R u7 Z1995 7),Z5639,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6939,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u38 (R u22 Z267 22) 38),Z4314,(R Z7747 u28 28),(R u38 (R u22 Z267 22) 38)⟩,⟨(R (R Z1232 u72 72) u86 86),Z5033,(R (R Z1232 u72 72) u86 86),(R (R Z1232 u72 72) u86 86)⟩,⟨Z2299,Z5829,Z2299,Z2299⟩,⟨Z3321,Z7090,Z3321,Z3321⟩⟩,⟨⟨(R u107 Z535 107),Z4495,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z5176 u84 84),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u108 Z2487 108),Z6719,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3545,Z7267,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z742 71),(R Z4744 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1794,Z5516,Z1794,Z1794⟩,⟨(R Z2664 u123 123),(R Z6827 u52 52),(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨Z3776,Z7438,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4036 u76 76),(R Z7621 u52 52),(R u1 Z45 1)⟩,⟨(R Z1072 u86 86),(R (R Z4911 u84 84) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u38 Z2041 38),Z5680,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R Z2928 u128 128),(R Z6982 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4358,(R Z7801 u52 52),(R u71 Z330 71)⟩,⟨(R u90 Z1328 90),(R (R Z5092 u84 84) u106 106),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2346 u125 125),Z5858,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3382,Z7146,Z3382,Z3382⟩⟩,⟨⟨Z621,(R Z4578 u106 106),Z621,Z621⟩,⟨(R u95 Z1637 95),Z5428,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u121 Z2538 121),Z6741,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3617,(R Z7297 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z779,(R (R Z4765 u76 76) u84 84),Z779,Z779⟩,⟨(R u108 Z1849 108),(R Z5548 u106 106),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2717 u84 84),Z6858,(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3818,Z7469,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4092,Z7667,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u22 Z1102 22) u54 54),Z4966,(R (R u22 Z1102 22) u54 54),(R (R u22 Z1102 22) u54 54)⟩,⟨(R u57 Z2089 57),Z5699,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2948 57),Z7022,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4410,(R Z7846 u52 52),(R u1 Z392 1)⟩,⟨(R u95 Z1378 95),(R Z5113 u84 84),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6309 u28 28),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3437,(R Z7192 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z654,Z4652,Z654,Z654⟩,⟨(R u65 Z1695 65),(R Z5465 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2590,Z6764,Z2590,Z2590⟩,⟨Z3674,(R Z7333 u28 28),Z3674,Z3674⟩⟩,⟨⟨(R u65 Z845 65),(R Z4819 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1867,Z5578,Z1867,Z1867⟩,⟨(R Z2767 u125 125),Z6887,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3854,Z7506,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3903 u84 84),Z7558,(R u1 Z13 1)⟩,⟨Z932,(R Z4846 u76 76),Z932,Z932⟩,⟨(R (R u38 Z1945 38) u54 54),Z5625,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨Z2855,(R Z6915 u52 52),Z2855,Z2855⟩⟩,⟨⟨Z194,(R Z4160 u84 84),(R Z7716 u52 52),Z194⟩,⟨Z1189,Z4995,Z1189,Z1189⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5781 u106 106),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7069,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4474 u106 106),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5151 u84 84) u106 106),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z6545 u28 28),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3509,(R Z7238 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R Z704 u94 94),Z4712,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5497,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2640,(R Z6804 u52 52),Z2640,Z2640⟩,⟨Z3752,Z7416,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4000 u76 76),(R (R Z7595 u28 28) u52 52),(R u65 Z30 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4886 u76 76),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2010 71),Z5644,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2905,(R Z6949 u28 28),Z2905,Z2905⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z4324,(R (R Z7752 u28 28) u52 52),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R u57 Z1248 57),Z5038,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2318,Z5835,Z2318,Z2318⟩,⟨Z3328,Z7101,Z3328,Z3328⟩⟩,⟨⟨Z551,Z4506,Z551,Z551⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5181 u84 84),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨Z2495,Z6724,Z2495,Z2495⟩,⟨Z3575,Z7275,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z749 71),(R Z4748 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1814,(R Z5522 u106 106),Z1814,Z1814⟩,⟨Z2695,Z6833,Z2695,Z2695⟩,⟨Z3783,(R Z7446 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4050 u84 84),Z7635,(R u65 Z65 65)⟩,⟨(R u22 Z1077 22),(R Z4917 u84 84),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2047,Z5684,Z2047,Z2047⟩,⟨(R u57 Z2935 57),(R Z6990 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4374,(R Z7810 u52 52),(R u7 Z335 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5098 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u62 Z2354 62),Z5866,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3388,Z7153,Z3388,Z3388⟩⟩,⟨⟨Z629,Z4622,Z629,Z629⟩,⟨(R (R Z1658 u94 94) u128 128),Z5436,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),(R Z6746 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,Z7304,Z3642,Z3642⟩⟩,⟨⟨Z788,(R Z4801 u76 76),Z788,Z788⟩,⟨(R u108 Z1853 108),Z5561,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2740 u54 54),Z6866,(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3825,(R Z7477 u52 52),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z141,Z4100,(R Z7676 u52 52),Z141⟩,⟨(R u7 Z1139 7),Z4972,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2102 57),Z5705,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7040,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4422,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1424 90),(R Z5120 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2423 u43 43),(R Z6343 u52 52),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3445,Z7199,Z3445,Z3445⟩⟩,⟨⟨Z676,Z4660,Z676,Z676⟩,⟨(R u65 Z1703 65),(R Z5469 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2599,Z6773,Z2599,Z2599⟩,⟨Z3689,(R Z7351 u52 52),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z853 65),(R Z4823 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1876 38),Z5584,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u126 Z2800 126),(R Z6891 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3861,Z7516,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3935 u106 106),Z7573,(R u1 Z17 1)⟩,⟨Z943,(R (R Z4862 u76 76) u106 106),Z943,Z943⟩,⟨Z1977,Z5629,Z1977,Z1977⟩,⟨(R u127 Z2862 127),Z6921,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4167 u84 84),(R Z7721 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1200,Z4999,Z1200,Z1200⟩,⟨(R u107 Z2233 107),Z5817,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u62 (R Z3194 u54 54) 62) u64 64),Z7074,(R (R u62 (R Z3194 u54 54) 62) u64 64),(R (R u62 (R Z3194 u54 54) 62) u64 64)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4484,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u62 (R u22 Z1515 22) 62),(R Z5165 u84 84),(R u62 (R u22 Z1515 22) 62),(R u62 (R u22 Z1515 22) 62)⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z6561 u28 28) u52 52),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3517,(R Z7249 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z714 7),Z4724,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5503,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2646,Z6811,Z2646,Z2646⟩,⟨Z3758,(R Z7421 u52 52),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4012 u76 76) u106 106),Z7609,(R u65 Z34 65)⟩,⟨(R u22 Z1025 22),(R Z4892 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u71 Z2018 71),Z5650,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2911,Z6960,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z315 7),Z4340,(R (R Z7757 u28 28) u52 52),(R u7 Z315 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5045,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2323,Z5841,Z2323,Z2323⟩,⟨Z3339,Z7112,Z3339,Z3339⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4562 u106 106),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u95 Z1600 95),(R Z5190 u84 84),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u57 Z2509 57),Z6731,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,(R Z7281 u52 52),Z3593,Z3593⟩⟩,⟨⟨Z764,(R (R Z4755 u76 76) u84 84),Z764,Z764⟩,⟨Z1825,Z5527,Z1825,Z1825⟩,⟨Z2703,(R Z6841 u28 28),Z2703,Z2703⟩,⟨Z3789,(R (R Z7451 u28 28) u52 52),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4066,(R Z7644 u28 28),(R u65 Z69 65)⟩,⟨(R u22 Z1082 22),Z4953,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2064,Z5689,Z2064,Z2064⟩,⟨(R u57 Z2940 57),(R (R Z6999 u28 28) u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4390,Z7820,(R u7 Z339 7)⟩,⟨Z1361,(R Z5103 u84 84),Z1361,Z1361⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6023 u52 52),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3415,(R Z7165 u52 52),Z3415,Z3415⟩⟩,⟨⟨Z644,Z4631,Z644,Z644⟩,⟨(R u1 Z1668 1),Z5440,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2556,(R Z6754 u28 28),Z2556,Z2556⟩,⟨Z3649,(R Z7310 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R (R Z806 u72 72) u76 76),(R Z4807 u76 76),(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨Z1857,Z5566,Z1857,Z1857⟩,⟨Z2748,(R Z6872 u52 52),Z2748,Z2748⟩,⟨Z3829,(R Z7488 u52 52),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z160,Z4112,(R Z7690 u28 28),Z160⟩,⟨(R u71 Z1158 71),Z4976,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5764 u106 106),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3020 57),Z7046,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4442,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,(R Z5124 u84 84),Z1447,Z1447⟩,⟨(R u127 Z2430 127),Z6427,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3455,(R Z7205 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z682,Z4674,Z682,Z682⟩,⟨(R u38 Z1718 38),Z5482,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R Z2608 u122 122),Z6782,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3708,(R Z7375 u52 52),Z3708,Z3708⟩⟩,⟨⟨Z864,(R Z4830 u76 76),Z864,Z864⟩,⟨Z1914,Z5592,Z1914,Z1914⟩,⟨Z2825,Z6896,Z2825,Z2825⟩,⟨Z3866,(R Z7524 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3974 u76 76),Z7582,(R u65 Z21 65)⟩,⟨(R Z967 u84 84),(R Z4876 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1987 7),Z5634,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2869 127),Z6926,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4178 u84 84),(R Z7741 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1217,(R Z5015 u106 106),Z1217,Z1217⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5821,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z7079,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z514,Z4490,Z514,Z514⟩,⟨(R u95 Z1581 95),(R Z5170 u84 84),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6713,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3527,(R (R Z7255 u28 28) u52 52),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z733 71),(R Z4738 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1787 u43 43),(R Z5511 u106 106),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2658,(R Z6816 u52 52),Z2658,Z2658⟩,⟨Z3762,Z7428,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4024 u76 76),Z7615,(R u1 Z38 1)⟩,⟨Z1041,(R Z4901 u76 76),Z1041,Z1041⟩,⟨(R u71 Z2023 71),(R Z5667 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2920,(R Z6972 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z326 71),Z4350,(R Z7762 u28 28),(R u71 Z326 71)⟩,⟨(R u121 Z1280 121),Z5052,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2336,Z5848,Z2336,Z2336⟩,⟨Z3353,(R Z7126 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z609,(R Z4570 u106 106),Z609,Z609⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5423,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u57 Z2521 57),Z6735,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3613,(R Z7290 u52 52),Z3613,Z3613⟩⟩,⟨⟨Z774,(R (R Z4761 u76 76) u84 84),Z774,Z774⟩,⟨Z1845,(R Z5543 u106 106),Z1845,Z1845⟩,⟨Z2713,(R (R Z6846 u28 28) u52 52),Z2713,Z2713⟩,⟨Z3805,Z7463,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4076,(R (R Z7650 u28 28) u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u22 Z1093 22),Z4961,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R (R Z2080 u72 72) u102 102),Z5694,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u57 Z2944 57),(R Z7014 u52 52),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4400,(R Z7830 u52 52),(R u7 Z343 7)⟩,⟨Z1369,(R Z5109 u84 84),Z1369,Z1369⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6245,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3425,Z7176,Z3425,Z3425⟩⟩,⟨⟨Z650,Z4640,Z650,Z650⟩,⟨(R u1 Z1675 1),Z5448,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2585 u54 54),Z6759,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3658,(R Z7322 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u1 Z814 1),(R Z4813 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 Z1861 108),Z5570,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2758,(R Z6881 u52 52),Z2758,Z2758⟩,⟨Z3833,Z7494,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z164,(R Z4136 u84 84),(R (R Z7695 u28 28) u52 52),Z164⟩,⟨(R u71 Z1167 71),Z4984,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2157 u44 44),(R Z5769 u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7051 u52 52),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4450,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u31 31),(R Z5131 u84 84),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u107 Z2434 107),Z6469,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3471,Z7219,Z3471,Z3471⟩⟩,⟨⟨Z689,Z4686,Z689,Z689⟩,⟨Z1726,Z5488,Z1726,Z1726⟩,⟨Z2613,Z6787,Z2613,Z2613⟩,⟨Z3715,Z7398,Z3715,Z3715⟩⟩,⟨⟨(R u90 Z899 90),(R Z4834 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1922 u102 102),Z5596,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2831,Z6901,Z2831,Z2831⟩,⟨Z3875,Z7539,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,Z7549,(R u1 Z6 1)⟩,⟨Z922,(R Z4843 u76 76),Z922,Z922⟩,⟨(R u38 Z1933 38),(R Z5613 u106 106),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2851 u63 63),Z6910,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4150 u84 84) u106 106),Z7712,(R (R Z190 u72 72) u84 84)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z4989,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5776 u106 106),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),Z7060,(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z453,Z4462,Z453,Z453⟩,⟨(R u95 Z1484 95),(R Z5136 u84 84),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u107 Z2440 107),Z6513,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3505,(R Z7225 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R Z701 u94 94),Z4700,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1741,Z5494,Z1741,Z1741⟩,⟨(R Z2634 u52 52),Z6795,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3739,Z7412,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3994 u76 76),(R Z7591 u28 28),(R u65 Z27 65)⟩,⟨Z976,(R Z4883 u76 76),Z976,Z976⟩,⟨(R u7 Z1996 7),Z5640,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6940,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4316,(R Z7748 u28 28),(R (R Z294 u72 72) u86 86)⟩,⟨(R (R Z1233 u72 72) u84 84),Z5034,(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨Z2310,Z5830,Z2310,Z2310⟩,⟨Z3322,(R Z7097 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z540 u76 76),Z4498,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z5178 u84 84),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨Z2489,Z6720,Z2489,Z2489⟩,⟨Z3547,Z7269,Z3547,Z3547⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4745 u76 76),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u107 Z1796 107),Z5517,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2665 u123 123),(R Z6829 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3778,Z7439,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4038 u76 76),Z7624,(R u65 Z62 65)⟩,⟨(R Z1073 u86 86),(R Z4913 u84 84),(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨(R u38 Z2042 38),Z5681,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R Z2929 u128 128),Z6984,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4360,Z7803,(R u71 Z331 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5095 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2347 u125 125),Z5860,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3384,Z7147,Z3384,Z3384⟩⟩,⟨⟨Z625,(R Z4580 u106 106),Z625,Z625⟩,⟨(R u95 Z1638 95),Z5429,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u121 Z2541 121),Z6742,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3618,Z7299,Z3618,Z3618⟩⟩,⟨⟨Z780,(R (R Z4766 u76 76) u84 84),Z780,Z780⟩,⟨Z1850,(R Z5549 u106 106),Z1850,Z1850⟩,⟨(R Z2718 u84 84),Z6860,(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3821,(R Z7472 u52 52),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4094,Z7668,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1129,Z4967,Z1129,Z1129⟩,⟨(R u57 Z2091 57),Z5700,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2961 121),Z7024,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4412,(R Z7848 u52 52),(R u1 Z398 1)⟩,⟨(R u95 Z1379 95),(R Z5115 u84 84),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2401,(R Z6311 u28 28),Z2401,Z2401⟩,⟨Z3439,Z7194,Z3439,Z3439⟩⟩,⟨⟨Z657,Z4654,Z657,Z657⟩,⟨(R u65 Z1698 65),(R Z5466 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2592,Z6765,Z2592,Z2592⟩,⟨Z3675,Z7337,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z847 65),(R Z4820 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,Z5579,Z1871,Z1871⟩,⟨(R Z2769 u125 125),Z6888,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3858,(R Z7510 u52 52),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3914,Z7567,(R u1 Z14 1)⟩,⟨Z938,(R Z4847 u76 76),Z938,Z938⟩,⟨(R (R u38 Z1948 38) u54 54),Z5626,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u127 Z2856 127),Z6918,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4162 u84 84),Z7717,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u22 Z1193 22),Z4996,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5783 u106 106),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u62 Z3182 62),Z7070,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z462,(R Z4475 u106 106),Z462,Z462⟩,⟨(R u62 Z1504 62),(R (R Z5153 u84 84) u106 106),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2454,(R Z6547 u28 28),Z2454,Z2454⟩,⟨Z3510,Z7241,Z3510,Z3510⟩⟩,⟨⟨Z705,Z4714,Z705,Z705⟩,⟨(R Z1761 u102 102),Z5499,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2642,Z6806,Z2642,Z2642⟩,⟨Z3754,Z7417,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4002 u76 76),(R Z7596 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4887 u76 76),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u71 Z2012 71),Z5645,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2907,Z6953,Z2907,Z2907⟩⟩,⟨⟨(R u7 Z304 7),(R Z4330 u106 106),(R Z7753 u28 28),(R u7 Z304 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5039,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2319,Z5838,Z2319,Z2319⟩,⟨Z3333,Z7102,Z3333,Z3333⟩⟩,⟨⟨Z557,Z4508,Z557,Z557⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z5185 u84 84),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u108 Z2498 108),Z6725,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3579,(R Z7276 u52 52),Z3579,Z3579⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4749 u76 76),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1818,Z5524,Z1818,Z1818⟩,⟨Z2697,Z6834,Z2697,Z2697⟩,⟨Z3784,(R Z7447 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4052 u84 84),Z7637,(R u65 Z66 65)⟩,⟨(R u22 Z1078 22),(R Z4918 u84 84),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2050,Z5685,Z2050,Z2050⟩,⟨(R u57 Z2936 57),(R Z6993 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4376,(R Z7815 u52 52),(R u7 Z336 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5099 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z5869,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3390,Z7155,Z3390,Z3390⟩⟩,⟨⟨Z631,Z4624,Z631,Z631⟩,⟨Z1659,Z5437,Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z6747,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,(R Z7305 u52 52),Z3644,Z3644⟩⟩,⟨⟨Z794,(R (R Z4803 u76 76) u106 106),Z794,Z794⟩,⟨Z1854,Z5562,Z1854,Z1854⟩,⟨(R Z2741 u54 54),(R Z6867 u52 52),(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3826,Z7478,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z155,Z4102,Z7677,Z155⟩,⟨(R u7 Z1141 7),Z4973,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2105 u43 43),(R Z5761 u106 106),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7042,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4430 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1427,(R Z5121 u84 84),Z1427,Z1427⟩,⟨(R (R Z2426 u43 43) u63 63),Z6405,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3446,(R Z7200 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z677,Z4662,Z677,Z677⟩,⟨(R u65 Z1704 65),(R Z5470 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2602,(R Z6777 u52 52),Z2602,Z2602⟩,⟨Z3696,(R Z7356 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z854 65),(R Z4824 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1877 38),(R Z5588 u106 106),(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u126 Z2803 126),Z6893,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3862,Z7517,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3947,(R Z7576 u52 52),(R u1 Z18 1)⟩,⟨Z958,(R (R Z4864 u76 76) u106 106),Z958,Z958⟩,⟨(R u7 Z1981 7),Z5630,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2865 127),(R Z6922 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4171 u84 84),Z7722,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1201,Z5000,Z1201,Z1201⟩,⟨(R (R u107 Z2241 107) u123 123),Z5818,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R u126 Z3207 126),Z7075,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z493,Z4486,Z493,Z493⟩,⟨(R u62 Z1516 62),(R Z5166 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6609,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3519,(R Z7250 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4733 u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,Z5504,Z1765,Z1765⟩,⟨Z2649,Z6812,Z2649,Z2649⟩,⟨Z3759,Z7423,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z35,(R Z4018 u76 76),(R Z7610 u52 52),Z35⟩,⟨(R u22 Z1028 22),(R Z4896 u76 76),(R u22 Z1028 22),(R u22 Z1028 22)⟩,⟨(R u71 Z2019 71),(R Z5664 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2914,(R Z6961 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z317 7),Z4342,(R Z7758 u28 28),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),Z5048,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2325,Z5844,Z2325,Z2325⟩,⟨Z3341,Z7120,Z3341,Z3341⟩⟩,⟨⟨Z599,(R Z4563 u106 106),Z599,Z599⟩,⟨Z1606,Z5418,Z1606,Z1606⟩,⟨(R u57 Z2512 57),Z6732,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,Z7282,Z3594,Z3594⟩⟩,⟨⟨Z765,(R (R Z4756 u76 76) u84 84),Z765,Z765⟩,⟨Z1831,Z5528,Z1831,Z1831⟩,⟨Z2704,(R Z6842 u28 28),Z2704,Z2704⟩,⟨Z3792,(R Z7452 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4068,(R Z7646 u28 28),(R u65 Z70 65)⟩,⟨(R u22 Z1084 22),(R Z4956 u106 106),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2073,Z5690,Z2073,Z2073⟩,⟨(R u57 Z2941 57),Z7009,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4392,(R Z7821 u52 52),(R u7 Z340 7)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5105 u84 84) u106 106),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u62 Z2364 62),Z6077,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3417,(R Z7170 u52 52),Z3417,Z3417⟩⟩,⟨⟨Z646,Z4634,Z646,Z646⟩,⟨(R u1 Z1669 1),Z5441,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2560,Z6756,Z2560,Z2560⟩,⟨Z3651,Z7314,Z3651,Z3651⟩⟩,⟨⟨(R (R Z809 u72 72) u76 76),(R Z4809 u76 76),(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,⟨(R u108 Z1858 108),Z5567,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2749,Z6873,Z2749,Z2749⟩,⟨Z3830,Z7489,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z161,Z4114,(R Z7691 u28 28),Z161⟩,⟨(R u71 Z1161 71),Z4977,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),(R Z5765 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3022 57),Z7047,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4444,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1453,(R Z5125 u84 84),Z1453,Z1453⟩,⟨Z2431,Z6431,Z2431,Z2431⟩,⟨Z3458,Z7208,Z3458,Z3458⟩⟩,⟨⟨Z683,Z4675,Z683,Z683⟩,⟨Z1720,Z5484,Z1720,Z1720⟩,⟨(R Z2610 u122 122),(R Z6783 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3710,Z7383,Z3710,Z3710⟩⟩,⟨⟨Z868,(R Z4831 u76 76),Z868,Z868⟩,⟨(R Z1919 u102 102),Z5593,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2826,Z6898,Z2826,Z2826⟩,⟨Z3868,(R Z7525 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3976 u76 76),(R Z7586 u52 52),(R u65 Z22 65)⟩,⟨(R Z968 u84 84),(R Z4877 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1990 7),Z5635,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2874,Z6933,Z2874,Z2874⟩⟩,⟨⟨Z247,(R Z4180 u84 84),(R Z7742 u28 28),Z247⟩,⟨(R (R (R Z1229 u72 72) u84 84) u86 86),(R Z5018 u106 106),(R (R (R Z1229 u72 72) u84 84) u86 86),(R (R (R Z1229 u72 72) u84 84) u86 86)⟩,⟨(R u108 Z2285 108),Z5824,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3317,(R Z7080 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R Z515 u43 43),Z4491,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u95 Z1582 95),(R Z5172 u84 84),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u108 Z2481 108),Z6715,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3528,(R Z7256 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z736 71),(R Z4739 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1788,Z5513,Z1788,Z1788⟩,⟨(R Z2660 u123 123),Z6818,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3763,(R Z7434 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4026 u76 76),(R Z7616 u52 52),(R u1 Z39 1)⟩,⟨Z1049,(R Z4906 u84 84),Z1049,Z1049⟩,⟨Z2030,(R Z5668 u106 106),Z2030,Z2030⟩,⟨Z2923,Z6974,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z327 71),Z4352,Z7797,(R u71 Z327 71)⟩,⟨(R u90 Z1316 90),Z5054,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2342 u125 125),Z5850,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3355,(R Z7131 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z615,(R Z4571 u106 106),Z615,Z615⟩,⟨(R (R Z1630 u31 31) u64 64),Z5424,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R u57 Z2522 57),Z6737,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3614,Z7294,Z3614,Z3614⟩⟩,⟨⟨Z775,(R (R Z4762 u76 76) u84 84),Z775,Z775⟩,⟨(R u108 Z1846 108),(R Z5544 u106 106),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2714 u84 84),(R Z6847 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3806,Z7465,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4082 u106 106),Z7660,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u22 Z1098 22) u54 54),Z4962,(R (R u22 Z1098 22) u54 54),(R (R u22 Z1098 22) u54 54)⟩,⟨(R Z2081 u72 72),Z5695,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u57 Z2945 57),Z7016,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4403,Z7834,(R u7 Z344 7)⟩,⟨(R u95 Z1372 95),(R Z5110 u84 84),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u126 Z2377 126),(R Z6255 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,Z7182,Z3427,Z3427⟩⟩,⟨⟨Z651,Z4642,Z651,Z651⟩,⟨(R u65 Z1689 65),Z5450,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6761,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3663,Z7326,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z823 1),(R Z4814 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z1862 108),Z5574,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2761,Z6884,Z2761,Z2761⟩,⟨Z3835,Z7495,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z165,(R Z4138 u84 84),Z7705,Z165⟩,⟨(R u95 (R u71 Z1169 71) 95),Z4985,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R Z2159 u44 44),(R Z5770 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7053,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z436,Z4451,Z436,Z436⟩,⟨(R Z1470 u31 31),(R Z5132 u84 84),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u127 Z2435 127),Z6471,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3472,Z7220,Z3472,Z3472⟩⟩,⟨⟨Z691,Z4688,Z691,Z691⟩,⟨(R u38 Z1729 38),Z5489,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2629,Z6788,Z2629,Z2629⟩,⟨Z3733,Z7399,Z3733,Z3733⟩⟩,⟨⟨(R u90 Z910 90),(R Z4835 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1923,(R Z5609 u106 106),Z1923,Z1923⟩,⟨Z2832,Z6903,Z2832,Z2832⟩,⟨Z3876,Z7541,Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3895 u76 76),(R Z7550 u52 52),(R u1 Z7 1)⟩,⟨Z924,(R Z4844 u76 76),Z924,Z924⟩,⟨(R u38 Z1935 38),(R Z5614 u106 106),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2852,Z6911,Z2852,Z2852⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4152 u84 84) u106 106),Z7713,(R (R Z191 u76 76) u84 84)⟩,⟨Z1182,(R Z4992 u106 106),Z1182,Z1182⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5777 u106 106),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7061,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z455,Z4464,Z455,Z455⟩,⟨(R u95 Z1485 95),(R (R Z5149 u84 84) u106 106),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u127 Z2441 127),(R Z6525 u52 52),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3506,Z7227,Z3506,Z3506⟩⟩,⟨⟨(R Z702 u94 94),Z4702,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1754,Z5495,Z1754,Z1754⟩,⟨(R Z2635 u52 52),(R Z6796 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3741,(R Z7413 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3996 u76 76),(R Z7592 u28 28),(R u65 Z28 65)⟩,⟨Z982,(R Z4884 u76 76),Z982,Z982⟩,⟨(R u7 Z1997 7),Z5641,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6947,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4318,(R Z7749 u28 28),(R (R Z295 u72 72) u102 102)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u86 86),Z5036,(R (R (R Z1234 u72 72) u84 84) u86 86),(R (R (R Z1234 u72 72) u84 84) u86 86)⟩,⟨Z2313,Z5832,Z2313,Z2313⟩,⟨Z3323,Z7099,Z3323,Z3323⟩⟩,⟨⟨Z547,Z4500,Z547,Z547⟩,⟨(R u95 Z1591 95),(R Z5179 u84 84),(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R u108 Z2491 108),(R Z6721 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3572,(R Z7270 u52 52),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z746 71),(R Z4746 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1799 107),Z5518,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2693,Z6831,Z2693,Z2693⟩,⟨Z3780,(R Z7442 u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4042 u76 76),(R Z7625 u52 52),(R u65 Z63 65)⟩,⟨(R Z1074 u86 86),(R Z4914 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u38 Z2044 38),Z5682,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z2930 u128 128),Z6986,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4362,(R Z7806 u52 52),(R u71 Z332 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5096 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2348,Z5863,Z2348,Z2348⟩,⟨Z3385,Z7149,Z3385,Z3385⟩⟩,⟨⟨Z626,(R Z4582 u106 106),Z626,Z626⟩,⟨(R u95 Z1640 95),(R Z5433 u106 106),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u121 Z2542 121),Z6743,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,Z7300,Z3619,Z3619⟩⟩,⟨⟨Z783,(R Z4799 u76 76),Z783,Z783⟩,⟨Z1851,Z5559,Z1851,Z1851⟩,⟨Z2719,(R Z6861 u52 52),Z2719,Z2719⟩,⟨Z3823,Z7474,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4096,Z7673,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),(R Z4969 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2093 57),Z5702,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2962 121),(R Z7025 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4414,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1391 u123 123),(R (R Z5117 u84 84) u106 106),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2403,Z6329,Z2403,Z2403⟩,⟨Z3441,Z7195,Z3441,Z3441⟩⟩,⟨⟨Z663,Z4655,Z663,Z663⟩,⟨(R u65 Z1700 65),(R Z5467 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2596,Z6767,Z2596,Z2596⟩,⟨Z3677,Z7338,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z849 65),(R Z4821 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1873 38),Z5581,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2770 u125 125),Z6889,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3859,(R Z7512 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3918,(R Z7568 u28 28),(R u1 Z15 1)⟩,⟨Z940,(R (R Z4860 u76 76) u106 106),Z940,Z940⟩,⟨(R (R u38 Z1949 38) u54 54),Z5627,(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,⟨(R u127 Z2859 127),Z6919,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4164 u84 84),Z7718,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u22 Z1195 22),Z4997,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5784 u106 106),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u62 Z3183 62),Z7071,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4476 u106 106),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 (R u22 Z1509 22) 62),(R (R Z5154 u84 84) u106 106),(R u62 (R u22 Z1509 22) 62),(R u62 (R u22 Z1509 22) 62)⟩,⟨Z2463,(R Z6549 u28 28),Z2463,Z2463⟩,⟨Z3512,Z7242,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z707 7),Z4716,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1762 u106 106),Z5500,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2643,(R Z6808 u28 28),Z2643,Z2643⟩,⟨Z3756,Z7418,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4004 u76 76),Z7605,(R u65 Z32 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4889 u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2013 71),Z5647,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2908,(R Z6957 u52 52),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z305 7),(R Z4332 u106 106),(R Z7754 u28 28),(R u7 Z305 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5040,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2320,Z5839,Z2320,Z2320⟩,⟨Z3335,Z7104,Z3335,Z3335⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4558 u106 106),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5187 u84 84),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R Z2504 u128 128),Z6726,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3589,Z7278,Z3589,Z3589⟩⟩,⟨⟨Z758,(R (R Z4753 u76 76) u84 84),Z758,Z758⟩,⟨Z1819,Z5525,Z1819,Z1819⟩,⟨Z2698,(R Z6837 u52 52),Z2698,Z2698⟩,⟨Z3786,(R Z7448 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4062,(R Z7641 u52 52),(R u65 Z67 65)⟩,⟨(R u22 Z1079 22),(R Z4919 u84 84),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2055,Z5687,Z2055,Z2055⟩,⟨(R u57 Z2938 57),(R Z6995 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4382 u106 106),(R Z7817 u52 52),(R u7 Z337 7)⟩,⟨Z1341,(R Z5100 u84 84),Z1341,Z1341⟩,⟨(R u62 Z2358 62),Z5957,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3412,(R Z7156 u52 52),Z3412,Z3412⟩⟩,⟨⟨Z632,Z4628,Z632,Z632⟩,⟨(R u1 Z1663 1),Z5438,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),Z6751,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3645,Z7308,Z3645,Z3645⟩⟩,⟨⟨Z800,(R Z4805 u76 76),Z800,Z800⟩,⟨(R u108 Z1855 108),Z5563,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2743 u54 54),Z6868,(R Z2743 u54 54),(R Z2743 u54 54)⟩,⟨Z3827,(R Z7481 u52 52),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z156,Z4103,(R Z7680 u52 52),Z156⟩,⟨(R u7 Z1145 7),Z4974,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5762 u106 106),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7043 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4432 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u90 Z1433 90),(R Z5122 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6419,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3452,Z7203,Z3452,Z3452⟩⟩,⟨⟨Z679,Z4666,Z679,Z679⟩,⟨Z1706,(R Z5471 u106 106),Z1706,Z1706⟩,⟨Z2605,Z6779,Z2605,Z2605⟩,⟨Z3699,(R Z7357 u28 28),Z3699,Z3699⟩⟩,⟨⟨(R u65 Z856 65),(R Z4826 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1879 38),Z5590,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u126 Z2809 126),Z6894,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3863,(R Z7520 u52 52),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3955,(R Z7578 u28 28),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R (R Z4865 u76 76) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1984 7),Z5632,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2866 127),Z6924,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4174 u84 84),(R Z7725 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1202,(R Z5013 u106 106),Z1202,Z1202⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5819,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7076,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z496,Z4488,Z496,Z496⟩,⟨(R u62 (R u22 Z1520 22) 62),(R Z5168 u84 84),(R u62 (R u22 Z1520 22) 62),(R u62 (R u22 Z1520 22) 62)⟩,⟨(R Z2478 u64 64),Z6611,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3522,(R Z7251 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z720 7),(R Z4736 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1766,Z5506,Z1766,Z1766⟩,⟨Z2651,Z6813,Z2651,Z2651⟩,⟨Z3760,(R Z7424 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4020 u76 76),Z7612,(R u1 Z36 1)⟩,⟨(R u22 Z1032 22),(R Z4898 u76 76),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u71 Z2021 71),(R Z5665 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2916,Z6965,Z2916,Z2916⟩⟩,⟨⟨(R u71 Z324 71),Z4344,(R Z7760 u28 28),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),Z5049,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2332,Z5845,Z2332,Z2332⟩,⟨Z3351,Z7121,Z3351,Z3351⟩⟩,⟨⟨Z602,(R Z4564 u106 106),Z602,Z602⟩,⟨Z1620,Z5419,Z1620,Z1620⟩,⟨(R u57 Z2515 57),Z6733,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3595,Z7284,Z3595,Z3595⟩⟩,⟨⟨Z770,(R (R (R Z4758 u76 76) u84 84) u106 106),Z770,Z770⟩,⟨(R (R Z1839 u44 44) u52 52),Z5529,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2706,(R Z6843 u28 28),Z2706,Z2706⟩,⟨Z3801,Z7461,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4072,(R Z7647 u28 28),(R u65 Z71 65)⟩,⟨(R u22 Z1087 22),Z4958,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R (R Z2078 u72 72) u102 102),Z5691,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u57 Z2942 57),Z7010,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4394,Z7824,(R u7 Z341 7)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5107 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6079,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3422,Z7173,Z3422,Z3422⟩⟩,⟨⟨Z647,Z4636,Z647,Z647⟩,⟨(R u1 Z1672 1),(R Z5444 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6757,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3653,Z7320,Z3653,Z3653⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z4810 u76 76),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u108 Z1859 108),Z5568,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2755,Z6875,Z2755,Z2755⟩,⟨Z3831,Z7490,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z162,Z4116,(R Z7692 u28 28),Z162⟩,⟨(R u95 (R u71 Z1163 71) 95),Z4979,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u121 Z2128 121),(R Z5766 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),Z7048,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4446,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1455,(R (R Z5128 u84 84) u106 106),Z1455,Z1455⟩,⟨(R u107 Z2432 107),(R Z6443 u52 52),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3469,Z7209,Z3469,Z3469⟩⟩,⟨⟨Z685,Z4680,Z685,Z685⟩,⟨(R u38 Z1723 38),Z5485,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2611 u122 122),Z6785,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3712,(R Z7386 u52 52),Z3712,Z3712⟩⟩,⟨⟨(R u22 Z877 22),(R Z4832 u76 76),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R Z1920 u102 102),Z5594,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2828,(R Z6899 u52 52),Z2828,Z2828⟩,⟨Z3873,(R Z7526 u28 28),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3978 u76 76) u84 84),Z7587,(R u65 Z23 65)⟩,⟨Z969,(R Z4879 u76 76),Z969,Z969⟩,⟨(R u7 Z1992 7),Z5636,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2878,Z6934,Z2878,Z2878⟩⟩,⟨⟨(R u38 (R u22 Z263 22) 38),(R Z4182 u84 84),(R Z7743 u28 28),(R u38 (R u22 Z263 22) 38)⟩,⟨(R (R Z1230 u84 84) u86 86),(R Z5019 u106 106),(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨(R u108 (R (R Z2294 u76 76) u106 106) 108),Z5825,(R u108 (R (R Z2294 u76 76) u106 106) 108),(R u108 (R (R Z2294 u76 76) u106 106) 108)⟩,⟨Z3318,Z7088,Z3318,Z3318⟩⟩,⟨⟨(R Z518 u43 43),Z4492,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z5174 u84 84),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2482,Z6716,Z2482,Z2482⟩,⟨Z3531,Z7265,Z3531,Z3531⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z4741 u76 76) u106 106),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R Z1790 u43 43),Z5514,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2661 u123 123),(R Z6819 u28 28),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3764,Z7436,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4030 u76 76),Z7618,(R u1 Z40 1)⟩,⟨Z1067,(R Z4907 u84 84),Z1067,Z1067⟩,⟨(R u38 Z2031 38),(R Z5669 u106 106),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R Z2925 u128 128),Z6976,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4354,Z7798,(R u71 Z328 71)⟩,⟨(R u90 Z1317 90),(R Z5088 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2344 u125 125),Z5854,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3357,(R Z7132 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z618,(R Z4574 u106 106),Z618,Z618⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5425,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u57 Z2524 57),(R Z6738 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3615,Z7295,Z3615,Z3615⟩⟩,⟨⟨Z776,(R (R Z4763 u76 76) u84 84),Z776,Z776⟩,⟨Z1847,(R Z5545 u106 106),Z1847,Z1847⟩,⟨(R Z2715 u84 84),Z6856,(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3808,(R Z7466 u52 52),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4084 u106 106),Z7661,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u22 Z1100 22) u54 54),Z4963,(R (R u22 Z1100 22) u54 54),(R (R u22 Z1100 22) u54 54)⟩,⟨(R (R Z2082 u72 72) u102 102),Z5696,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u57 Z2946 57),Z7017,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z387,Z4404,(R Z7835 u52 52),Z387⟩,⟨(R u95 Z1373 95),(R Z5111 u84 84),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u126 Z2384 126),Z6305,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3428,Z7189,Z3428,Z3428⟩⟩,⟨⟨Z652,Z4644,Z652,Z652⟩,⟨(R u65 Z1692 65),Z5451,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2587,(R Z6762 u52 52),Z2587,Z2587⟩,⟨Z3670,(R Z7330 u52 52),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4816 u76 76) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1863,Z5575,Z1863,Z1863⟩,⟨Z2764,Z6885,Z2764,Z2764⟩,⟨Z3837,(R Z7499 u52 52),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z166,(R Z4140 u84 84),Z7707,Z166⟩,⟨(R u71 Z1171 71),Z4986,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2160 u44 44),(R Z5771 u106 106),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7055,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z440,Z4454,Z440,Z440⟩,⟨(R Z1471 u31 31),(R Z5133 u84 84),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u127 Z2437 127),(R Z6493 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3498,Z7221,Z3498,Z3498⟩⟩,⟨⟨Z693,Z4695,Z693,Z693⟩,⟨(R u38 Z1730 38),Z5490,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2630,Z6790,Z2630,Z2630⟩,⟨Z3735,Z7400,Z3735,Z3735⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z4836 u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u38 Z1925 38),(R Z5610 u106 106),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2848,Z6905,Z2848,Z2848⟩,⟨Z3877,(R Z7544 u52 52),Z3877,Z3877⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37119 ok37119)
