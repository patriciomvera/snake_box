import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s18501 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6493974564656153624584) (lf 155653) (lf 155653)) (node (lf 26941055131661) (lf 7453223280784909303834) (lf 26941055131661) (lf 26941055131661)) (lf 190221820584010) (lf 94567060389932)) (node (node (lf 5167751181) (lf 5903633720499123699724) (lf 5167751181) (lf 5167751181)) (node (lf 12416639157) (lf 909828290805055524) (lf 12416639157) (lf 12416639157)) (lf 2040049) (lf 136355549110384)) (node (node (lf 117110136283283) (lf 6272568606372032331796) (lf 117110136283283) (lf 117110136283283)) (node (lf 14161600707) (lf 7674737351848366751806) (lf 14161600707) (lf 14161600707)) (lf 210015244632126) (lf 1008926169741606984)) (node (node (lf 14966841503) (lf 8781532965983954173972) (lf 14966841503) (lf 14966841503)) (lf 114362968260804) (lf 3473723) (lf 111061009776666))) (node (node (node (lf 1204363) (lf 7010510420318724866056) (lf 1204363) (lf 1204363)) (node (lf 4228259887) (lf 7305793443383040573466) (lf 4228259887) (lf 4228259887)) (lf 105784551419033653416149022) (lf 1053944576715079738)) (node (node (lf 1187975) (lf 7453178237092054122508) (lf 1187975) (lf 1187975)) (node (lf 105015911276699) (lf 8191237165519779430438) (lf 105015911276699) (lf 105015911276699)) (lf 69826572574823) (lf 136351657132086)) (node (node (lf 1237141) (lf 6125039689778361270292) (lf 1237141) (lf 1237141)) (lf 1026932878448541828) (lf 3514795) (lf 1117024662674341964)) (node (node (lf 160531180961796) (lf 8191048005539336503318) (lf 160531180961796) (lf 160531180961796)) (lf 14027448523) (lf 3195211) (lf 5460866824533992112136))) (node (node (node (lf 9463472261) (lf 8781442887394336833544) (lf 9463472261) (lf 9463472261)) (node (lf 1450033) (lf 7231871362397781671968) (lf 1450033) (lf 1450033)) (lf 15101321425) (lf 1008918475777507404)) (node (node (lf 2214731789) (lf 7453232280287582666764) (lf 2214731789) (lf 2214731789)) (node (lf 140200551866551) (lf 8191264189316566958122) (lf 140200551866551) (lf 140200551866551)) (lf 9372026984762366017742) (lf 136355549446256)) (node (node (lf 6107389979) (lf 8191093040436098662420) (lf 6107389979) (lf 6107389979)) (lf 1035941177349128326) (lf 3326223) (lf 139654620758102)) (node (node (lf 11745419427) (lf 7674593214670058078230) (lf 11745419427) (lf 11745419427)) (lf 62128917192781) (lf 3490145) (lf 5534689829625983565832))) (node (node (node (lf 1188959098322862084) (lf 7674755336560062316552) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12148170901) (lf 7453367399271520305184) (lf 12148170901) (lf 12148170901)) (lf 125909316706469) (lf 128652189450326)) (node (node (lf 14027202705) (lf 936849886958714892) (lf 14027202705) (lf 14027202705)) (node (lf 12953575585) (lf 891820490707484740) (lf 12953575585) (lf 12953575585)) (lf 2023635) (lf 1117024661466382394)) (node (node (lf 6375612447) (lf 7453277320681902964756) (lf 6375612447) (lf 6375612447)) (lf 120410416439491) (lf 3211559) (lf 1144050660498456682)) (node (node (lf 1450121) (lf 7305766419586253045782) (lf 1450121) (lf 1450121)) (lf 14295916691) (lf 3187075) (lf 6124994647185017716744)))) (node (node (node (node (lf 548875) (lf 7305631303900850290696) (lf 548875) (lf 548875)) (node (lf 97318390292645) (lf 7674593216869081333786) (lf 97318390292645) (lf 97318390292645)) (lf 122610245001371) (lf 14228553863)) (node (node (lf 7527046280383705464964) (lf 828744804203675660) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16711622837) (lf 7453367401470543560740) (lf 16711622837) (lf 16711622837)) (lf 199018987479114) (lf 7084369473998944649260)) (node (node (lf 117110136283269) (lf 7305586274501646270484) (lf 117110136283269) (lf 117110136283269)) (node (lf 8338874188302428700867) (lf 7453376426261984362564) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 140203773386943) (lf 16644866120)) (node (node (lf 15100813457) (lf 8781541973183208931348) (lf 15100813457) (lf 15100813457)) (lf 114362968211596) (lf 3350935) (lf 111061412429856))) (node (node (node (lf 1597587) (lf 8191102041038283653128) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 8191246166121964421146) (lf 4228243495) (lf 4228243495)) (lf 140202833862815) (lf 136352327852096)) (node (node (lf 1302667) (lf 828750301761896460) (lf 1302667) (lf 1302667)) (node (lf 1532077) (lf 7453277332776530870314) (lf 1532077) (lf 1532077)) (lf 110620845065368920025317422) (lf 136353133527116)) (node (node (lf 12416376969) (lf 7010483405318030360596) (lf 12416376969) (lf 12416376969)) (lf 43435608825923) (lf 3227913) (lf 136354073313370)) (node (node (lf 125906229436579) (lf 7010483406417541988374) (lf 125906229436579) (lf 125906229436579)) (lf 13893198023) (lf 3391821) (lf 6051162634893771505672))) (node (node (node (lf 13221601413) (lf 909828288926007304) (lf 13221601413) (lf 13221601413)) (node (lf 11216124826914795126800) (lf 7453250305681208459296) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 123709957996704) (lf 14228217942)) (node (node (lf 3288473609) (lf 7305676342096147333132) (lf 3288473609) (lf 3288473609)) (node (lf 9371810785588751548590) (lf 909828291610361904) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 9372026984762097385646) (lf 1026926280371077174)) (node (node (lf 981871590588432522) (lf 7231871355800711905300) (lf 981871590588432522) (lf 981871590588432522)) (lf 44535120453701) (lf 3227927) (lf 1144050659424714842)) (node (node (lf 8486322024707295297670) (lf 7453250300183650320406) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 101553901350691461298487312) (lf 3162479) (lf 6124985639985762959368))) (node (node (node (lf 9731907717) (lf 5903624713299868942348) (lf 9731907717) (lf 9731907717)) (node (lf 828761849185206420) (lf 7453376406470775062560) (lf 828761849185206420) (lf 828761849185206420)) (lf 61029808136231) (lf 1035947770123173978)) (node (node (lf 10403094675) (lf 7674701295563557027852) (lf 10403094675) (lf 10403094675)) (node (lf 12953526449) (lf 1071964475802632260) (lf 12953526449) (lf 12953526449)) (lf 1728691) (lf 136353670496320)) (node (node (lf 4228112407) (lf 891813891221798932) (lf 4228112407) (lf 4228112407)) (lf 8043708269824413548682) (lf 3326247) (lf 93467615510536)) (node (node (lf 90067113590792198824411146) (lf 8191237156723686408214) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14295916741) (lf 3383707) (lf 7453160220494521352200)))) (node (node (node (node (lf 1106053) (lf 8781370829800298774536) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 7231916395095520575514) (lf 95119232770189) (lf 95119232770189)) (lf 122060489179290) (lf 116560447496246)) (node (node (lf 253969) (lf 7674521151578461880332) (lf 253969) (lf 253969)) (node (lf 34638576050203) (lf 7453277330577507614758) (lf 34638576050203) (lf 34638576050203)) (lf 131407411765419) (lf 1116998272247398444)) (node (node (lf 10256777031044682629126) (lf 6125012668180596998164) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 125907840311491) (lf 140203706269886) (lf 1080992560946430024)) (node (node (lf 2886000675) (lf 8191291198819703324692) (lf 2886000675) (lf 2886000675)) (lf 6376005711) (lf 3522881) (lf 114360618450986))) (node (node (node (lf 872488965) (lf 7453250292487068925960) (lf 872488965) (lf 872488965)) (node (lf 16040468655) (lf 6125057710773940551712) (lf 16040468655) (lf 16040468655)) (lf 1008928926708908190) (lf 14228217928)) (node (node (lf 1433735) (lf 7453205258689818394636) (lf 1433735) (lf 1433735)) (node (lf 105565599989932) (lf 936849888971980842) (lf 105565599989932) (lf 105565599989932)) (lf 132507192090799) (lf 16644472918)) (node (node (lf 1220745) (lf 7674566191972782178324) (lf 1220745) (lf 1220745)) (lf 56630151028807) (lf 3195149) (lf 131956697890928)) (node (node (lf 15369412773) (lf 8191075027137100775446) (lf 15369412773) (lf 15369412773)) (lf 16040714439) (lf 3391835) (lf 828739306377019400))) (node (node (node (lf 73735) (lf 7231979435594699227144) (lf 73735) (lf 73735)) (node (lf 8855301943827497320592) (lf 882806692772347936) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15369789603) (lf 15302557835)) (node (node (lf 5436219409) (lf 7010555458514021908492) (lf 5436219409) (lf 5436219409)) (node (lf 9371806279240076607646) (lf 7674728336952530599984) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 202317723713584) (lf 1144039661892517942)) (node (node (lf 2214813709) (lf 8781397857995132813332) (lf 2214813709) (lf 2214813709)) (lf 1663051) (lf 3375389) (lf 136354878750822)) (node (node (lf 1450151) (lf 7453277321781414592534) (lf 1450151) (lf 1450151)) (lf 132505178579089) (lf 3309935) (lf 7305577260705321746440))) (node (node (node (lf 221195) (lf 828743704692031500) (lf 221195) (lf 221195)) (node (lf 105015777091735) (lf 8191264183819008819232) (lf 105015777091735) (lf 105015777091735)) (lf 9076870067985174806694) (lf 1035951068658057312)) (node (node (lf 12013723795) (lf 7453376395475658784780) (lf 12013723795) (lf 12013723795)) (node (lf 4765294659) (lf 1071965575314260038) (lf 4765294659) (lf 4765294659)) (lf 17114783975) (lf 1117021363334103104)) (node (node (lf 10805829783) (lf 7305766418486741418004) (lf 10805829783) (lf 10805829783)) (lf 8634058124478159274122) (lf 3309867) (lf 81373255860236)) (node (node (lf 129204361715875) (lf 6051252716781923729434) (lf 129204361715875) (lf 129204361715875)) (lf 52232641372183) (lf 100064618266635) (lf 7231817306008113594376)))) (node (node (node (node (lf 1597573) (lf 7010501413119470108680) (lf 1597573) (lf 1597573)) (node (lf 11611185293) (lf 936849887898239002) (lf 11611185293) (lf 11611185293)) (lf 69825498701915) (lf 1008906381418037302)) (node (node (lf 647199) (lf 828747003226963980) (lf 647199) (lf 647199)) (node (lf 12819325107) (lf 909828290939273254) (lf 12819325107) (lf 12819325107)) (lf 129207784521898) (lf 1117015864433705004)) (node (node (lf 819742003734659206) (lf 7231817312605183361044) (lf 819742003734659206) (lf 819742003734659206)) (lf 125907840311429) (lf 3227907) (lf 125358554316876)) (node (node (lf 15235113123) (lf 7231817313704694988822) (lf 15235113123) (lf 15235113123)) (lf 7449731147) (lf 3260743) (lf 13557497930))) (node (node (node (lf 1409392645) (lf 7231916385199915925512) (lf 1409392645) (lf 1409392645)) (node (lf 12819226791) (lf 7231862355198526914592) (lf 12819226791) (lf 12819226791)) (lf 1843297) (lf 16644104264)) (node (node (lf 1695919) (lf 7674584201973245181964) (lf 1695919) (lf 1695919)) (node (lf 69823350956087) (lf 7674728333653995716650) (lf 69823350956087) (lf 69823350956087)) (lf 140203773485287) (lf 136354475704416)) (node (node (lf 1515681) (lf 7231862348601457147924) (lf 1515681) (lf 1515681)) (lf 56630687883331) (lf 3211535) (lf 136355549708400)) (node (node (lf 56628540203047) (lf 8191093041535610290198) (lf 56628540203047) (lf 56628540203047)) (lf 62127843434569) (lf 3318163) (lf 7453115184498247565320))) (node (node (node (lf 1122439) (lf 8191210127429340741640) (lf 1122439) (lf 1122439)) (node (lf 12148170899) (lf 999900283084193824) (lf 12148170899) (lf 12148170899)) (lf 15772442819) (lf 119855827861590)) (node (node (lf 14026940557) (lf 7674638245168773726220) (lf 14026940557) (lf 14026940557)) (node (lf 1441187619047604256) (lf 891817192172601406) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 132507191877809) (lf 125358554169402)) (node (node (lf 1302559) (lf 7453250299084138692628) (lf 1302559) (lf 1302559)) (lf 129206509478091) (lf 3277089) (lf 1117021365884239974)) (node (node (lf 12416491657) (lf 909828289865531414) (lf 12416491657) (lf 12416491657)) (lf 1080987069898670224) (lf 3457393) (lf 8781316786604770230280))) (node (node (node (lf 1269899) (lf 7453151215494289850380) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651925142) (lf 7453250307880231714852) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 2040039) (lf 136354877988966)) (node (node (lf 1220629) (lf 8781587004781436207116) (lf 1220629) (lf 1220629)) (node (lf 13624713411) (lf 7305793463174249873470) (lf 13624713411) (lf 13624713411)) (lf 2040055) (lf 16644735048)) (node (node (lf 12819095707) (lf 7305793440084505690132) (lf 12819095707) (lf 12819095707)) (lf 114912724082885) (lf 3244337) (lf 122055186694156)) (node (node (lf 8633913990596238000266) (lf 7231844337501482516506) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 2040033) (lf 126452897726475) (lf 8191047997842755108872))))) (node (node (node (node (node (lf 286725) (lf 828750301493461000) (lf 286725) (lf 286725)) (node (lf 24741897609229) (lf 7231871359099246788634) (lf 24741897609229) (lf 24741897609229)) (lf 190221820583962) (lf 94567328825388)) (node (node (lf 81000834017446539126980612) (lf 6051207673089068548108) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515703) (lf 936849888569327652) (lf 1515703) (lf 1515703)) (lf 136355549855972) (lf 139654620864638)) (node (node (lf 12147925125) (lf 6493929535256949604372) (lf 12147925125) (lf 12147925125)) (node (lf 15235342531) (lf 8191246185913173721150) (lf 15235342531) (lf 15235342531)) (lf 210015244501054) (lf 1144034160575987784)) (node (node (lf 1318945) (lf 7453376399873705295892) (lf 1318945) (lf 1318945)) (lf 936861435992506508) (lf 3506491) (lf 122056126218266))) (node (node (node (lf 1335435) (lf 7231871349203642138632) (lf 1335435) (lf 1335435)) (node (lf 7449485359) (lf 7453367395972985421850) (lf 7449485359) (lf 7449485359)) (lf 105785658228184424395685918) (lf 1080966174479351866)) (node (node (lf 1302673) (lf 6051252709085342334988) (lf 1302673) (lf 1302673)) (node (lf 105015911211163) (lf 7674755353052736733222) (lf 105015911211163) (lf 105015911211163)) (lf 62129856897103) (lf 136351925567546)) (node (node (lf 10805764233) (lf 6272613642368306118676) (lf 10805764233) (lf 10805764233)) (lf 1026937276495052932) (lf 3383707) (lf 1144050658485190732)) (node (node (lf 12148056227) (lf 6051252714582900473878) (lf 12148056227) (lf 12148056227)) (lf 14027448519) (lf 3244363) (lf 5534653800828964536328))) (node (node (node (lf 13221568645) (lf 855785093397463048) (lf 13221568645) (lf 13221568645)) (node (lf 62126769446957) (lf 7305658338692754096160) (lf 62126769446957) (lf 62126769446957)) (lf 15101321377) (lf 136353133158476)) (node (node (lf 3288473613) (lf 7674593209172499939340) (lf 3288473613) (lf 3288473613)) (node (lf 140200551833775) (lf 8781559999676346351658) (lf 140200551833775) (lf 140200551833775)) (lf 9372026984762366017710) (lf 139654621200510)) (node (node (lf 32437673615379) (lf 6272640663966070390804) (lf 32437673615379) (lf 32437673615379)) (lf 126457193447558) (lf 3195157) (lf 1117015867520712794)) (node (node (lf 12282290339) (lf 8191102048734865047574) (lf 12282290339) (lf 12282290339)) (lf 62128917192777) (lf 3514795) (lf 5682263782215928414216))) (node (node (node (lf 9740205138888510980100) (lf 8781559980984648679432) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416622741) (lf 7674728328156437577760) (lf 12416622741) (lf 12416622741)) (lf 15369543845) (lf 16644104278)) (node (node (lf 1543675923) (lf 999900281742016524) (lf 1543675923) (lf 1543675923)) (node (lf 106115691389105) (lf 909834889216999492) (lf 106115691389105) (lf 106115691389105)) (lf 2023603) (lf 1144050657277231162)) (node (node (lf 2080595991) (lf 7674638249566820237332) (lf 2080595991) (lf 2080595991)) (lf 129206509461699) (lf 3227943) (lf 1144050660901109872)) (node (node (lf 1515657) (lf 7453340372176197894166) (lf 1515657) (lf 1515657)) (lf 14698569923) (lf 3219847) (lf 6493929528659879837704)))) (node (node (node (node (lf 286739) (lf 7453205256490795139080) (lf 286739) (lf 286739)) (node (lf 11879686315) (lf 828755800259641370) (lf 11879686315) (lf 11879686315)) (lf 120410684874907) (lf 123157383012448)) (node (node (lf 918828891648401546) (lf 7231799293808627335180) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1581241) (lf 7674728330355460833316) (lf 1581241) (lf 1581241)) (lf 199018987479082) (lf 9371765739143089799212)) (node (node (lf 954862087049461892) (lf 7453160227091591118868) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1613893) (lf 8191246189211708604484) (lf 1613893) (lf 1613893)) (lf 140204243271902) (lf 1053968763756265544)) (node (node (lf 1008911880453079184) (lf 7674755343157132083220) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1695823) (lf 3375425) (lf 111061815083046))) (node (node (node (lf 1597603) (lf 8781397851398063046664) (lf 1597603) (lf 1597603)) (node (lf 7449468967) (lf 7674755346455666966554) (lf 7449468967) (lf 7449468967)) (lf 140202699612367) (lf 136352327884864)) (node (node (lf 1433739) (lf 7010483400919983849484) (lf 1433739) (lf 1433739)) (node (lf 1581237) (lf 882806693443436586) (lf 1581237) (lf 1581237)) (lf 110621361578709332299202606) (lf 15302557876)) (node (node (lf 10805747849) (lf 7231844334202947633172) (lf 10805747849) (lf 10805747849)) (lf 47833655337027) (lf 3260681) (lf 125359359688800)) (node (node (lf 12148121765) (lf 7231844335302459260950) (lf 12148121765) (lf 12148121765)) (lf 14966972619) (lf 3178833) (lf 6124949611188743929864))) (node (node (node (lf 13221666949) (lf 936849886690279432) (lf 13221666949) (lf 13221666949)) (node (lf 11216124835161333678096) (lf 7231916398394055458848) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 15504023779) (lf 119860995645530)) (node (node (lf 5435957257) (lf 7453250294686092181516) (lf 5435957257) (lf 5435957257)) (node (lf 9371810785588751548574) (lf 936849889374634032) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 9372022478413690945710) (lf 1116998272918487094)) (node (node (lf 981886983952621706) (lf 7305658332095684329492) (lf 981886983952621706) (lf 981886983952621706)) (lf 40136939708425) (lf 3277079) (lf 136354744500320)) (node (node (lf 11879637157) (lf 7674611229068567592982) (lf 11879637157) (lf 11879637157)) (lf 132505178595533) (lf 3211631) (lf 6493920521460625080328))) (node (node (node (lf 1122437) (lf 6124985642184786214924) (lf 1122437) (lf 1122437)) (node (lf 1499191) (lf 7674737335355692335136) (lf 1499191) (lf 1499191)) (lf 15504007367) (lf 136354072682586)) (node (node (lf 12013707411) (lf 8191210129628363997196) (lf 12013707411) (lf 12013707411)) (node (lf 12953526433) (lf 909835988728627270) (lf 12953526433) (lf 12953526433)) (lf 135255098540210) (lf 1117012567240949824)) (node (node (lf 6375596055) (lf 909828289731313684) (lf 6375596055) (lf 6375596055)) (lf 8634004080183119200394) (lf 3162411) (lf 108860778528776)) (node (node (lf 90068884478223274941366282) (lf 8781532967083465801750) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 117112149942421) (lf 3408255) (lf 7674521149379438624776)))) (node (node (node (node (lf 1138821) (lf 6272631650169745866760) (lf 1138821) (lf 1138821)) (node (lf 11611234445) (lf 7453277323980437848090) (lf 11611234445) (lf 11611234445)) (lf 120410617757850) (lf 100064618528822)) (node (node (lf 385041) (lf 8191029985643268849676) (lf 385041) (lf 385041)) (node (lf 172627486793770) (lf 7674638259462424887334) (lf 172627486793770) (lf 172627486793770)) (lf 130857656139978) (lf 9371810775139363586092)) (node (node (lf 10256777044239291965446) (lf 6493947549655459119124) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 125908377182403) (lf 1148553160883421374) (lf 1144042956669141064)) (node (node (lf 11476967587) (lf 8781587009179482718228) (lf 11476967587) (lf 11476967587)) (lf 7449747535) (lf 3547567) (lf 130853293113386))) (node (node (node (lf 1409359877) (lf 7674611221371986198536) (lf 1409359877) (lf 1409359877)) (node (lf 11745452199) (lf 6272631663363885400096) (lf 11745452199) (lf 11745452199)) (lf 1144037465621479582) (lf 119856096297032)) (node (node (lf 1695879) (lf 7674566187574735667212) (lf 1695879) (lf 1695879)) (node (lf 1564735) (lf 7453340383171314171946) (lf 1564735) (lf 1564735)) (lf 140203907735783) (lf 125358956773466)) (node (node (lf 1515669) (lf 8191075026037589147668) (lf 1515669) (lf 1515669)) (lf 56630687899719) (lf 3244301) (lf 16644866260)) (node (node (lf 15369281669) (lf 7231862349700968775702) (lf 15369281669) (lf 15369281669)) (lf 16040845519) (lf 3473755) (lf 7010393326728413020168))) (node (node (node (lf 188423) (lf 7305766411889671651336) (lf 188423) (lf 188423)) (node (lf 12282405043) (lf 891813892027105312) (lf 12282405043) (lf 12282405043)) (lf 15772475619) (lf 126458065379430)) (node (node (lf 9731940489) (lf 7231916387398939181068) (lf 9731940489) (lf 9731940489)) (node (lf 1581121) (lf 8191237171017337569328) (lf 1581121) (lf 1581121)) (lf 202317723467824) (lf 1144050657008795702)) (node (node (lf 1812111373) (lf 6494019607249497178132) (lf 1812111373) (lf 1812111373)) (lf 58829979623499) (lf 3178785) (lf 136355147186282)) (node (node (lf 1368201) (lf 7674638250666331865110) (lf 1368201) (lf 1368201)) (lf 1080987069898670284) (lf 3342703) (lf 7453151213295266594824))) (node (node (node (lf 352267) (lf 7010429357724455305228) (lf 352267) (lf 352267)) (node (lf 135802505339063) (lf 8781559994178788212768) (lf 135802505339063) (lf 135802505339063)) (lf 16175128805) (lf 1080987064931844192)) (node (node (lf 12013756563) (lf 7674737324360576057356) (lf 12013756563) (lf 12013756563)) (node (lf 5033730115) (lf 936859785516154954) (lf 5033730115) (lf 5033730115)) (lf 17114783927) (lf 1144050657679884352)) (node (node (lf 12819112095) (lf 7453340371076686266388) (lf 12819112095) (lf 12819112095)) (lf 1679437) (lf 3457325) (lf 91268860657676)) (node (node (lf 6862972516324592599178) (lf 6125039693076896153626) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 188022797295686) (lf 112159246352395) (lf 7305604282303086018568)))) (node (node (node (node (lf 1204359) (lf 7674584199774221926408) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 999900282681540634) (lf 1433647) (lf 1433647)) (lf 69825498701911) (lf 136351656796214)) (node (node (lf 647215) (lf 7010456379322219577356) (lf 647215) (lf 647215)) (node (lf 12819325099) (lf 936849888703545382) (lf 12819325099) (lf 12819325099)) (lf 1071985919098699946) (lf 136354744074284)) (node (node (lf 10805764245) (lf 7305604288900155785236) (lf 10805764245) (lf 10805764245)) (lf 125908377182341) (lf 3318163) (lf 136353670594636)) (node (node (lf 8338730055520019054755) (lf 7305604289999667413014) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6375989319) (lf 3293511) (lf 114361960628286))) (node (node (node (lf 4630618117) (lf 7453277314084833198088) (lf 4630618117) (lf 4630618117)) (node (lf 16040452263) (lf 7453223284083444187168) (lf 16040452263) (lf 16040452263)) (lf 53332689952801) (lf 116561923891276)) (node (node (lf 7600842271574581133446) (lf 6494001588452941152268) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 69823216705591) (lf 7453376411968333201450) (lf 69823216705591) (lf 69823216705591)) (lf 131407411994799) (lf 16644866228)) (node (node (lf 828750302433935496) (lf 7305649324896429572116) (lf 828750302433935496) (lf 828750302433935496)) (lf 56630687948871) (lf 3244303) (lf 136354072313942)) (node (node (lf 10846928735012479320070) (lf 828753600967917590) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 62128917192783) (lf 3342687) (lf 7674476113383164837896))) (node (node (node (lf 1237127) (lf 8781505937789120135176) (lf 1237127) (lf 1237127)) (node (lf 12282388643) (lf 7453340377673756033056) (lf 12282388643) (lf 12282388643)) (lf 15772442787) (lf 119856096297046)) (node (node (lf 14026940553) (lf 8191147079233580695564) (lf 14026940553) (lf 14026940553)) (node (lf 175926222913568) (lf 909831590682116158) (lf 175926222913568) (lf 175926222913568)) (lf 16174948529) (lf 136353670447162)) (node (node (lf 2214846491) (lf 828759098391920660) (lf 2214846491) (lf 2214846491)) (lf 120410282221763) (lf 3178789) (lf 1117024664419172454)) (node (node (lf 1515685) (lf 936849887629803542) (lf 1515685) (lf 1515685)) (lf 1080987069898653840) (lf 3482023) (lf 5682272789415183171592))) (node (node (node (lf 1400971) (lf 7674512144379207122956) (lf 1400971) (lf 1400971)) (node (lf 9076626847213796245654) (lf 7453277329477995986980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16712081637) (lf 136354878021734)) (node (node (lf 151734014066692) (lf 5903633724897170210836) (lf 151734014066692) (lf 151734014066692)) (node (lf 14161584323) (lf 7453367415764194721854) (lf 14161584323) (lf 14161584323)) (lf 2039993) (lf 119852807929928)) (node (node (lf 14966579355) (lf 7453367392674450538516) (lf 14966579355) (lf 14966579355)) (lf 114912724082829) (lf 3309873) (lf 108861583835156)) (node (node (lf 8633913991695749628042) (lf 7305631313796454940698) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 16644833492) (lf 837764098019508268) (lf 6051252706886319079432))))) (node (node (node (node (node (lf 155659) (lf 7010483398720960593928) (lf 155659) (lf 155659)) (node (lf 26941055082509) (lf 7305658335394219212826) (lf 26941055082509) (lf 26941055082509)) (lf 190221619118106) (lf 1053936879865249836)) (node (node (lf 774698310208405636) (lf 6124994649384040972300) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12953526453) (lf 7453340379872779288612) (lf 12953526453) (lf 12953526453)) (lf 1925227) (lf 136351522848812)) (node (node (lf 14295408773) (lf 828744804740546580) (lf 14295408773) (lf 14295408773)) (node (lf 14161633475) (lf 7674755366246876266558) (lf 14161633475) (lf 14161633475)) (lf 140204310388959) (lf 136354475016264)) (node (node (lf 6510092321) (lf 7674737328758622568468) (lf 6510092321) (lf 6510092321)) (lf 114362968260748) (lf 3211583) (lf 93469226123296))) (node (node (node (lf 1597579) (lf 7453232278088559411208) (lf 1597579) (lf 1597579)) (node (lf 3154468903) (lf 7453376403172240179226) (lf 3154468903) (lf 3154468903)) (lf 140202833862875) (lf 136351925231674)) (node (node (lf 1433745) (lf 6125039685380314759180) (lf 1433745) (lf 1433745)) (node (lf 1581243) (lf 8781559997477323096102) (lf 1581243) (lf 1581243)) (lf 69826572574799) (lf 136352328220736)) (node (node (lf 12416458903) (lf 6493974571253223391252) (lf 12416458903) (lf 12416458903)) (lf 8412670172895966150788) (lf 3178761) (lf 15302557782)) (node (node (lf 15369281699) (lf 6125039690877872898070) (lf 15369281699) (lf 15369281699)) (lf 14966989007) (lf 3293515) (lf 5682227753418909384712))) (node (node (node (lf 10000375941) (lf 882806691161735176) (lf 10000375941) (lf 10000375941)) (node (lf 62125695672337) (lf 7453232291282698944544) (lf 62125695672337) (lf 62125695672337)) (lf 123710025113761) (lf 136353133191244)) (node (node (lf 5435957261) (lf 8781397853597086302220) (lf 5435957261) (lf 5435957261)) (node (lf 140200551833759) (lf 882806693846089776) (lf 140200551833759) (lf 140200551833759)) (lf 8855513644349823500462) (lf 1026922981836144694)) (node (node (lf 120407194820755) (lf 6494001592850987663380) (lf 120407194820755) (lf 120407194820755)) (lf 126457663250566) (lf 3162391) (lf 136354744451162)) (node (node (lf 12282355879) (lf 828755799991205910) (lf 12282355879) (lf 12282355879)) (lf 53331750363153) (lf 3391851) (lf 5903624711100845686792))) (node (node (node (lf 1188989884648439812) (lf 8191291192222633558024) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 101716973625493) (lf 8191237162221244547104) (lf 101716973625493) (lf 101716973625493)) (lf 125909249589412) (lf 16644137046)) (node (node (lf 1812111379) (lf 7305766414088694906892) (lf 1812111379) (lf 1812111379)) (node (lf 106115691389089) (lf 936856486981271620) (lf 106115691389089) (lf 106115691389089)) (lf 1859795) (lf 1117004870659440704)) (node (node (lf 4228112411) (lf 8781442893991406600212) (lf 4228112411) (lf 4228112411)) (lf 129207314800843) (lf 3260711) (lf 81372987424776)) (node (node (lf 828759099600830600) (lf 8191210135125922136086) (lf 828759099600830600) (lf 828759099600830600)) (lf 14698569875) (lf 3416479) (lf 828744803935240200)))) (node (node (node (node (lf 548883) (lf 7674566185375712411656) (lf 548883) (lf 548883)) (node (lf 97318390292621) (lf 7305676349792728727578) (lf 97318390292621) (lf 97318390292621)) (lf 122060489244874) (lf 16644472967)) (node (node (lf 918828891447050372) (lf 7305586270103599759372) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2039993) (lf 7453376408669798318116) (lf 2039993) (lf 2039993)) (lf 131407411962059) (lf 7084387488397454164012)) (node (node (lf 1237015) (lf 7674521155976508391444) (lf 1237015) (lf 1237015)) (node (lf 42336097181763) (lf 7674755370644922777670) (lf 42336097181763) (lf 42336097181763)) (lf 140204243271870) (lf 1080990361923141704)) (node (node (lf 2617548835) (lf 8191264177221939052564) (lf 2617548835) (lf 2617548835)) (lf 5436465227) (lf 3473729) (lf 104465013653546))) (node (node (node (lf 7158066364012550996100) (lf 828755799051681800) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702699) (lf 8191264180520473935898) (lf 11879702699) (lf 11879702699)) (lf 140202699612319) (lf 112159514787912)) (node (node (lf 1695883) (lf 7231844329804901122060) (lf 1695883) (lf 1695883)) (node (lf 1581229) (lf 891813892698193962) (lf 1581229) (lf 1581229)) (lf 132507192090855) (lf 128657089003626)) (node (node (lf 12416458901) (lf 7305631310497920057364) (lf 12416458901) (lf 12416458901)) (lf 56629748359235) (lf 3293449) (lf 126459139752038)) (node (node (lf 15369347237) (lf 7453205264187376533526) (lf 15369347237) (lf 15369347237)) (lf 16040714443) (lf 3342673) (lf 6272523563778688778248))) (node (node (node (lf 13221798021) (lf 999900281473581064) (lf 13221798021) (lf 13221798021)) (node (lf 16174686383) (lf 7453277327278972731424) (lf 16174686383) (lf 16174686383)) (lf 15772459235) (lf 123159530528864)) (node (node (lf 3288604689) (lf 7674611223571009454092) (lf 3288604689) (lf 3288604689)) (node (lf 9371810785588751483038) (lf 7453340386469849055280) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1974385) (lf 136353670414390)) (node (node (lf 981886983751221386) (lf 7453232284685629177876) (lf 981886983751221386) (lf 981886983751221386)) (lf 44535120453641) (lf 3293463) (lf 1117024664016519264)) (node (node (lf 11208532105) (lf 828759098526138390) (lf 11208532105) (lf 11208532105)) (lf 132506252353743) (lf 3244399) (lf 828743704423596040))) (node (node (node (lf 1187977) (lf 6272559594774731063308) (lf 1187977) (lf 1187977)) (node (lf 34638307581975) (lf 8191246169420499304480) (lf 34638307581975) (lf 34638307581975)) (lf 16040911015) (lf 136354072715354)) (node (node (lf 14161191059) (lf 7305793435686459179020) (lf 14161191059) (lf 14161191059)) (node (lf 12953460897) (lf 936857586492899398) (lf 12953460897) (lf 12953460897)) (lf 17114800375) (lf 136354744238144)) (node (node (lf 6375858207) (lf 936849887495585812) (lf 6375858207) (lf 6375858207)) (lf 8634058124478226456714) (lf 3195179) (lf 111059801817096)) (node (node (lf 90068884532267570048622602) (lf 7674755344256643710998) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 14295802005) (lf 3506559) (lf 5903651732698609958920)))) (node (node (node (node (lf 1204357) (lf 6493992579054663139336) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 891813891624452122) (lf 97318390243469) (lf 97318390243469)) (lf 1826911) (lf 100064886964278)) (node (node (lf 647185) (lf 8781325796003048243212) (lf 647185) (lf 647185)) (node (lf 172627486793754) (lf 882806693175001126) (lf 172627486793754) (lf 172627486793754)) (lf 130857656139946) (lf 125358554054700)) (node (node (lf 12282159251) (lf 828747003763834900) (lf 12282159251) (lf 12282159251)) (lf 125908377247941) (lf 3162371) (lf 136355548889160)) (node (node (lf 11476983971) (lf 5903651740395191353366) (lf 11476983971) (lf 11476983971)) (lf 5302214727) (lf 3162439) (lf 114361021104176))) (node (node (node (lf 2483101701) (lf 828759097586614280) (lf 2483101701) (lf 2483101701)) (node (lf 12819226795) (lf 6493992592248802672672) (lf 12819226795) (lf 12819226795)) (lf 1144037465621381278) (lf 15301926984)) (node (node (lf 1433759) (lf 8191075021639542636556) (lf 1433759) (lf 1433759)) (node (lf 35738356244535) (lf 7674701312056231444522) (lf 35738356244535) (lf 35738356244535)) (lf 140203907735759) (lf 136354073051226)) (node (node (lf 12416458889) (lf 8781370836397368541204) (lf 12416458889) (lf 12416458889)) (lf 47834057990211) (lf 3293453) (lf 136354878619750)) (node (node (lf 125906229436549) (lf 7453223278585886048278) (lf 125906229436549) (lf 125906229436549)) (lf 1712209) (lf 3490139) (lf 7231754255613330292744))) (node (node (node (lf 319495) (lf 7453340364479616499720) (lf 319495) (lf 319495)) (node (lf 12550840499) (lf 909828290536620064) (lf 12550840499) (lf 12550840499)) (lf 15504007363) (lf 128657088667754)) (node (node (lf 10805715085) (lf 7305703363693911605260) (lf 10805715085) (lf 10805715085)) (node (lf 35738356162593) (lf 7453376415266868084784) (lf 35738356162593) (lf 35738356162593)) (lf 16175194321) (lf 1026926280639512634)) (node (node (lf 2214764557) (lf 828755799856988180) (lf 2214764557) (lf 2214764557)) (lf 99739700883462732043010058) (lf 3211553) (lf 136355549839472)) (node (node (lf 12416589989) (lf 882806692101259286) (lf 12416589989) (lf 12416589989)) (lf 1008921229322190992) (lf 3375473) (lf 7674512142180183867400))) (node (node (node (lf 614411) (lf 7231790286609372577804) (lf 614411) (lf 614411)) (node (lf 7010591510958326464662) (lf 8781650066171335786528) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1892581) (lf 136354475335776)) (node (node (lf 14161240211) (lf 8191246158425383026700) (lf 14161240211) (lf 14161240211)) (node (lf 5033746499) (lf 999913478834339920) (lf 5033746499) (lf 5033746499)) (lf 16577781943) (lf 136353132675144)) (node (node (lf 14966595743) (lf 7674701299961603538964) (lf 14966595743) (lf 14966595743)) (lf 42336231399437) (lf 3178801) (lf 96766418878476)) (node (node (lf 8633859947400709554314) (lf 828750302701420570) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1843413) (lf 9060401163) (lf 7453178234893030866952)))) (node (node (node (node (lf 1335431) (lf 6494001586253917896712) (lf 1335431) (lf 1335431)) (node (lf 3288719403) (lf 7453340374375221149722) (lf 3288719403) (lf 3288719403)) (lf 69825498701903) (lf 102263910105146)) (node (node (lf 81605370723245044590002182) (lf 7231817308207136849932) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819325083) (lf 7453340380972290916390) (lf 12819325083) (lf 12819325083)) (lf 62129856929895) (lf 1117021361991925804)) (node (node (lf 10134659209) (lf 7453178241490100633620) (lf 10134659209) (lf 10134659209)) (lf 1026937276964839618) (lf 3350935) (lf 1117015866581188684)) (node (node (lf 1351717) (lf 7453178242589612261398) (lf 1351717) (lf 1351717)) (lf 7449731143) (lf 3342663) (lf 130854635290686))) (node (node (node (lf 2483200005) (lf 7674638242969750470664) (lf 2483200005) (lf 2483200005)) (node (lf 16040583343) (lf 7674584212968361459744) (lf 16040583343) (lf 16040583343)) (lf 193520556818512) (lf 112159246434380)) (node (node (lf 1187857) (lf 7231871351402665394188) (lf 1187857) (lf 1187857)) (node (lf 96111964126363120197550110) (lf 7674737340853250474026) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 140203773485263) (lf 136354878357606)) (node (node (lf 1269787) (lf 7453223277486374420500) (lf 1269787) (lf 1269787)) (lf 98531217821735768159698950) (lf 3260687) (lf 136354475016278)) (node (node (lf 10847144907794593103878) (lf 7231871356900223533078) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 53331750395977) (lf 3408225) (lf 8190984947447971807240))) (node (node (node (lf 1368199) (lf 7674728314962298044424) (lf 1368199) (lf 1368199)) (node (lf 12282388627) (lf 7674701306558673305632) (lf 12282388627) (lf 12282388627)) (lf 8634112179769926238370) (lf 123154362794070)) (node (node (lf 11879587985) (lf 891813890684928012) (lf 11879587985) (lf 11879587985)) (node (lf 12953575609) (lf 936853188446388286) (lf 12953575609) (lf 12953575609)) (lf 132507124760752) (lf 136354744188986)) (node (node (lf 2214846487) (lf 7231916391796985692180) (lf 2214846487) (lf 2214846487)) (lf 129206375243971) (lf 3195173) (lf 1144050660230021222)) (node (node (lf 1351817) (lf 1071957876451164182) (lf 1351817) (lf 1351817)) (lf 14698586323) (lf 3252619) (lf 5903633718300100444168))) (node (node (node (lf 1663115) (lf 8191020978444014092300) (lf 1663115) (lf 1663115)) (node (lf 9076653869361651826838) (lf 7674638258362913259556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1974501) (lf 136355146457194)) (node (node (lf 12147925139) (lf 6051207677487115059220) (lf 12147925139) (lf 12147925139)) (node (lf 15235326147) (lf 7674728344649111994430) (lf 15235326147) (lf 15235326147)) (lf 2089087) (lf 123151745466440)) (node (node (lf 12819095703) (lf 7674728321559367811092) (lf 12819095703) (lf 12819095703)) (lf 112713566560397) (lf 3359035) (lf 93468823470106)) (node (node (lf 1417261) (lf 7453205266386399789082) (lf 1417261) (lf 1417261)) (lf 1794139) (lf 94567328710700) (lf 6125039683181291503624))))) (node (node (node (node (node (lf 286731) (lf 7231844327605877866504) (lf 286731) (lf 286731)) (node (lf 1351106279510409228) (lf 7453232287984164061210) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 122610245066955) (lf 136350985707564)) (node (node (lf 918813498284261508) (lf 6493929530858903093260) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1515701) (lf 7674701308757696561188) (lf 1515701) (lf 1515701)) (lf 61030076604459) (lf 6863008545114027376684)) (node (node (lf 14295670933) (lf 7231799298206673846292) (lf 14295670933) (lf 14295670933)) (node (lf 15235375299) (lf 8191291221909447508030) (lf 15235375299) (lf 15235375299)) (lf 140204310257855) (lf 1144037459110920264)) (node (node (lf 10625756967207516225552) (lf 8191246162823429537812) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 112713499443340) (lf 3309887) (lf 108862389141536))) (node (node (node (lf 1335443) (lf 7674593206973476683784) (lf 1335443) (lf 1335443)) (node (lf 4228243499) (lf 7674737332057157451802) (lf 4228243499) (lf 4228243499)) (lf 140202833862863) (lf 918839886160166976)) (node (node (lf 1695889) (lf 6493974566855176880140) (lf 1695889) (lf 1695889)) (node (lf 1532085) (lf 8191291208715307974694) (lf 1532085) (lf 1532085)) (lf 69826438324327) (lf 16644472904)) (node (node (lf 1319063) (lf 828750302298767380) (lf 1319063) (lf 1319063)) (lf 1026937276964839556) (lf 3211529) (lf 16644735062)) (node (node (lf 125905692565667) (lf 6493974572352735019030) (lf 125905692565667) (lf 125905692565667)) (lf 16040730831) (lf 3342667) (lf 5903588682303826657288))) (node (node (node (lf 11074117765) (lf 891813890416492552) (lf 11074117765) (lf 11074117765)) (node (lf 11215908654132681342992) (lf 7674593220167616217120) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15101206689) (lf 14228185174)) (node (node (lf 2214731785) (lf 828755799320117260) (lf 2214731785) (lf 2214731785)) (node (lf 7084410014100092207262) (lf 891813893100847152) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 9372026984762365821102) (lf 1116994974383554614)) (node (node (lf 837756402512576650) (lf 828753600833699860) (lf 837756402512576650) (lf 837756402512576650)) (lf 1035941177349128326) (lf 3211543) (lf 1117024663613866074)) (node (node (lf 15503646887) (lf 7231889371298733047830) (lf 15503646887) (lf 15503646887)) (lf 62127843385361) (lf 3457387) (lf 6051198663690790535176))) (node (node (node (lf 1188989885118226438) (lf 5534689831825006821388) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12148056213) (lf 8781532972581023940640) (lf 12148056213) (lf 12148056213)) (lf 1892455) (lf 139647305891926)) (node (node (lf 1812127763) (lf 7453340366678639755276) (lf 1812127763) (lf 1812127763)) (node (lf 106115691323553) (lf 999906881764573252) (lf 106115691323553) (lf 106115691323553)) (lf 1859763) (lf 125358554218560)) (node (node (lf 6375596059) (lf 882806691967041556) (lf 6375596059) (lf 6375596059)) (lf 129207314768067) (lf 3309863) (lf 87970057289736)) (node (node (lf 58827831877675) (lf 7674728322658879438870) (lf 58827831877675) (lf 58827831877675)) (lf 981901281160872082) (lf 3359103) (lf 7231799291609604079624)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8191075019440519381000) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234469) (lf 7453250302382673575962) (lf 11611234469) (lf 11611234469)) (lf 122060489244826) (lf 16644472971)) (node (node (lf 139275) (lf 7453160222693544607756) (lf 139275) (lf 139275)) (node (lf 1531963) (lf 7453250308979743342630) (lf 1531963) (lf 1531963)) (lf 131407411962027) (lf 9371783753541599313964)) (node (node (lf 10256632915856606773254) (lf 8781325800401094754324) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 117111747289283) (lf 140204243140798) (lf 1144040757645852744)) (node (node (lf 2885984291) (lf 8781559987581718446100) (lf 2885984291) (lf 2885984291)) (lf 5436465223) (lf 3506497) (lf 108863060230186))) (node (node (node (lf 1089541) (lf 7231889363602151653384) (lf 1089541) (lf 1089541)) (node (lf 12819243183) (lf 8781559990880253329434) (lf 12819243183) (lf 12819243183)) (lf 1144037465621479630) (lf 14228185160)) (node (node (lf 1302663) (lf 7305631306099873546252) (lf 1302663) (lf 1302663)) (node (lf 1482925) (lf 909828291207708714) (lf 1482925) (lf 1482925)) (lf 140203907735787) (lf 16644735156)) (node (node (lf 1319061) (lf 7453205263087864905748) (lf 1319061) (lf 1319061)) (lf 47834058006599) (lf 3178765) (lf 128658163007594)) (node (node (lf 12148056197) (lf 7674566193072293806102) (lf 12148056197) (lf 12148056197)) (lf 14966972615) (lf 3424599) (lf 6493884492663606050824))) (node (node (node (lf 1105927) (lf 1071957875511640072) (lf 1105927) (lf 1105927)) (node (lf 16174686353) (lf 7674638256163890004000) (lf 16174686353) (lf 16174686353)) (lf 15369789635) (lf 15302557831)) (node (node (lf 5436088337) (lf 828759097855049740) (lf 5436088337) (lf 5436088337)) (node (lf 9371810785588483047582) (lf 7453367408067613327408) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 202317723713616) (lf 136354744156214)) (node (node (lf 2214813717) (lf 7674593213570546450452) (lf 2214813717) (lf 2214813717)) (lf 44535120437257) (lf 3326231) (lf 1144050659827368032)) (node (node (lf 1368229) (lf 7231916392896497319958) (lf 1368229) (lf 1368229)) (lf 132506252353741) (lf 3285391) (lf 7231790284410349322248))) (node (node (node (lf 106507) (lf 6493920523659648335884) (lf 106507) (lf 106507)) (node (lf 105015777091763) (lf 7674755349754201849888) (lf 105015777091763) (lf 105015777091763)) (lf 16577781959) (lf 125359359058016)) (node (node (lf 10403111059) (lf 7453367388276404027404) (lf 10403111059) (lf 10403111059)) (node (lf 1597507) (lf 999907981276201030) (lf 1597507) (lf 1597507)) (lf 16712130743) (lf 1144039662563606592)) (node (node (lf 10805829787) (lf 1071957876316946452) (lf 10805829787) (lf 10805829787)) (lf 8634058123378647646346) (lf 3244331) (lf 114358336749576)) (node (node (lf 90068884532267569981440010) (lf 8781559988681230073878) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 117112082825364) (lf 3539327) (lf 828747002958528520)))) (node (node (node (node (lf 1335429) (lf 828752500516749320) (lf 1335429) (lf 1335429)) (node (lf 11879686285) (lf 909828290133966874) (lf 11879686285) (lf 11879686285)) (lf 53332690034775) (lf 981884783653765174)) (node (node (lf 385055) (lf 6272586616372495335436) (lf 385055) (lf 385055)) (node (lf 172627285327898) (lf 891813892429758502) (lf 172627285327898) (lf 172627285327898)) (lf 130857655943338) (lf 136353670332460)) (node (node (lf 12282224791) (lf 7010456383720266088468) (lf 12282224791) (lf 12282224791)) (lf 117111747289221) (lf 3195139) (lf 1144046255204073544)) (node (node (lf 12013887651) (lf 828747003898052630) (lf 12013887651) (lf 12013887651)) (lf 6375989323) (lf 3227975) (lf 13154844740))) (node (node (node (lf 4630585349) (lf 7010555456314998652936) (lf 4630585349) (lf 4630585349)) (node (lf 16040452267) (lf 7010501426313609642016) (lf 16040452267) (lf 16040452267)) (lf 1144036915530023070) (lf 128652189450312)) (node (node (lf 1695903) (lf 7453223273088327909388) (lf 1695903) (lf 1695903)) (node (lf 69823350956091) (lf 8781505956480817807402) (lf 69823350956091) (lf 69823350956091)) (lf 140203907735727) (lf 125359359426656)) (node (node (lf 1319049) (lf 828752501322055700) (lf 1319049) (lf 1319049)) (lf 56630151012419) (lf 3162383) (lf 136355147055210)) (node (node (lf 8412526040113556504708) (lf 7674584207470803320854) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 53331750412361) (lf 3162463) (lf 7305541231908302716936))) (node (node (node (lf 581639) (lf 7674701293364533772296) (lf 581639) (lf 581639)) (node (lf 12148170915) (lf 936849888300892192) (lf 12148170915) (lf 12148170915)) (lf 15504007331) (lf 16644735115)) (node (node (lf 11879456909) (lf 7453277316283856453644) (lf 11879456909) (lf 11879456909)) (node (lf 175926223028256) (lf 7674755358550294872112) (lf 175926223028256) (lf 175926223028256)) (lf 16175194289) (lf 1116998273186922554)) (node (node (lf 156132798840844) (lf 7231889370199221420052) (lf 156132798840844) (lf 156132798840844)) (lf 99740291179273090748661770) (lf 3244321) (lf 139654621593726)) (node (node (lf 1450149) (lf 891813891356016662) (lf 1450149) (lf 1450149)) (lf 1080978823360118928) (lf 3408241) (lf 8191020976244990836744))) (node (node (node (lf 1155211) (lf 7305577262904345001996) (lf 1155211) (lf 1155211)) (node (lf 9076653869361651925158) (lf 7453232293481722200100) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1974503) (lf 16644866187)) (node (node (lf 7748434236364146507923) (lf 8191291194421656813580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13356277955) (lf 1071971072872398928) (lf 13356277955) (lf 13356277955)) (lf 1144050661371723958) (lf 15302557768)) (node (node (lf 10671579287) (lf 8191210134026410508308) (lf 10671579287) (lf 10671579287)) (lf 1495239061920104516) (lf 3211569) (lf 114358605185036)) (node (node (lf 8633913991695816810634) (lf 7010483408616565243930) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 2040021) (lf 123154362793995) (lf 7674539163777948139528)))) (node (node (node (node (lf 1597575) (lf 828753600028393480) (lf 1597575) (lf 1597575)) (node (lf 3288719399) (lf 8191210137324945391642) (lf 3288719399) (lf 3288719399)) (lf 69825364451415) (lf 1008908580441292858)) (node (node (lf 1187979) (lf 7305604284502109274124) (lf 1187979) (lf 1187979)) (node (lf 12550758555) (lf 7674728331454972461094) (lf 12550758555) (lf 12550758555)) (lf 69826572574827) (lf 1117024660526858284)) (node (node (lf 12416376981) (lf 8191048004439824875540) (lf 12416376981) (lf 12416376981)) (lf 954875284410613892) (lf 3482023) (lf 136354744336460)) (node (node (lf 1315075282931302404) (lf 7674539171474529533974) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 7449862223) (lf 3162443) (lf 114362497499206))) (node (node (node (lf 4630683653) (lf 8191147077034557440008) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959783715651750) (lf 6494001599448057430048) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 193520556703776) (lf 112159514869836)) (node (node (lf 1140957193) (lf 7305658327697637818380) (lf 1140957193) (lf 1140957193)) (node (lf 96114251527134608856825886) (lf 7674755355251759988778) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 140203773485231) (lf 136355146793066)) (node (node (lf 3959676955) (lf 7674584206371291693076) (lf 3959676955) (lf 3959676955)) (lf 113263053914246) (lf 3293455) (lf 16644866134)) (node (node (lf 88859811120685952352403462) (lf 7453232285785140805654) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 62127843418185) (lf 3440993) (lf 8781280757807751200776))) (node (node (node (lf 1630343) (lf 8191237149027105013768) (lf 1630343) (lf 1630343)) (node (lf 12148170917) (lf 7305793446681575456800) (lf 12148170917) (lf 12148170917)) (lf 15369789637) (lf 123154631229526)) (node (node (lf 14027071633) (lf 909828289194442764) (lf 14027071633) (lf 14027071633)) (node (lf 12953575601) (lf 1071961177267748926) (lf 12953575601) (lf 12953575601)) (lf 2023651) (lf 1144039662160953402)) (node (node (lf 4228128799) (lf 7305703368091958116372) (lf 4228128799) (lf 4228128799)) (lf 129207314784459) (lf 3162407) (lf 1117024664687607914)) (node (node (lf 1515697) (lf 7231979443291280621590) (lf 1515697) (lf 1515697)) (lf 14295916739) (lf 3449251) (lf 6051207670890045292552))) (node (node (node (lf 1155085) (lf 8781316788803793485836) (lf 1155085) (lf 1155085)) (node (lf 12416639157) (lf 891813892295540772) (lf 12416639157) (lf 12416639157)) (lf 2040037) (lf 136355549077616)) (node (node (lf 14295408787) (lf 6124994653782087483412) (lf 14295408787) (lf 14295408787)) (node (lf 13624729795) (lf 7453376422963449479230) (lf 13624729795) (lf 13624729795)) (lf 210015244632158) (lf 139646433149000)) (node (node (lf 14966579351) (lf 8191237155624174780436) (lf 14966579351) (lf 14966579351)) (lf 114912724033677) (lf 3391803) (lf 108861986488346)) (node (node (lf 26941055131685) (lf 7305649328194964455450) (lf 26941055131685) (lf 26941055131685)) (lf 52232909840411) (lf 116559776407596) (lf 6272613635771236352008))))))
set_option maxRecDepth 524288 in
private def p18501 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1040f18a16808306440398221052207bc069804103fa078c0ec4247829e25aa0ecc56d0bc615dc1108a55037f033416a824680cf2a3c5038123148a0b54066829104422a6403981d914ee063c0ff857d03dd0186030806703c62b6a033c06714262a4455489d100e20a44114819103de15bc2ee85490379019e03381bf03db078c55741bf844206fc4ce826d032201cc02a8b3f0ac617742b781eb03fe28040ec8a16837f06440398221052207bc2b785dd0ac601541108b3f03c62ea20dec16500aa09b45c041b7888a2ca2033c1e3153101860df81ed153a2b3450e8ab310aa278c56d816301920644038821f00aa0ca452d814f12e606dc5b381eb08ce15bc2b685dd0bc614a429c857700c2019c04e8249006e0cc45da41b78192064410f805500ee07f40ff8a85008e021404680a1014e03641328b05037a177429d809d071e2bfc0db833f80aa0cfc1a3852508ce17842af41b7805600a40db8b3902150cfe0308037067e2bea0dec0550a52158c03381bd069a119c1a28afe894b2e7c1c8843b0a6e17842a985ab030e090c1e4432981920644038821f065207ac2b785dd0a522db409689728653035403b81fd03fe2da454241ed83da1e2a186c05100c107b60df807700aa08a40f68ba904da26744e887e9139201c40b280c9052206440f7856f0ada17742f185290ac614e42bb8585037a0274233838b061a26b416a800b057e091c26684a509fa07f40ff89ef136a132402380a501090c36064812d16da242a0f6c22903da1fd4509899d019205a400141ed84520154038853502ca08a45548bb1139106fe18681bf175207b450388c102a2054c522812d129907b61368bab133906fe1868561061a01c40b281bf15222a3c41289bf118208841488051040207b42b785dd0a922e020dfc16500e20154114832910762aa44e888d70522064407380bf006207bc2b7856d0bba178c28c85630a72003c0df809d176f0bbc19b846707162ebe56a857180be0d1a194c22900aa01c41948535852206440f7856f0bba158c59f4329939220c40b28229175d0c3654e8acd143a2acc42a89e311ce015410f8071032203240b180e7006208040f58b670ade15b42b884670bba178c2dc85190a5214e42bb8535001e018c04e824901060c341948bb587722bec57f8433160915865038a131142283c02a822900de08042b04bb3888605d421a4bb190622ebe0648002975b12bc2884bab80e20154114826d13a21fa44e4888f01920a440c8803103de15bc2ee852900c1161e2dc858697532a6413689d88b4f16242d34ba781c6043a5d2c02906492e8e08a80f6963701ec58d4ba180aa06f25cfc0d1072202725cec0e1074602ea5cdc0e1074a02ea297c52f01052e6612680ba972f0a0c13b4b95844a2cfa2d0c5e30b412e4e03d822d01750db603e836c8af702742bd811086e301f41b84b9184da000a5c7c03101052e365b7856e8a83150404e4b8b80a204425bdc53701392d0e5a181bc8acf2dec2b34b5d80a22d7219fc2f7067d2e26028806696bb00d40304b4b818e087c001400b85aa092a001c05116ba16e42b381bb0016000c5a54b5d80a214b42a68b5c969b003c04e8b4d0a2d2e1e2dc8570970b05f413b459d8b121672297c52f01392e0e29c809c9703039c08741e9852207a2201c41708052dfe11782cc96fb01cc0f4457f8bca15fa5bdc5b90a692cde03b80d7042a2da228ec51d0b5916c62f285b08a7f14fc04e457d8ad62cdc12345618322158459f45238a4615f25bcc41b0a052dde06a851e96eb034c0204b738bc215aa5b8c5dd0ac52dbe2ee852896db01545b645e98bd215f25acc56d16b209225b6c03300c114c62f185308aeb15d41244b6b81b22da6023808496cf01cc02a819116be15860f5856116cb178c2b64b6380aa2d7a297c5370bc214ba020c0770082021228ec09d0a3a15025b0c53b0139165e2ee85968abf157c5afc19103792d760308001021d2d6e2988b598bc615da29ec53d01392d5e2ee85488af715242ee853a8a7b14f4237810e8a37146c2bd451f80ee147a2a2c5e10a892d560298035018e2d4e03085d9813a17642924b47968e157a5a8c163021d2d3e2f0855e8b2b17842ca4b4d8bc614e22b2c2e70599052e03c814a8a97152c2e785649697043c0308b498a8a2d1e2f085248a87178c2a14b4180f62d02597c07d165d2d1628d85668bd717ac2e2c5e50b892d0e2b3809d0a3614fa5a0c23503ed2cfe0c881ba8aeb02742ba85d98bc214da28fc04501090b2e28f85d885930b2c05a82c88b1f12cc286458b83020b3405c84348a47148c2c545218b8214842c782d68b6b13b428645838b6a170c2c14b3d804e00a422e4b3b846a07ca59cc3150701179e1af83808bab13fc26783db8bce17a42ea43d387a6029c1ed420f8326083c0f94b378bc215d259ac05f067d11be2e7854a88d70d04235846f09d52cce05680b300592cc602f83a9067d2cbe1d58370965b0ecc05d4b2b81da0f9a594c3a5164f05d421845b78bc216da592c0a1015e062a591c3a507b12c8605a818a963f0bb458ec0dd04a110ce1d1842f80be0bdc1a041b5886602dc21741a9836a06a40164b1b846e07da58cc19503e52c5e1a98404962b0f7c1f0802c89a7090c2694b13856a0a4a588c19504660722587c41708011c761df83c30e39) (ReplayFast.packedGroup 6 0x8940c88055061a14945a7855906de2d8c1c5838f05de119c5d7411f83c6010428a8a8f141e20c410f807101920b944ac811f1392058c073812d149215f402a818d16ba00d42b985250a4e10741c58545169e0bbc0888ba10672119c2b88aba85cb283c2c48393157e03640198a0f019201c410f805500ee05cc17281251392058c2d4812904d614942ac85cf15860e7c5608445888a062a2e7c38b047a02ec167805f0a122aec1cd8ac08727283c1c98589829e29221c9c0c9141e01c410f805500ee03541c981251392058c2c4439387260e3c02f8aba8a2b1e0428a87e90f1617743c4804502b60364295c5ad019a03640c88055043a01cc0f580650b9e15bc5b28467099a2dbc5c1830d17120e2c01b833107ae0dfc04e8b088a2b078c28a87990fe914562ed80d5135a1e2c2ee81330ba50eee292852b0a5a15642c985150a360b4c1dd45d3829e24f40ad85d2940f164c29245d3817a029c02a821d00e6174c2928b4f0ab22d8c1c78467013a260a2e9c0bd014e2e242e9834d130627be17b8b34937f00ac19049ad868e27f22edc78b03c626b43fa85db026624724d6c7e90bba04cc3c443b982b603340c88055043a01cc0f58065077215bc5b2846716de2e0c5c4838b06620274586493d829e262a3f4c347027227f23ccc59f03b628022edc191043a04a42cf852514022dcc02385da8773087403981eb0b9e15bc5b28b6f17060ee45c4478983b6167c0a7893c87270e441c9818115810e4e1c58393017608f456145e5847a13222f1c247068d17761a381330bb917860c084308ba3174416345dd83c6053c3e94347868e1e222e1c30d0062237a2c9c191169e2dcc0dd81ef04d60a3c1634347868e170c064878b032208742ee812d11be080401885928bbb0d1c2e1878b027217722efc4670ae223c22eec191043a237c4b5820102522e340f545db8b5a07aa1a3c3470b8629542cf81db14750d1e2e183470f1517560338a80868f019c2cf8a810b3e0354064819100aa0874039812d024a0d1c49e89b503fa0394094803302c60214292836f0ab200640248b4f07162a245b182f108ce15c454645d3819204a4186803712f50d1e0648191043a16e40f583471279174611e850a8b930e8c2b845c38b86172440545cf843a2d640f545c983c629522e1c5c3027221222e3c509047a0b3a1b4c36b0a960da22e1c1350f31170623183228777061c1dd824a8b770fb423182f7064516e60c780350b2516be5a4830c85f70bf417d84ea8b5b07f404245a9861a2d241b44067808e019a2cfc0c9043a00d40ff818f0b2707ac2b7859196de0c3229cc539087916262ec81288b0b054c09689588afb076c53c427d81b2021213ac27509c609f2252c0d1094914be037852e8af301545a1446b80be11aa2b9c15d16a907a603981e880170884005456d82ba2e9a2b5c05f1739158e0ae8b8a8ac305745a5435780de2e3a032c22516cd01460288064837701540dd408380de020a0f5c07303d50cf603a835680af015c19e411180a60442089c0530225043e029810e86ab01d41aa437787820dda0f7c07303dd157e2ef85ae8abb17942d4400f8bba003a2acc5e116f50dbe2f0836e8aab17842e445498bc2167a29dc5930b2114e62e185c08a6f176c2e345358b12174a294c5890b7514662c485ac8a2f16e42e845158b9e156220ec5e30839128e2f1855c801f1464007441d8a2e003a1b7c515001d0dae02a8b9486d3039c0298b50868b01ec59d420f80f6083a1a1c07d06d1023603b808c811301dc044434180fa0daa132c07d06dd072602e81c883f701ec0fd41f380f607ca0fac07b03e907de03d81f683f301ec58c41ed80f607e208cc05b0231021e03b8086810b01dc042408b80ee022a0a4c0790291051e03c8146829b01e40a641bf80be0d0a04ec05f0689018e17f8b3080c30174588404180c201040318a5b143a053c4b9811f15b5018e0928ada80830184020809d068208840f68063140e228450789fd00de08040c881be80c7099403188cb02a22922132ca4502a223020f6c2650236088403981ed123a281c3fa88a1032208040f583478ade1774294812883db01cc08d822105220d1c0c881ef0ade177409281ec868f23040a9894c813b018404e834194262b240928a4d0653053c08f8960813b018404e8a0f04ca29240a78959023e2aba15fc459005909960928aae8247176c2b9409d80820184091832900c61fd44fe8265123a047c50b4063832201cc110805b0522018c0f7856f0ada17742f185630a7215542bb858502420a440b2805500e608843e9892f01920b540c3800b013a2d7c15f83bb094610742ea4329940e29140a7894d023e2a62132c2d502be03240c8805500e6088403b8b6d0a4a14a42f085dd0a6e15ac2ab8579013a07ac0c3800b03fa07fc1dd8a0116d628aa031c22100e6064414881ef0ada178c29c856f0bba158c294851902ca0154072814f10160324019809d16be003c031838b08ce0bbc196834114d1048e0398221008201840918191024a046c0f685dd0ade07bc1488a1683db14a4424896b025303245b6412380c2049454c406781aa01dc10c8084808301040f18ac88083018403381ed044201cc0c88123008204a445089fd040206fe0f5856d0bc615dc0df41298252076646f815114a906fe11081be8083)) (q (ReplayFast.packedGroup 6 0x14ca2a5c0c9061914ae20e85268a3f014c2bd404d809a00b2222c45509ea13aa1d4cb5b04910bfe1d482fe885f05e41518235058d0eee1518344877316cc29b849f09110e4e0f3849f156d0c9e074814685ff0bfc2b8431d863a0064193438b80920df417c831e86eb139c232436b87ba0fba1b4c1b104d10d1e1298268867f0c542324339889a124a19bc35f08190c0e2de843c86031144227802c85df0f7420642e5896e02ea150c2a101e6051a0abc18502ad0b8e02a859b0b2e2d1415fcb61000f001c5d042bd80ea0e642ac42918092021a138c36d06e20be41c4424781be111210ac22105aa0af20f7c453092507ae11082d50a7e161c15e403b81860dd401d808283c3078440580bf1161078606380c10f7105de00d814881df05dc077814683b3135c12841d582d209b408741bd81d206ee0b7814682cb051c0a580f50819049622d82be817b0ff42184093874a10d2047c22f04a10146279850a805f0c0c18084ea800700bc00181df155d000e001809101260e4c01781e1018e032c05f808f13fa28ac4508051017a2472028c0770066049411782e702e615ac2c98a250a4a01441a58a2309b60dfc22383d2824b28740ac899d024a285a0acc26d01c60dac2a5810e811f000c0f080bf005e023c0ef88de811f023c00181e1018e00bc0ac80bd842e2dda047c00303c200bc04780c7017a05660ef8a54817b032c0ef8af302e60b9c05e84470315050e17d831e811f000c0f080cb018e0e4c0c8808f012601540a18a5b125e29bc14880e5006607bc2b78b6f16e2003c177805116c60cb423385c914d1050e00181e10196023c0498393005e050c0ef896b01ca00cc56d819100aa0a440f7856f16de2dc4007805116c60bbc19684670b922baa0a1c191160a0a440f7856f16ae06f44f6812515e504fe25a850a8007000c1a38aae823706345ae8b470375000e1c9802f03c2000c08d813f114200c41128191061a14945b98164827f046c50b80d7045e089417181d514022d7409f852502b2164a09fc22f044a01cc02a85b916ba07f429282510ab2164c29581811459046e08d816702b605641178225032201cc02a813f03b222c45388031061a14945a78b7306d62d8c0f7826b08ce0a3c0a182d106de14241778a7308d20ce453441d9827e077c08d8159045e089417381ea823704fc10a811b03b1085609f811b045e0894173817303d7164c29285c282370644112833703de0a3c138821503aa0644112833703d6046c1128073006a080c44788b101ce0b9210ac27105c608bc11281730b260b1c0ea852504d62d741b489b4827f04fc11282150a4a06445b981eb03fa077c52a8247066b035c28f421596ba077c0eb8a80827f08bc11282e702e6281c5ae81df0ba9000e001813f005d05960f582031402075450b413f83be285a001c1e1072600bc00180d701ba04fc19f88e6827f0ee4112819105220cdc0f7411b916e054451d400383c20e4c1128191005e000c0b2813f11ce00c408d413f82ca0ee41128191042a2ddc4b9803302370c342928b73027e07ba001c02f07260784001822503220cd419b81ef0522239c0a9897302360cfe0a88a5a866f089403980550ade2d945b78b7117060c345c48b63071600dc018833108ce23bc21788f0866b00bc1c981e100060cd41128215066e296c0a7851f12e50cde02d8225032201cc02a8b7712e60394019830d0a4a2d3c2ac836f16c60e2c1778337067e2bfa19ac225032201cc02a829103de15bc5b28b3716de2dc45c18b5d061a2e245b1838b006e0cc42338a89085e2a32001c2250322000c4f1829103de15bc5b78b5d061a26d40188584800708941dd800304da2b6c073833503aa2a1219ac225000609b40c8807300aa00d45ae85250a8a2d3c2ac836f02222d8c1c582ef066a119c2b88afe8b0b2cdc447421583fa08542dc8a8483c30784017457d897a142a295c39f072228bc26c8a2a83c307843b64515842e0212138c17d045e0b8c13882c6886712bc24b43bb82ca058c4f143b982ca056c52d439395320d1e0ef802e83c706040f1404188a61262017c02f159200bc0208aae86770bec191411f8766047a19cc3af0ae1078e11e8b2c826b0ebc04e4089889a1262020c02f142e01040a88346808300bc50b802f11be0d1c3c5802f008202244248247008a167c0ad80cd150204d405280a301b22bcc0f1830d171200dc1a68ae30b762baa0f1c0cd00e6087c02a83ba826b091c022815b0a5616b41dc40898262022208fc5090bc902262f1802f805e022408f88d714260544526411f9426235c0a9812d12c10226017878b043e02240668135141e22840c8820103d615bc5b781e3023d04d609a833902a2232a19cc1510b3e076c45b4329874627ba172c19100aa0c342928545169e15641b7856316c60e2c177833b0bbd04d60a881e30f7102263c5821f005e022450788a113fa064410080c303d615bc5b78135023f1fd4018830c811300bc1a388cb0b0a2922017c1e3023e2a445098aa9107604e452682e515ae031c0ad8071005e0ca403880e7067100be06c8225032201540178037159e0dfc04481fd03d601942b78b6508ce2dbc5c1843317120cc456a4339844a064402a830d0a4a2d3c2ac836f176e2d8a172c0c702b60b94194c32913a10b96073807105ca00d40ed8a7a85cb) (ReplayFast.packedGroup 6 0x57427e84ab0b9a14d45b880070a81190e02f805d069600dc54b8a53158e08ac063830d0a5a146c0c2824a8c4f2bb42e0c34b15c90f1600f80110b810bae057801b00220c9c153810a81bb17bc02f8059042e0bac423853901ba25a41f683fa81bb0bac02f821700b22bbc02d89d700ba2a5c1de83c5078602bc07c80e30c4e1494293852d0a8a14c428d81d515b2190c46e864d01ba04ea326c05f00ba2a5c0508011158e087c2d682488c87016402f8847015e00741ab815502a607f45298a15077603745568201158d189e02c805f108e00cc18642eb8bde0ef410b813307f604e41da80b3015e017c17585ed130e24b41f48431015e017c00d81850c8621dc0a8891b0812051c1c286268c8702bc050801b0022021c042837d082618ee154814685d717bc10b863b07f604e41a780af0142017c00d801105d629b458583e902aa23d40a7808714520df4206814885d717bc1de821702660fec09c83b5016602bc21882eb0c85189e152862685d70f741f780a1002219341be808505520baa326c05f070a1024325c64b13f6054c457464b82aa053c44f464986be124a31dc21700b2017c3b54629881205da10bc3c30bde085c33f461f87de0f7421846158bde0fea10bc349069a17bc05980af00b2085c422885f07f610c41ee813307dd0ede23484aa82ef02bc0bb42eb815e006c0a38412842f007c008821708fa0c8a10bc61f069a0edc1e283c307da0bac05780a103160fa41f685ef00ba016c02c804f0036004430a81fd0552051c314862f010e085c109837d082618ec3fe87dd0ffe1fb44008073044a058c2ba463b816602bc02c814f08621fe230ac0af0142016400d8011010a1854153863a8c2b02840088085015e017402d8059009e006c15886290c5e0a7414f81490c2a1eac3d187ad0f4e1ecc0718073044e057431fc26d0a79185602e805b00b2013c037803902aa203c3fe87dd0ffe201420480e3044e06440b48615101518a602c87c5030a18a2175c0af0142016400d8011054a0bac15680850c77051c318c62f0f8a1e840a887c28c5f18bc3d381530fd918be0aa814f0f49187e1a4834d015e028402c801b002221141f687cd0c3e0a941568085028e1ec40a987ee8c3f016402d8b25027517ce02c806f00ea17cc3d8837d1091186e2fa851e89af08ac10f884f09ae20d22f7c28d09f6187c1fb805f00b2007c00885ef108e186c29c45ef80b2007c008834d069217ba311c539108d187e1fb862e8c33060c09d45ef8c3621122f6c05f0bda0d341a789788bdb017c02c87d106921f3a29cc34d069e2b820dccb5d0a4a06e42ac45038a0614e42f6453b8a7617ba146c3f7051a02cc050801f002212041ec86190c3711fc191461980b2212c02f8aed15ca0d2c31746178166028430b421582be0852308c1fb0c070aa40fa45ff831a08ac5d043b1876215c22fdca43069a291a2f1c37d0bbb0be41a140dd81ba0b9c221818a8b6713cc28645a58446030c5b0458f867a12a428b85a48ad301cc038883305461fda122c30709d501962348075090e06442bc8ba100ca15a41228535095114de29b85b284e309c41c244b3896613c4285439386be0e1a1c1c01517490b46024808c808301f403d804084072ba4427834b15e1000e001862500060a2c1fc84810bf6188c30f80ad013e18741ec83c300ee01ec4708ab10402080c56581d71505000e00183f90006184414580ad015602a403d860707061794340858f0cda177c2f1865505a21a0c26383930cf9163e30381410b1e1db433e458f8bca01f403d80890932114c241438380fa01ec32280810706079c2ee438380ee01ec463400380060e0c03e807b0b1e177633e80890ced163e30381e70bbe19b40a085dc8707000c32b402389e2163a001c0030bfe0a2c1c185df00450e0e2ff8648804702b405480790cb610c430d400380fa01e420a84110bfe0a2c318863b0cb6008c03e807900f6000c1ff83f700ee226420a80250026180c32f866101021064044863f0cce0c8c2858619070518ee32d860300f601e40f38141141518c6276865b0cbe106433345ff87ee17fa30ac2f5169917fe14580ad015217fc21880790c9a1854325461b8282286a30cc0ad013e185e26a83d8804702ac0118479039118560a08417143517fe2ef85ff08f602b404f807d00ee01ec1ea864d0c7618c404083bd119a079c328447b80fa01dc01280130efa02b404f807d00ee11ec2ea46118c36185430b85df0c2118560a0861907fa02b405480790862185420b87828c370fe430d465580fa01ec0448077004a004c3be439385760e4a328c655011219423c0c927122a0544438477d86460e1a3b6c1e70bb9179603e8077079e0e122f1c07d00f2109420845df80fa01e41ee84128bbb01ec03c877c8b0314dc2c045db80fa01ec21945d380ee01e42e7c5d30b9e24a40a988aa8ba7174c4fb45d587b20e12010c021015204622e9c91702aa226a2e7c14f02a221ca0cbc197033213aa29fc073043a14fa2e4c4430869015602a818d06dd170e1cc82f508d2015a2ddc0e70a3d16e603a83970ab116a606180cd0f4d167e0bc82a3028d166e24281f482eb03740ba80ba8b270ec404e4591845a08242c4c19303e515be0b9856e8b0b294c5638ad902e608bc17382c68af7087c11189508adf08bc163456b8b22))) (q (q (ReplayFast.packedGroup 6 0x27644cb841107fe11d43344035800a007c008800d063e0dfc1b98059000e02cc050805d00b6013c482894710e205ac01880bf078a24dc105895b09b60f64223813a801b001402c80070166028402f805d00b60fb43e68969120a251c0068927088e0f6426d862712b5003602d80590c31001602f8059000a0fb43e68969069a25b2002c059000e017402d804f03420e6c2b5896d1096276c54d816b07e20f140978a8314ae00d4063830d0a4a16542a281130ac6001400681b900ad15ae00381a100b210541a687cd025e200c21d844900b2016c2b587e48343017c4b48aed025e016402f88470342294a32cc3ff0cb1189e1cd804f02d60fc42fa80018192087c2ac851f0a4a00041864603887615ae1f8865c8a6b11a42ff4357840a15ac1ab436f8c761fca198c0a10022021a105c21f031a081410542df81420044042420b8a5e020c198853316e22e82073c0b100b200740fe81f301ce1ea40ff87ac81cf08041028812800f001c29a805906de039c220820a81cf0dbc29a805901ce082e099884c81cf14d4003836f0c0602c4050805d00b60164221862702660fd440f87e510060bac3f780e70cbe08ac1128229043e213c4168843106a082c16f81d88cbf0d2402c8845003e004418f83730be6017440f83c5102e0634067805b0fca05741c7851f066615e2313c53506de0164099884a8c0701641b7805f0c0614d21b7c0070a6a0dbc1a5834f0616017c31384410cc1189e02f862686df001c29a805f00ba016c027865f0882110c33c80c702660fd433f82eb03422bb44ed8a19153601c407383c5150600d40c68b5d0a4a15141b7832b0ac50686063805f00ba0d3454b83c5034229fa33fc53915c919e602f813314ae0d34529466f94be0d34531465f8cbe04cc0978a588cbf017c32f866182662bba32fc34d0cbe0fd4330466783be2b4a330c66102662b9a330c01f00220c7c1bf813305d6286c0a888e28cbf04cc57a465b95ca110457346278266189a003c0070cab17bc33a457b88fa0f6229ac0070a6a017c4b484fb0af619d2328c4fb07f515ee29a805f00b21f442bd8985019617b402e894b07ea0f140d0893a8c9b18442f6457b80be14d44c384410af518161bf80868b47246c496815110ed15ee00380b301420f6423e866e8a6b15ec1a5834d000e168c30285351321181605980a100ba0f6430b81e112de251c23484770ce114d61a6896d0ace0a2c0ef853512c5168e2bd834b069a01742d18441129e25f42218931018e0fd41e2893f034300d40c68b5d0a4e128c0d045a3932225fc2238933018e18441b983790c0a263448f839505ea05dc1fe840d06aa0fa42d183c516de2d744a04611803e0044306c3f5063d18161bf815110f9171e02c805d0f92087c2d3c1df0f95166609c87c48af701643b24007816602bc050805f00ba016c02c804f0872037400385ef0b8e1f543e887cd0f821f5c1ec83d506e604e43e2815d07f610c41fe83dd07de0de41bf87d30f4201d41ca82f506aa030426d86170b4e1f2c2bd854088df016c02c87c102ba02cc05083d900ba1f2402f87d1009e136c30b87cb0fb215ec066839d08d211bc02b8009001a147a237c5990b2e11bc5b080050221171e21c800700be01642e386038266211a2e6c1db1035171e2f780dd000e02cc050805d00b204cc425881f07b2185c427846908ee19e2142c1df1079001e00381330509163e1148b90850b0a1402f877a8aef0dec43b4285800e03741a581e1050a159e0ed893e850b07ec4c885ef0a6a0a14306453580ba253c10f80c9031a016c48680af027224c40ae856116ba2e44135852512ea2d3c2e38ba108d2264a0fdc1df12c5078605980a107aa0dcc1ec84db099a185c02e81e1129226044ae839d03f614d44bd837b054a21d40378b250aee08140ed89388a6b01744a4846904560e7405980a107aa0dcc1ec84cd0162007417a858f090a121c301895683f701744a4898108d208ac1ce8373099a02c400e853512f60bd42c78485090e07ec4ab453580ba252426d895d019226041158373099a02c400e837b10ea01bc30281f312ae08045b1856706ad07861b984db099a0de41bf85350b9a184443c898f00de0e740f046118a6a01d41ca81e18c0a04e40f04605815e028400d81fd055a051c0c58577124a21bc0a889128aef016c02780c9043e15d412485770a620d5c434815d10cd173605780a100ba016c027801b128a23fc4a6886b019215ec1ca80310b9a07f4156852f028e062c0b1815d13e5173602e8951129a02c400e81f3092e250c10084870c0914d605780a100ba016c02782a9054a062c0f08921128a23fc4a6886b018e05742bd8395006214bc0a8820112220a7c4a141e180b6013c0f0890f12ca24d44c7887f0192087c0ae8075072a00c45a941e180b60164027839d0b9a0784497890b12c221e40ae806f006214d22e6c46904560e74058805b009e007403a82f50b1e121424381f5120221b44a98923006202fc0ae8535861a2dbc2d2400781ba02cc05880a100be017400e800712da25a44a383d907aa0d2c266837312ce0de430b896b12de0e5417a822b08d2163c24284870c222552003c12f0bde0fec1f6805900be03743138617040602cc05083d909b61334057805d00b6013c3218ae115ce2a544ea8a51073a11a421a822b018e) (ReplayFast.packedGroup 6 0x16400d8011029e0dbc042400789ca0fba000c05f00b2001c00480310216000403281330fa1019602d8059027204cc3e087c507e211ba000c0b30062028408583d907aa0024000800700be017402d8059009e211c40f87e5108a0e6c0b583f105e2185c26d84d7040620d423480570b3a03043d8837b10920b7c03282131059042e004800100be01640858847108a0d24425410b8002002408541a180be0164096c807101a0d24404410b82660682073c349104d033e3dd83490f6900de41c8349107900c6004800100be01640188037019e202409687d0819f016406787cf025a201a067c059019e111c09987c4819f0d2402c81a1025a2032060c06f043e030c2a0403780620024000805f00b2211c42288030692111c4254031806210e40048001000e017c02c8161006e1f34423884507360d24178884b019e03043d882df055e042a060c059009e006c03780c10a8208a41128843105a05442cf87ee819f016402f884700b61f941f8839b016602c42ce852900ae108c233846909fa033c42740378012017c02c803701ce1f4201bc007001200dc01841b980b601643f383490fd5068602c85ed0fa9033e26a84c8806f016c02c803701ce1f0201bc1db07e210540c184490736058421c80a1002200dc0ef808706f60684073816100b2013c3e385c70f961f4c0668075019e15d20d0c0a1002216b201bc03703be01643e580e784c6042a01bc0cd043e00dc05780590036180415482af0216051c3d087c300de16ea01bc05901ce0a9c08587c7040a1e82018c00900ba016440f81330f91002602f805d001200c454b8133129500c60048007015e017c0f08031088e00dc0b081a112d2042c15382af064e0b7c50a815111b9042e00d801107ea042a0d0c0c7016202bc02f805b026624240dc81eb0342077c4af8561172225c413582c7054e07ea0d0c2e905ba257c0d0897083f7017c0508011010a21dc02d89090372031c1588b9102a225c414e891a83d7017c02d89090372031c05880af055a0aa40ef895f0ac22e4413582c712e100de02f892d0266294a018c009006200dc02f8139026624b201bc00900be25a40978a52806302cc0f080a107b2133401880370012001c02f804f0306031c0b081eb0c2e136c1868af10c8614941cf822b0bee15620f5c161018e02cc05083d500be013c09981b90c2e26241cf830d0a4a16e42ac898300de15da0f0c031069e002402f8aed026626120d0c26d0ac1044e292830c806b0814041403180be00040048ae1026625e2004c34b00021e5c00380010696002402e81331292077c313895c801b077c568400980b627540998906800b111c5284001803e0044000831f07da003400280070166028402d805907ea04e41ea80090f821f1430187d48013017402d834d121a253c31381fa800300140998007001a0014004800100620fc427d866280630dcc02d890d06fe111c43388fb02c200c40ef89028063016c02c87c1017e00c402e88ff009e082c0ed88fc8003002402c800d000a0c2c003805b00020fc43e081e1121900060048007001a0e6c002830b00ba016c01a81e1121a253c0b5811310f60df44c581df12c601d4027800082270c2c0f0837303f602fc018805d129e013c1058566806b01641cd805b0faa1f04089837906fe05ac3e987a1016602841ec805900ba1f24027861709b61f643e585c30b2e1692004c007001a0e6c002805b00b20d343e083f1001200d402c811308c61f1c2e3805b0f8205ac1b9804f034207ac06885a683d714741e441a1878e033a089c06f00ea1e841be87d2819f016402e87c9031a171c02d87c102d6013c2a08529084615e427e84cd016602c402c8467094213243ec4009801a0d3400280590b8e13ec003805b0f820fc40b5805d0f920dcc1cd8113019e13341e3848308ce076c17187c700ae06340048578819f01642e3805b0f8205ac059804f02721f1406783c90b5616dc2dc855908421f4c03783fd0bc61e82089c005001a01641a68007006b10ec2cc400d800a001c02f800d006a2614089843b027224b2089c05f00b21f440dc84fb00b624240b58391019601744a5804f003e00440d0811316c215045b78b710a3207ac190837307921334241846703b62e840c6893a83d7118c0f541a180be01643e881b90722016c484801f002204e449681a10642193423185f70ae624ea0d0c05f00b6242402c87d1037205ac0658415009e0dcc0d0887706fa260c20685b907ba14941e281eb96ba24ea0d0c05f00b6242402c87d1037205ac1c880cb009e01bc018852f094a06820dcc05d00be252c10f81a183be257a089c0b300be01bc03a88770bc6260a01ac133000900360028007001a04cc02f8447003e0044496860d00be016c484816b082a02bc1bc837f079e260c43b8075072e054448d816500b2017c3e880c700b6242402e894b01620284027828f054a0aa414e825112e2257c13681ea801b001c20a800500be02cc05083d502660de44c1865107d210341fb866b00be0ffc0bb891a800b02cc050805f003e0044002800d063e0c8c1bf803512d223742bd805f088e294c1758151142900d6002801f0022003418f837900b2001c20a805b006a1f343f2884907e20bac3f784110cb100d601a8005003e0044006831f06f20c8c003841500b6191c19983f105d6)) (q (ReplayFast.packedGroup 6 0x1514071805d02160d341a58a9f14c62a2c10f810e8217038c0648033061a14942a28b4f069a017c02e801f00220c8c22f810b0bf605540a788c303d62822085c0c9069a087c0ea84490306042c1358561023628f20c1c34d14ba2a1c087c563031a0ccc5d0410b816202bc00f801b059e0b1c212850705320f9c27540fb85520212065c0590c5d03161bd87b480cb0b74158405783be0016004800100b6016400287e501c6015c425838f019605ac1f8810b106a01940c18373021e0164002800100b61f940718057109600241c78349108a032c0b583f1021620d407d85470a62098c02e881f0162028402781b7078a205c0c6841d05ea21241be82ed0f620314041851f03fa135c12841b780b2016c3f2805d103e02bc05083f503160b9c13a884304da184a0c1c059000a000402d87e501c6015c4258009071e0d2442280cb02d60fc4085883504c6007c008831f05da0fd4592410f800a0164004805710960d24422806f0be61ec41b983308217016402d87e500ba207c10f80d10c35032e131800500b2002402b80cb109503ee131800500b2002402b884b0002016c3f280e30226032e4268443042e1952032c03d03ae205a02bc05900b6001400080f900ca032c2a6854f0a2e167409d800900b22114178805b0fca017440f80b3015e028402f844707b2185c26684d704060e7423484ab00ae13f41f885c91099032e02c800504c6111c050805d103e016c3f2800101c6075442180af05c2062a032c00100b2016c00287e501c6017440f800905be1ec401c80fb06e60de4424839505ea042c2a381d50196210c0b180650fdd042e037805d00b2207c058804f003a1684298841d01820cf40c6882d090a205c0fa81fd0412020c06188348197001402c800100ba207c02d87e505be1ec407d800906f2055440180cb076a038c0ea811110860fc4426828d036e0fec1ee8065082503ee05980a107aa032e2238262800b032c06480bf00120d341a5800515962b1416f88ce800b032c06380bf00120d2c05980a101f6136c1eb83d902160dfc002410b888e22a207dc0cb017e00241a680a10022145447040cb800200cc18685250a8a00241a6800100b6032c13180fb13b6038c085810f0886044c57a410f800200241a680af0036060c198810e830702bc00d837d021f23840a98b25021e2862085c00100120d3402d89db01c6017454d85270a4a00cc027801f00222bcc03a82f500aa03045418ab108c60c84085838481f7032c13185270a6214942aa80010066002405980b10142017402d801d05be03ec4dd8889088e0f541ec861706e60de426684db13ba020c4ec89cd073a11a411184a9090e07f424281f5138903ee29385430002038c01980fa822705ac1f88110819714942a28009069a0d2c000805b15ca275407180cb088e196c52883f10ac5032e004834b00ba2a541a68ae50a5a146c2928555169e02cc05880a100be016400e83d90c2e133426d8203158a0e74234822304922d8c25481fd0b362aaa004c001016602bc050805f00ba00240f082db152e032c29c8aed088e0f6430b84cd09b62bc45638223019204a4296851b04960b4c0c5410f854a051a065c00100be0b6c00481e10066091c57680cb02260b6c004800100b6017c4eb80e3006607841238aed01960b8c2218aef02d60e4411482b3030602840088545021e09ac108858500ca0aa450a808502a62372108c05f00ba2a5c02c804f003a090410f821085c7002416d805f000200cc0f0805b13ae091c57680cb01c6017454b8059009e00741718aef02d60e4411482eb158e087c094852504231564039806f00e22ab446e8a1503ca08441dd42eb85b60024000805b00be275c071803303c2091c57680cb05c62bbc0b58391045202bc05082e703150ba623f83fa8453016c02f89d700ba2a5c027827515b208a413685f10a790b8e16d805f0012000401981e1048e2bb420a85ef01ba19d2123c05b00be275c05980af0142013c22382df07aa0f6430b88dd06f2133426d8af100de02fc575830d158e088c1cc85250a5a156428d816b04962bbc169824685bf0284008860485b704e40f0422584860b6a10cc1690b1d07860f0805f0f0d04ce21c81328427031c019804f16a507ee094821f0bb107860f080090002017c050805d00b600440fd84490416053c171834f05be192c5028a21010e02141be82130432289450689ff00ea0e344cd82250ae50b8e02f88f303d6289a16fc05f003e00440bb81eb081223b41c2860c83f7078413181fb0002017c16f814f144d0b7e09982870c1507ee00480c700be01740f581fb02ba082c45f81df11aa1584135828b0562087c5c888e4856302c4057829d058d098e00080f900b6016409d420b82aa00020fdc00100be016c0aa888c83d702bc050801b002218ec04241e1815e017c02d801b03c205740ad815f133600c44f041e180120004057805f00ba016c00d815503c222fc325888d028e0a7414f88e502b223220f0c0a10022021c1bf837b01420044042814f018e00cc057805f00ba016c027801b042608641548147144a27fc5068a21140a266c1798b5d01c60304293413388760372085c0a10022084404240c180e6064420e4065815e006c018c29d028d002602c805f108e04e4000805900be202402f805902aa1edc05780a100be) (ReplayFast.packedGroup 6 0x15c01b805f007e003c04a8099016602841ea837b00b2026c1ce81550c2e1efa04dc0b301420f541bd815d01c6017402c804f02aa1eac3d7821f019a14f416e826b056218ba04cc13900be0254007844107ea026402c837b01360e6c0aa87bc8137016404d81550f5d026e071805d00b205543d580cf0f7902660508011010e02cc00f834106860b7432780cb089a0ac4205827304de13aa04ac00f01c6028402e805900221ff4400821f012a1104407816b07360fc428f85a906f6021a04ac2dd016602c405780a107aa185c1bd80cb02ee0a741588409059a09cc285400f81c6016402780c505e2003c04d8099012a0e741cd832f01ce04442a685870322068407d8811021e203a0d0c0591082043c41f40fb80ba016416a80fb030e20ac21c86168323016442d8859021f110430b40fb816602bc050805900360b541368215030e0a3c21c8155029e051c1ea837b0f49031607180b30142017402c804f1046201c41c8851043e057406682d501ce061c21c8155018a0f5201fc009001a00dc02f8057000a04e400080e300ba016402780fb021e0e5417a800f1046201c41c8851043e0574066863e801f038c02e8059009e00fc00787fd100a07542a3841d031a03e60ed87fa801f00fc071805d00b2013c0078837103a07542a3841d031a076c40a400f82ba00fc07180f9016602bc02e8059009e0334007882109f60b54110811301ce0fc40c388290872187c1fd400f819a05740718059009e087c5b0853d001e09b40c681db1031043e02e8059009e202c412883b10aa0574066821f05aa09b407381870a7a10e41ce861710c5042e14d820e81f700140068001016202bc16e810b021e028400880fa821704e4085411382ba033428f410b85ba032c14182b0819f05ac1f880cd043e147a02fc07100de01cc05780590036017c3d287ad053e051a02fc07100ea028402c801103d6021c1bd87f4806f00340048059006e01bc03880cf03d61fdc1a487f0806f0024006805f00b2015c01b821f000a04e40d080cd02ba0004071804f01ce01940898005027200340d0805900ae002401b80cd02ba0e3c099810b030d044e02c804f10ba0bc401f841d031a1732032c54700ca2e0a085c059001a015c0048037000a04e40d082d50216033c02f821f019a057400080af0142013c00d801102260d24428814f010a1fc40fe81470b3e0a3c417819116fa2e1c29f41138272068416a805f043e03340ae80e300b2013c42e885705e200fc0898b83018220cc02c801b029e167c3fb411385a602c405780590ad2043e14182c682170034002813904160682073c5570aa62d5c2ac8065865e044202fc05d00b2039c411400d800a04e400480010696003402f806505be042c0ef8a4a8217017416f8a4101c602cc050804f019204a410f85250a8a044c532844107aa185c1bd8a6714c207ac15e816313f1019602f800d00120d2c0008033000a04e402e8065148222940ed81e1017e28c41b981df06ae28fa032c00503be017c0068005027200240008065021602fc06488a6821707841bc83730272038c05980a1021e04a429285450226042c0db88b5099a11041ec41e18166028400f80110c1a0f52085c1290a4e14c4019810b0105043e01980e3009e229c08781db146906de01980e30252087c292852d0a36092408588b103b601d417a80551145042e07181290a4a15140ea8033009e006c087820102a6076c51b8a330b3e27c2032c05f00120d2c0008033000a04e4071804f115a02fc08781db1471017e00680090696000400280b30142013c02f81e102160f6403284db05be00040f5814f1421019605980a107b2013c0f0834b00ca136c0aa88d280cb031c01985af016602841ea837907b2013c0f080e3015e044c2b681d50bde09ac1fd815507d206dc218841309b6019446841b789b6236a085c03301c611040858155036e044c0ef88da8217031c16f85af0226199a02fc00d00120d2c000803301c6017402f8441021606dc08982df154106de06385ae8217000402e81550ee5017e02f810b016602841ea837907b2057402e861709b6080c0db8155117506de02e81f5036e084a101c39d072a2a920fac06f00ea23020dbc05d04460554462410b80ba055445e405f816602841ea805d06fe07ac0a78a02801b00240008033000a04e4085805f018e06dc006830d069a0d2c02e8a9f01c602cc05785250a8a1524089856306622a9c195832f06e60df42188aa307fa0d52006c0c706960d34019804f03c2076c186800d009e07841a6803301c614942a2856306620cac1be81df15ae29f403a805483c3057406380e30252087c2928b6f0a8a2d3c2b18333065e0afa0dbc1db01c60554063834d016602bc02e88c311722d742928545169e044c2b181d511ee0ccc47484350bfe142447c410f80de043a02fc34b069a00cc071805f00ba013c3378a47036e22cc03780bf03b628f4087c18d021e2d74195852a836f06dc0ed8a3c836f01745238033009e0634198837d03be29bc527807505ea14ac094410f831a01bc05f8b5d0a4a15145a7805502220cb404b8ba082170fd41a5834d0272042c0ef810e8307191c1998652821f00cc050805d0022293c5688a93018e0f1453e8b5d031a149c0aa84a311b216b40cf410b85160fd409c81db019200cc1868525169e)))) (q (q (q (ReplayFast.packedGroup 6 0xecc03a4187875a031c1b84183805e15c20bbc49d023505b6053843482cf0eac1a04163802e00ac18f416180ee01f404f80ad0ba9057e1e8838482bb11440d284648137100c20b809a82530d4c094415b86a604ca059c0b3070d056606c83d8829302e42184133882e026c5874129883e0ee4200411b84861342089c2f904c9044612681e481cf1204073410f89c604fa085c4f501f7115c27540f9883e106439e40e788fa1aea062c4a7018a17ac28040e589c2143a06ec4f504f503461e78448819f093c5cc40cd89da142a065c0470119031e1828244818b129c24440c1860e117205fc1850e5502f61d083d881670dc41d083888163000431c40af8b060a5a050c1790599026e2d8830281330c1c1b840978b8a175c2674095894213fa048c49f094e1c32043c2b70db900c6018871080eb13b4287407182de062a032c237098d017e0bf811880bb177c23d405b82d2056202cc22703d1002606b800880af08d40854055846607e2028cabd15720d2c419404f86da0d041ee82f907dd00fe1e0843c807b0354042403789d209ea01ac0d9011500ce018870f093a1c4a018c4a1093e1c2a00fc3dd081d00760bd83268037115c0164011859a0144163400f88b20d74249400d8066152a005c4c10172130a004c20d000b01240424001801a0014004800100b6016409c800b06961f7400f805900b6006c3ee400b800a003c09c805b00b200340048001001600443ee401b82aa1e8a008c059001a016c000820b003e1e8a005c13900b600cc1a6800b03b626dc4d780c716ba149401b8b4f00b601744e0818d043e2e841968155112207ac4cf807101ca0152005c03300b602cc050805d07b20f5409c84cd06e6002c16f8011134a22040ef81db017e269c4d18205043e0ea401a401185be076c30b8011018e00cc02e805b061a14945a78155110a14d444a401180b60554441400b816602841ec84cd00b604e4058805d135626f406381df0c2e273c4f5821f025211a4292852d169e146c5b185ff0016271c4d9810b13bd003e006800500120004007801d0882111c05880af00ba016c00880970122006c0ad815f02c226844f289c303b60a7416e82c7137209ac08d401b80b602bc00d89b102ce05b44ca8031135100461a580330882111c02d805d009e00444d589a513620b7c0ef839b1102269c03780bf043e2d4a008c34b0882017402d804f018e0554008803d13d226f4445839b03be07ac4e78999043e04a403885d8807b016c02e804f05be0de44428893111e077c1cd807503f6221a008c0a100b60044043861111150076007844700b6016400680010fba00f400e87a2807b016c02c801f83d600f200ec05b00b20034007844704161f72007c00d003a0014004800f003e000201ec14f0fb5007e02d805902720fd43ee83c50fbe007c0ef87e2803f016402d805d0fc2063410f801f00b2016c02e87e1031a00f405080110ab605540cf85ad0f45007e5a78ba108ce060a00ec009001a003c02d8005000202c402e801f00220074019834d138204e44d780c707ea0c7c1e28373136e06345ae85250a4e15242518155033e22440fe81df0716274c4f681ff072a0bd419e859b139500de0ef89d2801f016c0dc834b069a279a006c005001a0fd41438608801b003c0028139001a01643b3400f80120004002800d001e00dc01f81330ca900fe09c8059003e004401f832306420fd41b9805700be0264430880d00ca0334142406581c60164142815d05ea0e5403a80b3015e0164027821f022601941f885a1012a219204cc139007e007c008832307ea015c02f832106e6038c05980af00b2013c16f87b90f4e01d41ca82f503be05743d780cd043e044c03283f10b421ef404ac0bd06a9017e02e8059104e0b7c3d5405780ba016404d803900fe038c05980af014201640aa880d10160f641ca82f5099a015c0ef88010b52017c0b5816302d2203c3f68805086a025427e85090b960edc4084057843e08ac40084d9102100fe09c8059007e015c01f813903c20c540ef805d00b2026404dc1550ff9026603f805902aa200440585a9043e0e5417a805f02d6203c2208614812b0164027801b0182167c3ff405f809e055401c807f00de038c02c801b0a7a019413680c1100a1ffc2cf862e807f04e407180b3015e017402c804f007e0b7c0f087b90f4e1eac1b98075072a0bd40ae81df0f5e033410f811300ca0fc42d087bd06aa110405e403f8272016440687bb050a057402c8861072a01d402e882701c6013c066821f0226039c29e83f104d609b44328857007e10e40c3814f05a60ac43fb403f816602bc21885ef07f60fa40f58412806f003c0068005027200040508059003e004401b803f063e0c841fa805f00ae021c3dd405f8012017c320863d07e2037202fc3bd077e1974339833308e619c202bc155101900fe02b800f06fa00dc00680050272002402c801f002200fc03787bb0f4e04cc2fb83f5064617d419984750bf100fe007837d06e600dc0068005027200240008059007e203440087a7071e034402f816b02c6203c31487ec80bf00e402c805d0ffa087c027852f040a03e201fc00f06fa00dc0068005027200040718009015e017402c801b04161eec3d587af071e087c08983f10f7a18bc2048148806f0de40f0400f801a001409c80010012) (ReplayFast.packedGroup 6 0x25b4153800d01de2864157801500720d1a00ac2af054e00340778a1912da005407882690073034c0a988e0802b0a9c00680ef143225b40a78a5702e20462006c0391596003406a89db054e0abc1558067007a2dd45418269068e005442584e30376286401d8add02e60b241e28443079100ee172852516e6032410c8a9b00aa2ac40c781ff00b100e600680d513b60a9c4b68b3704d20d1c15782ab04ae085c558856f15ba016c0e88a9a801b0354153896d11c200341348259037600ea006c1ab12da03544ed82a7001a2b2c2c881cb15622a6c01c805b15b900e60b982e7045e0a5c163825309e609ea006c96d11c201bc4ed82a7018600340c980550b120d1411b8a9b016a086c56e8af702d209b401c803b82a6286201cc96d13b6038c153814b04ca0e641cf820a801b23844b680d5001a2ac4100896d0072030c299808306e603540a98a19054e06ec079816f029603d40148015043a01bc4ed8053021a2bb4113815500e605ac57a840915e600ec57284610641055606a82ab005225b44ed80e3054e13ac0aa826b09e609940b4816b15ba2bd4221858a844f0e6c1ca820b95ea102457941559562014c0aa8add02d2082c113839d07362bdc2828af482ab0b24163823d0a0e02e424a83410819043607980f50052018c0b283af08d500365b78137001a212a06ac96d14ae03540aa88e081ab0abc5ba813a81a7011c04280d514ae25b415380d313b603bc20140d381aa034c086813a8807053c50c407380e608745b0440188061002002c385000a0e020d2c141034911be27984250a1d0fa603681e485c30fa423841ef897207ba009c01305c111a60b983c888cf12ec0f74295856a0a52231c35f0709117e23283570539115e15982bc857301840e4823b051908a611482b888ab03cc0a6444788ea1aea222c3f707ea1ae2220c0f90e910d6e07f810500590bf61ad82fc852f08bc14b4065875a0192148c0d90521106e37d870308361c02194c06306520e1201bc4e1006d10f63118aec8877106c28144358d7e0fdc356413f885604fa211c44b067d10860bc814a8093012401e441d89aa1442205c31d064601241c2440388061d6c253875e8807127c250875888031d743b1849d0ec10ffe24c8493046e1322181c04b060508e611c81c8834b0d4c0d2848887fb0adc5bc43f186be00721f6c147029a05ec20643e9805e2cd21eac04906750f262e8850e878f0e841a143c582e6062c05282c68527027c054818a848b122c2c082928217094c122810a877700bc0df43b983f213aa16cc2b51626148c16c43b781f21d3a1d4c02b03e607b411b800e872f0d7c2194391895e14321c7c31707dd0a061298281071b040c134438b80520d0a1bfc453089a120a16bc33905ae124a1bec35f09310dee13e838686df139c26f827686db002c26483ad09310d5e226846486ab1104218422780e6089c5b0404d85f6013219ec11704f10b8e042838885770b8c3c04087810e1bb215cc6d10dde0ad436f422984521b2415d86d484530ae415b86c48417082c344868d05761a4a105c2290d160ad434740ed81da082a16ac5cf05aa0b8c49342d585aa0b8c4ad4331884e04fa197c2f906450cb61e0843e8657079c03e807700f601e404088cb112e0d4c0a08620861b0c541264221815a02a403e807904410c1e32585a2800702ac0548003058d0c1603e807b09310c0e1f68322800f0c54003833e81f713c407d42fd80520f8c15ec413057a103217bc07b00fa02220d3c451034e0cfa148c37f05210bd60e481e4803b104c00e840c85e3005c4df42e581922d72115c45304550b8e17882e305c90bce1e7838085e3055417241e189c20782176c00b098a0ecc28742eb85d6054c0a788ac85d722740aa89f885cb22a40a7889885c7054c4fa42e1804a0c8216fc44d043e2e6a16ec19703e50a8e0bc82a302c90b6e1d585dc85af0bf419042d3832e0d12167c0a3016e0f5a15fc1470567005415942bd82f6051a159c0290641059e17c816685630d7c209429f884a103a14ec4e5081e104c183816685370eac1a1429987b20d641c3415782ae0ad42a885e90529025e04b8488852f05cc2b2419983ee07cc0cc849280cb1244032428d889a1252142c4af0929082629d820884e7137c13d426f903e11a4423426580a614f20ecc23103b101d6276850b047a01d2131c4b505c9096e2128448849f125402a8470849b01dc03e8386849701e403e84128493045413d424783020b32105c20b0de509161298444848312c424a40c586a60312119c315071108b618983df07dd08ae2568494842701f4109422985720adc3434223845a07da110c4350821087e11682310929085e11681f2842b064c0f6421385f200b2108c0b903e5080e1018684841b0c141a140f981f21cec20d8742836f028c0db420b8dc60ad43694209856e0b5a0f4c4f503d613aa076c0ed03d1017e02f813a840b029405182cc84071a8c0f386be83f7126425881f283f3095c12c802c83d7096c0f541f5814a029c26541eb84ba00b20f4c6d705761b2a0f0c4e904ed077e27b84ea81db0ae415b86c681d703ac07684ea83b70f8c1a041d5838609ea0dcc2f7037d06de0538436834b14dc58b401b88aa006a085c10b0059068618783ee833f068c0d7802c831b01d40c684308323073c13d418d8b6a)) (q (ReplayFast.packedGroup 6 0xe3c11d8394830711e40c1429985320e2217ac33504a203841c4428385560a9c141847f07ee0b241e982eb84520d6a04ec2eb013a06fc05c80a700560bd21adc35b0e610e7608683ab00f60e3a141c2ab054e0b24157818304d213a42718259073a0524076844108ea1c2420183ef05a2013c089c2bd07da054a027c11302ce0a0c027440388061ce21cec18304d2096412b84e709c613a415582a7055e035422783fb0906063e031818f09760fbc1068043073a2c7c11581190275113e23a835705720f941db80430897087c0f24441801610043ce4183820e0fea017c02f1666060a21fc41b04620bd411d81e4834f1cdc0d386da887b0b24204443783620d5a219c45906930ea41a4442f87fe02e41db441b814a029c26443ab8016043424780ab0755106622c81fa846308c4128436783ba011a184c3670611055e0a0815688232164581834d160d10263c6822d0e5d0d6e1ad879a880f137c0fd440583ba0baa201c3d30e3a2ad41168736846f126411b8492873f1c741cf43e586ae083406a415381f206d450f897702a623aa1b0c1a107aa0af41b0804e87c70a4c2e943b9816a028c17a43b189ca0c1410042ff801603b42008ade84ab09540fc83a907710a8e2b883b105fe02e415141fb83f6124a16bc20d03f60b5a1eac029075d08ae05a80a304a1076605a80a303e608ac24a81c903b2079217ac25105e90e5e02a81e4842302741088396878b0f4c02343b989ce0d240fc43b783e60e520d2c7290db6069438d43af86ce0af211fc1cf047d0eae22c838f166613221a4c35d093103e607c83b70882105c3a0430782c20432019c31d00650bae175834906960d3c58042eb95fa21441a68af882a30c1c318834b05d61dc41d5815112310eae495834b12590e7e38a86f507821c121a4c8530692215a1cec46d03c90e5e03183968737018c2c983388067011c06b4031806600c21ccc357041a02221cbc59309350e561b68494846f08dc0f9438f892a125c03e810c861b012c19142c18c6e18b430e85fd065618ca136c593061104d6090827a812313d45cb403984da106c01c8706806700cc0484047887a011c2e0884a819b04d42c980cc845b1b640f386948123024438b41a783ce1a5a06cc3bd0e41011e29c8349108900c60188712800f001c1868315045a02cc0238001034e021405380d906e22ce207ac23509e60b0421280f502ca0eb41a081db0052051a160c2c108dd0cfe11d850c81ff0c34003833f01fe041410d437583620dd41b441a9861a041c0d44369850e0da21bec25904ae1194188831900590b7618a836a83530c5416e81a103520fba1adc71907821caa1a9c31303f10b7619f830d05ba001a029c4e300a50a7e1e7838883430f7c0d0421985ee0862029c4e900a60a7a141c0b705050cf627483e107be067c13440c981560322180c4e90342095c080838f03f10bb6234850e82ff139427384df01ee05fc0be850e85cf10b417741a987c206a2029c42500a506de0db844880a7014c28742e580e6051420942e1858a0cf2146c28d011212f41a142df858612dc2d94139862604e216ec44f08a2040209cc44b063604e216cc3ab00090afe1e883cb0175062e05380b7031508d627982c5046905b60b680048547066424b428386d60afc00f416d814605b20f4c3dd09d504e610081e8821304e4093827a82030424080425d87020f541c240e981d20532080c1010059042e27a81c705060924150810a8493097412442a1835e0a0214bc367092509b620d8419083e1bf2135c1dd0275065e0f380ae8293065c0f640238966052401141cd88620f22057c353028202bc20240f3839a04ea069c3910a16034c07941718972114c0f784f102e10996176850c81af035c384418d84860b620c0c149031a16d20a4c18102920b1a0c6c4ed0a120bb405a818c84c7112416783c882e7029459040118a2205cc008424f87ea062a11ac4290a1d035e1fb86f680eb13b4066807501ae0f22117c4e509d20b8206bc0b70989030e06b808a8003000406140838002020a039c00100e5089e000835a802b000400a40cf8002033a00dc0010035087600083b882170004085404d800201320f4c00103d1086e00083008433000416f42138002098a106c001042507e600081f883d700040f5419f8002067a105c001172505d60008174835300040d440bb800202ea016c001005908060008b1483af075c26e416b82d612620ffc425066d076e212829f03b610420f1c4af06be0e5c324819909be08d41c841d1895e2eb428584e109be13cc207842f0509072e257842501ea04945d684e109e60a14217829e82cb059420841ab89c6139c12b819387220d14142418f88a6093a0b8c063049d034e11a819901a60b4a079c43301e60a120b5c4eb01a7138410680d30af905a604682d1008a0fba0aac08d05a2011c1ab414f86be0df41518410824b109427284df081a123407a410d8002049207ac4250a1503ce22c829a81e3148421f40e3869629aa058c4e907dd0006058847f000218d204dc141013503562498499046e0b72069c40707560832064c0a9054e0b32061cb1507dd020e275807387ca0f8c016406f8a1a10da02dc333060d016602a8b4104ed014e0bc82a08077028c05b83d88073106420b86fe802b02b41b284110826078c272849a801b) (ReplayFast.packedGroup 6 0x9f40428381014e0262004c04b09d603ac0cc81c3024e066c1f38065001203842314055836209fc1a3843700960a9c08380fd02c601541cc40b789d2138c06a82f900a60d0c16d80b70791070610681f3097e0ce2038c107068e068c0d082a104a60aac100819f022a2e8c0e083d100e107060eb81f500e301c413540bb8bca0f3c27982df046a0cc419d83810176031c0c4825b06e103de0648073014100de01b80f7084209d20dec3210566083420c41bb80e60c220c7c25304f62e140c741b7804a0c8c1264199821a0d240164125825e112202ac055068a085c092827481430284123840e80f70e3c03d810d052e00b208dc34709e60e442ed84af05be0a9c12982ab0542041c07e838f0236015416981990056009c1f340d38152068c15580d2832b12bc1e783cb032a0a1426f83910bc2142a0cac589068a02d42188bac81a712bc0eb8193036e034c0ca84df08320a141b18589016a0d541a28510836f0f3c1fd419581a60f1c203419383960fea013c5db03a20d9421680cf07d202ea00bc2a7095e0aac0888017004e00ac12b845b071e09a42498055025e04c40f2833509b60fec181838903960a6c2244111854e12bc0c98269020604c407e838f00aa04440f9419389c6139c0c9418f84a609dc1558347054e2dfc093416d8456088c5bf836f0335057e27982c3038a09da027c4a1009d053e0d18073075e067a096c10d023613ac0158b2a824f09ec092c11d03c9046e086802d018e124c24c84bf03e5044e19e800109d62cf40ca40c181820072026c5df03d20dac59e804c820313cc1008001009a04545d18279058a052a07cc3dd07aa177c05482ab09e2114c0f4825704b2040415e819f031d03b619381bd059e096a069c4af01a50396212812503fe053c07240c58ea61c7c3a88757018a1d12071c12d0cde0d3c07140a9850e004a027c3db023500ee0278456802700ec23e8012800b0f3c1c4832f0009004e01d801309021cca049c2ab04d213a427184e704ae09641a4830501aa00b41ac806b03b2033c0f2806104820722009c03b09020fd4009810705560a9c04980a903ba09a2054c2c9060203b41f1409385560a9c01d810708fa1c240098043062e068416482af02da06e427b8021067a0c0413484eb0346067c22e8229012602a407c8127009203dc0af807081f304ec07780f90522173a07cc1b501f102a61bc848d03ad008601082930275010e126814c802700ec083847d055e0a9c15580a900260bc4159833d07ea0fdc089847709ee0654273825f05ae03540dd8043036e04ea0ddc18b176606ec00f85dc836f076408c411385660b44164804f01da044a054c10705560534058809f01520084127826a832b0134134416d88ee00ea095c0b107de068c0d783b0817b116c1ce4065843e094201dc0bd00ca06c401d83f90905037e19d80df0639019601d83f9017a0aac15382c902da019417f406986360d4a032c2af054e01a4226806504d213a4271825704b2113a032c069089a02f401d82af054e0aac032833901120ffc20d823100aa0e9c1d981e502561122032c04b04c201a40ef80bd00760abc15382ab05f20c7c1bc835906be04c422681e700ca12540ca81f103ca08ac1058b1d036d0196032836d0382066a0f3c44d0572112c1db41df817a0dfc241830506360c4c0fc826907d6077a0b6c0bd05560a9c164816d00161004076879c8307086c232416d817a10dc241415386f60e02034c0690e6502c60588268829b0cf41f7405f80be112205ec0bd00d30fd401dc2ab054e0abc03481a3036200ec0f6814d07ee08a421e414d80d206c415382ab01da1c243aa87570e961cfc1e1843a813b1b740f3869a80770274034825f035e06c40d18267055e0a9c155814d02a600ec19d80df8646137c1a4403b80761bda06dc39304fa179a01dc22903ee0b24202803b04fa0a641c980df01b6052c0a8415380d202740a681b107ee120a049c35f066e0b94049816c829b068c15382af08f2114c11b835f07f606d403182ab054e06c43848161035e068c13382c900020de411480f981f20774208409d80d206c415582a705920f4c114835b05560a9c15780690362027413381a3035e097c0658153029a0c8417d84f90905053606583ef06d600041ef83e1029a02b414982c10ae207740a84153855e0a9c0f682ab059211e438480ed08060f8c1008001009e0c8415983ed06c2054a04ec2af00d206c41e981af0346099c15582a7059202740a4818305d507de15184590421060e1d883ee82930c84159820d08b210ba04ec1b1035e068c13382a708f2010422983fb00020acc106849908ce083a034c28302c2027413484e706fa027413484e305060584180806905560a9c16482af045213a40a48408817b11e423a873280d30274134825709ce0a0c0b082af054e0aac12a8069017a10fc1db8495043e0e5a05ec28302c20274134830108f20fea034cb75008601a414c409d820e0ba411d82a7020e0a0c15582af0452027418683a90879027614182af013a2dd40368389017a0e1a04ec2ab054e060c08382af04520b240fb809d0ded07de15582a7020e08ec157822902060a0c164827d070e0e841ec80a503ee102211dc1310506060c15582a7055e041c08180fd0476058408681e5043e0edc17a802b05d20c3211dc061060e))) (q (q (ReplayFast.packedGroup 6 0x1274122402581ca0fea00bc013035206c400b810301fa0094232824d0435009607481b9003b1b6c39a87270e521be419981410efd005e00981b106d20dd427484e309ce095c12c831106320f940754015813a1e443b4834d0f1d004e1538287002e004c00e84ef08fe009c1298015004a00cc0d181af07f2088403980c1010500ce0138287002e004c00e84ef04a6005401282ab031e070c0e282a1024203dc13c4025802613bc12982ab068e068c0d781cf007609ec27580ef053900561438017003a009c00a8267002613bc2408253055e0aac0c781c5008e1394050812104f100560138287002e004c129801d09de0eec157847f05560d1c01981a3035e032c01281cf03ba00ec13d827701de081402b8015081e2ecc0a880d6803b005c0138287002600e400e873280a3047413a403b80e603240f0401d8542094c0d8836901fa014400e81428073009c14380170026094c083803306d200ea018c1a70f2500be1298347034606c40d78112804f009c143801700260154037825309de04840c84027850e005c0098055090201a4037807b07f20f4c15580fd054211fc18e84ef04a6063c0e1802f03a604bc01381b50016038c01c803114e9015603480170556015423e801700f601a420081a50e6d01ee083806f850e005c0098253055e0d1c065806f09de073c13d80ef02120aea037c287002e004c034834703620aac02ac055018901a60378267050e005c0098281050e005c009806f055e01a424084ef031e011c07e80bc80d30a1c00b8013055e01a2037c2ab002e0a1c00982af04a60d1c0d7806f00d301a405b406f89de073c13d827700ae05f416680b9047a0e3c1c5849680d3005c083803280ab021c3ab4047838607141db4033850e004c1578055068e068c0d7812b037a052200bc033050e005c09880cd08fe035c083831d07f212041e24017855e00cc08383fb008e00cc00b847d00de109409283cd02f2076a023c033020e011c1fd405188be119403c821a803b138426f8465003a058c10640478066005c02380f5016613cc12980fd020e040c0a184830362060a023c017055600cc0838051015d005e1578016804f02fc3734017802e11fc06b828709020fe41e980cd0066041c18e8131008d005e0198017004e13cc12980fd020e040c1438657021a020c030c1c30269009e00b803301fa041c0818287055601a425785db01a60e3c03d810d00c207c4013849280d3005c019810705560fec028c42501da103c27081cc802f00cc08380fd0206005c12984f30cae04b200bc0330206041c07e8051050e005a028c4370112058c0e04033850e0abc019805104a613cc0af82a1068e0da4046806900761ccc24080cd03ba073c13280d70676092408482c5028e0542034c03300a2094c27982a1050e0d1c0d1806906d2035c1dd833b0e6612041fc81dd078901a61b48287055e0fdc059811280a300cc1578069011600ec053848107f213b406680d7063a0f4c05a80b103ba1cbc398872b078608b402840b1814e00cc14382af09da02d4034808b00760fe424082ab004204dc373872f0e5608b40c28784813b02743a940a7806601a4045803b0e6500861558021055e09a4271825704b207241dc81e502320f2409d842b02e605d201dc3dd00760daa045c1b106d213a427184e704b2119415e82f90682059c1d6850a80df1c7c3a986dd0e8a065c34d406985560abc034806f0e660fe427680cd01ae062c051804b0116077a03ec06b03f101be0348287055e0aac23f81b106d2138c273845508ca0b4405383fa80d300cc1558287055e0fdc0e580b307ea055c0d8836900d202c2019c287055e0aac019805500de044403e8481032501f60198111050e0d1c0e781a3054213cc1298249172e053c03d82c5023e01f40b24111850e00cc157805500de0d1c150808d04a613cc02580b7019a07740e7831d01ae04240a840b780aa1cca037c2a109e6094c03781e703d101be129806e80670a1c08880b703b2033418e81d1006601ac0ee826909d2139c12b8259049606ec0164033850e05ac0ec8481019a0f4c05b81110065074614381d9016e035c088831d090205ac1e980cd06ce07ca0c5c18b03a107ce14382af05560764276816b0146022c02580b701ae044424080cd00ca04dc0efc72d00b61c920ecc16b02220fea032c2af055609a427184e704ae0724051806503c906ae15781ab01a609a20b5c28707f202dc08882af002f120c0698016816f044415782ab08fe113421b8369016e0fea088c287055e0fdc0ec816b07ba0f542ef836b05e20acc0cf8111090505ae14381d9055e01bc0d583f703b2120a0abc71f0dba1b3c3a587450d3602040ab406f855e09a40d181af03be01bc0b581e789ca116419083ee83bf138426f83ef0566083424c8493097e16220ecc43705ee01a41b44179864e05e420e41cd884a0762059c67d0c4a181c322832b0cd902be39b87290e361b6c0d380ae811310dc14682f90111029e05982ba8147028c05381cc83b302cc1314025835e0e0c1928025029d074659382ec8393072411c833e83971a4437286d70dd6065c378417b8ebe1c8434f8747032e1b82075c02d0156000c13240b596362d0428640b388860bb204cc2c704c901be0f98345016a02e425f806f0a25012e0a5817902f6143a022c0b3008a) (ReplayFast.packedGroup 6 0x157c00a804107e5013600f80030d81008e001804d004500d600186a8800f01440018053003e1a1436086a5004e090c0178007018600d43ca4007803e000c3ba804301c2023c00383d680a30a9402840538552014600186a28023018c1c0801107a5012634f80490d31006600a800b0802073c0288018808b008c02286c080a32ba400e8af0809b0fe4025c00307ea1aba017c6c1005e1aa200ec34b003901261e1801c805b104c0164047885a00b2000c2f70001003615486af07ea0ab401186a30d861a940c2800d0d610026004860f00021aea004c0090d82004c24e8447002900260fe820300261b04011801d0786133c00485d6808b0f043544043804e1dda020c333003900f623e802480770ef400e402b801e00aa01cc3dd005900de1b5802c80671034016401180220e8c0ac403186260c6c0f5402f877e0072016c02d00061ad2016c00308fe1aca015c3d315ed007606b847f003900a607f83fa804f1aa40408684804b000c35d40238d7211fc35b40218d3a127434f401f8006039a00ec0030d4d006e37981850e9d0066137884e802f000c357401580061af2009c0030869003610483fc800311d4226831501fe05740d9820100020034113401180c60ca41c3400f873e1d3406c8714801b0c3c007835d04d900262e2848a800f0e9c1d28510800b0b740034003854e001423c80090026000c1fd800507ba177c085400980220aac15780090026001400684770eaa1a6c04e874b0dda1b743678185031900360018287000a11dc07c4003850e001415580030152094c27a81c701ba024408b80c9059a042c05c823d045d000e00880030542094c1578013050e0014083834708ee068c080804102c202ca001c011050e041c15782ab000a004c011800d00f201dc04f80ab000618ac1498014801b0a1c0098107002e002438482af055600140118019060205ec1e9871d001900660838287067a004c00482af000a13c4155826909d606bc00d80a3009605340bf82b3079210c41d282d8802f0abc0b88004802b094416a401387ea0046399800988ea00161538011001200141448019055e13bc1298059090211fc0098017002a0a8407e812104f6070c0e78161003e0bf40164017800a0a24277848104a60abc23f8013068e068c0d7816102260cec013801680330024002847f00260aac054848109da01d4008801905fa01742168021055e007418181030132029459182e28043001423f81a3035e01cc22e821c803b001414480a90022004c15580090902006402e82fd04d201f40104019830201d2004c01300120abc219800509de094c144847f002a0a8406f824d002e0d1c07e812103aa066200bc1cf0492067a00ac3f7000900461fc800480130abc00280a909da1204009828907f2058400484e909ce098412f825501aa01ac1af8064801302a4002828907f20fdc276848108fe004c1558009035e0e32004c0df0012036c0514009810a0a62002c2a7000a1ccc23e8008800b00441fa80050152004c0d4800904fe19dc0384011820e004c00480050152094c13f82af068e068c0d783b100220d7c15881fb039e03bc1394011800a02a413f8347034606bc1d8801303520abc12980110cee0662008cba3022a052c0b780f3006d002600a800903621cca004c483000a02a400a80110012100400582af04a609fc155801703da00c200bc1c308a205b40cd81e51682014200ac0130352120a004c483000a004408380130152094c13f82af055606c421b844d07360bdc188800909c20fc4074801c8023001401280a8800b0abc0088287000a094c2798013002e041c00a82fd027e099c00c80fd020600ac0db80cf005a070c0934015850e005c00284f30022004c00a810704a6016400c80fd0206099c014402b89e60b82014c4f304a606dc00fc33b003e00b4013c0c706f6097200fc02b038601140cd401988fa005a00ac25302be13cc1c882c50032046a008c287000a094c2798013002e0d1c23e81a3035e00540084019895e176c15f81d6802b078c17e804d08ba06dc0414011800a0a1c1a381af0346005c23e84f30026012c008801507f6094c05d8012802b11f427982530556035c1dd83f5005e01dc332867b0526016a008c4af0021001600283fb0026005c14381a9020e035c0d08043037e00640f185df060209a40d1819f042a013400a83d107960de417382ef057e084c0678507047d005610a85df03ae141400f8145042601b400a4019802606a40028019076a1b743a2873f01361d2a00cc287002e041c00c8013004e01dc0568270804f004c0d48287002e041c00c81a1037e035c1808269042a075c25a827116ea005200cc013012612bc0d18011832a075a002c013002e0a1c1e783f508fa0044212805304b604941348189035e019c00240118bca11f41fa83cf002204941308429084e033c26e84af0a0a061c12e401187ea0f3c15581ab004e0bcc14f8b75002200a400c803d00bd0046597837101a202e425a8010804f11f41fa83cf004e00a417c838516ea012402f40278646102c0d78b2f06e2043c1344017855e005c14384f30066009c083865701fa004c17e82a104a601840164033804e041c00b84f301d2094c1dd801c804f005c012c25306d2120a00bc4830556004c0d48017004a1b3436d87350dd21ce439b81a7056a)) (q (ReplayFast.packedGroup 4 0x2400086a48013012c01e8009001e002400b800b007200b2005c009000e1a140058015007a1ac436186c1083e013c04a400b80121a140038001004a1ac435486c3083e002c36082430252004c017802702aa1dd43bc804304560862005c4730049002601e868500161b041658025002e0c54004819d08460d5c00a81770025002e360858d002e08940c284448013090c012801702460b2c10384d300fe0ed411940058002000c36186a5056e1a8a000c00108ea0092000c0030d7611f4152804b0002005400180170016001c1568483000a0c54082815306a20024009869f0092008404b400b8516012c000800b0906005c18a80ff0022077400c400b80960004200800b051600aa000c03d003a005c0008482803b005c1fa803d001e0f4c0018483055a05540214007802e000c358801d0072007c00180230872011400382ad005b009c0b483d30eed0076001801f00461aa402886c0800f008c0268035002e10e4001801f07a61a943588051000e0d44031801d0b7a0614196401d878215741bb879f0616007401b81310edd001e00b80230006001c147804d006a1ac402880390d4a183c019802d082a011c09e803f0b7a16fc35d857f0abe0a541f983270d42010401b8031002a03ec09c40518782056c20b8133002600fc1a885bf03de) (ReplayFast.packedGroup 2 0x6000400286aa80030fdc000400588fe0006004800109fa000c0064001804a0024000804b0e9e002c0034001887200940048001000a002e0d68028800b001c3914001800210e400483730076001c15486f30036001407840098006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18501 : (runProg 6 (evenMask 217) (s18501,get4 s18501 0) p18501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 20] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 34] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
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
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  intro h14 h28 h30 h46 h54 h58 h61 h64 h76 h78 h84 h94 h100 h107 h108 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s18501 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6782,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1079,Z7314,Z1079,Z1079⟩,(R (R (R Z2316 u41 41) u46 46) u61 61),(R Z4218 u107 107)⟩,⟨⟨(R u14 Z267 14),Z6902,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u76 Z1423 76),(R Z7525 u28 28),(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u116 (R u84 Z2710 84) 116),(R Z4724 u60 60)⟩,⟨⟨Z476,Z7041,Z476,Z476⟩,⟨(R u65 Z1700 65),Z7777,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z5680 u100 100)⟩,⟨⟨(R u71 Z751 71),Z7151,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1971 u110 110) u118 118),Z3594,(R u58 Z6269 58)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z6809,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1137 7),Z7370,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2423,Z4408⟩,⟨⟨(R u71 Z319 71),Z6926,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1485,Z7609,Z1485,Z1485⟩,Z2830,(R (R Z5325 u26 26) u60 60)⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z7069,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,(R Z1761 u100 100),Z3337,(R Z5750 u60 60)⟩,⟨⟨(R (R (R Z888 u20 20) u26 26) u50 50),Z7185,(R (R (R Z888 u20 20) u26 26) u50 50),(R (R (R Z888 u20 20) u26 26) u50 50)⟩,(R u71 Z2007 71),Z3663,Z6713⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6838,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1182,Z7415,Z1182,Z1182⟩,(R u108 Z2485 108),Z4526⟩,⟨⟨(R u7 Z336 7),Z6965,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1592,Z7675,Z1592,Z1592⟩,Z2872,(R (R Z5415 u26 26) u60 60)⟩,⟨⟨(R u14 Z609 14),Z7092,(R u14 Z609 14),(R u14 Z609 14)⟩,(R Z1814 u100 100),Z3390,(R (R Z5816 u60 60) u107 107)⟩,⟨⟨(R u84 Z944 84),Z7222,(R u84 Z944 84),(R u84 Z944 84)⟩,Z2044,Z3762,Z6731⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z6869,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u94 Z1320 94),Z7462,(R u94 Z1320 94),(R u94 Z1320 94)⟩,Z2596,(R Z4608 u107 107)⟩,⟨⟨(R u71 Z370 71),(R Z6996 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u94 Z1635 94),(R Z7741 u28 28),(R u94 Z1635 94),(R u94 Z1635 94)⟩,(R u121 Z2956 121),(R Z5584 u60 60)⟩,⟨⟨(R u7 Z714 7),Z7122,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1908,Z3500,(R Z5871 u60 60)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),Z7258,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u121 Z2119 121),Z3866,Z6751⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6786,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1103,Z7327,Z1103,Z1103⟩,Z2336,(R (R Z4274 u26 26) u42 42)⟩,⟨⟨Z296,(R Z6907 u28 28),Z296,Z296⟩,⟨(R u84 Z1435 84),Z7540,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R (R Z2740 u49 49) u54 54) u61 61),Z5209⟩,⟨⟨Z486,Z7046,Z486,Z486⟩,⟨Z1706,Z7797,Z1706,Z1706⟩,Z3257,(R (R (R Z5696 u50 50) u60 60) u100 100)⟩,⟨⟨(R u76 Z802 76),Z7157,(R u76 Z802 76),(R u76 Z802 76)⟩,(R (R Z1976 u110 110) u118 118),Z3613,(R u58 Z6325 58)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6815,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),Z7380,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2437,(R Z4462 u60 60)⟩,⟨⟨(R u71 Z324 71),(R Z6936 u28 28),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z7637,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2848,(R (R Z5371 u26 26) u60 60)⟩,⟨⟨(R u76 Z580 76),Z7073,(R u76 Z580 76),(R u76 Z580 76)⟩,Z1766,Z3353,(R (R Z5766 u42 42) u60 60)⟩,⟨⟨Z899,Z7193,Z899,Z899⟩,(R u71 Z2016 71),Z3672,Z6717⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6842 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1205 u20 20),Z7428,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R Z2504 u110 110) u128 128),(R (R Z4556 u42 42) u107 107)⟩,⟨⟨(R u7 Z340 7),Z6975,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1601,(R Z7691 u28 28),Z1601,Z1601⟩,Z2876,(R Z5437 u50 50)⟩,⟨⟨(R Z647 u78 78),Z7099,(R Z647 u78 78),(R Z647 u78 78)⟩,Z1819,Z3425,(R Z5837 u60 60)⟩,⟨⟨Z969,Z7232,Z969,Z969⟩,Z2054,Z3818,Z6735⟩⟩,⟨⟨⟨(R u84 Z179 84),Z6886,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1338 u122 122),Z7468,(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2632,Z4630⟩,⟨⟨(R u65 Z418 65),Z7004,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u94 Z1643 94),(R Z7747 u28 28),(R u94 Z1643 94),(R u94 Z1643 94)⟩,(R u121 Z2963 121),(R (R Z5615 u42 42) u60 60)⟩,⟨⟨(R u7 Z722 7),(R Z7130 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1919,Z3506,(R u58 Z5981 58)⟩,⟨⟨Z1044,Z7269,Z1044,Z1044⟩,(R u108 Z2164 108),Z3881,Z6758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6792,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,Z7345,Z1108,Z1108⟩,(R (R Z2345 u110 110) u125 125),(R Z4332 u42 42)⟩,⟨⟨(R u7 Z304 7),Z6912,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1461,Z7582,Z1461,Z1461⟩,Z2761,(R Z5245 u60 60)⟩,⟨⟨(R Z515 u12 12),Z7055,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1744,(R (R Z3261 u125 125) u128 128),(R Z5702 u100 100)⟩,⟨⟨(R u1 Z823 1),Z7164,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1986 7),Z3619,(R u58 Z6473 58)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1165 71),Z7398,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2449 u107 107),(R (R Z4476 u42 42) u100 100)⟩,⟨⟨(R u71 Z328 71),Z6940,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u94 (R Z1547 u78 78) 94),(R Z7647 u28 28),(R u94 (R Z1547 u78 78) 94),(R u94 (R Z1547 u78 78) 94)⟩,Z2855,(R (R (R Z5388 u26 26) u60 60) u107 107)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z7077,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,Z1771,Z3373,(R (R Z5776 u42 42) u50 50)⟩,⟨⟨(R u84 Z905 84),Z7199,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u71 Z2022 71),Z3735,(R Z6721 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6848,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1232,(R Z7445 u28 28),Z1232,Z1232⟩,(R u121 Z2542 121),(R (R Z4568 u42 42) u50 50)⟩,⟨⟨(R u7 Z344 7),Z6983,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1605,Z7707,Z1605,Z1605⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5498 u50 50)⟩,⟨⟨(R u14 Z654 14),Z7106,(R u14 Z654 14),(R u14 Z654 14)⟩,Z1871,Z3451,(R (R Z5855 u50 50) u60 60)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z7242,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,Z2072,Z3824,Z6741⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6891 u28 28),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1373,Z7476,Z1373,Z1373⟩,Z2665,Z4654⟩,⟨⟨(R u65 Z427 65),Z7016,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1663 1),(R Z7753 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z3055 121),(R Z5648 u60 60)⟩,⟨⟨(R u71 Z736 71),Z7138,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1923,Z3524,(R u58 Z6029 58)⟩,⟨⟨Z1062,Z7293,Z1062,Z1062⟩,Z2207,Z3915,Z6771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6797,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u94 Z1119 94),(R Z7357 u28 28),(R u94 Z1119 94),(R u94 Z1119 94)⟩,Z2404,Z4344⟩,⟨⟨(R u7 Z315 7),(R Z6922 u28 28),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u94 Z1474 94),(R Z7591 u28 28),(R u94 Z1474 94),(R u94 Z1474 94)⟩,(R (R Z2770 u118 118) u125 125),(R Z5296 u60 60)⟩,⟨⟨(R Z545 u107 107),Z7060,(R Z545 u107 107),(R Z545 u107 107)⟩,Z1757,Z3321,(R (R Z5711 u42 42) u50 50)⟩,⟨⟨(R u65 Z856 65),Z7180,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1993 7),Z3647,(R u58 (R Z6545 u28 28) 58)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6831,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1172 71),Z7403,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2454,(R (R Z4506 u60 60) u100 100)⟩,⟨⟨(R u71 Z332 71),Z6954,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1560,Z7662,Z1560,Z1560⟩,Z2862,(R (R Z5401 u26 26) u60 60)⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z7087,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,Z1779,Z3384,(R (R Z5786 u42 42) u60 60)⟩,⟨⟨Z935,Z7212,Z935,Z935⟩,Z2036,Z3756,Z6725⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6853,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1271 121),(R Z7450 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 Z2550 121),(R Z4590 u107 107)⟩,⟨⟨(R u71 Z364 71),Z6987,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z7734 u28 28),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2914,(R (R Z5545 u42 42) u50 50)⟩,⟨⟨Z705,Z7112,Z705,Z705⟩,Z1900,Z3472,(R Z5864 u60 60)⟩,⟨⟨(R u84 Z1010 84),(R Z7251 u28 28),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R Z2081 u100 100),Z3829,Z6747⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6895,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1390,Z7506,Z1390,Z1390⟩,(R u116 (R u84 Z2701 84) 116),(R Z4702 u60 60)⟩,⟨⟨Z440,Z7030,Z440,Z440⟩,⟨(R u65 Z1692 65),Z7769,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 (R u108 Z3105 108) 116),(R (R (R Z5670 u42 42) u60 60) u100 100)⟩,⟨⟨(R u71 Z745 71),Z7145,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1951,Z3547,(R u58 Z6089 58)⟩,⟨⟨Z1074,Z7299,Z1074,Z1074⟩,(R u108 (R u76 Z2287 76) 108),Z3955,Z6776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6783 u28 28),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1082,Z7324,Z1082,Z1082⟩,(R (R (R Z2318 u41 41) u46 46) u61 61),(R Z4220 u107 107)⟩,⟨⟨Z270,Z6903,Z270,Z270⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z7526 u28 28),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R u116 (R Z2713 u100 100) 116),(R Z4732 u60 60)⟩,⟨⟨(R u76 Z480 76),Z7042,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u65 Z1701 65),Z7779,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z5686 u100 100)⟩,⟨⟨Z758,Z7152,Z758,Z758⟩,(R Z1973 u118 118),Z3595,(R u58 Z6281 58)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6810,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1139 7),Z7371,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2426,Z4412⟩,⟨⟨(R u71 Z320 71),Z6932,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1487,Z7618,Z1487,Z1487⟩,Z2831,(R (R Z5338 u26 26) u60 60)⟩,⟨⟨(R u76 Z577 76),Z7070,(R u76 Z577 76),(R u76 Z577 76)⟩,(R Z1762 u100 100),Z3341,(R Z5752 u60 60)⟩,⟨⟨(R u84 Z892 84),Z7188,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u71 Z2010 71),Z3665,Z6714⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6839 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1197,Z7416,Z1197,Z1197⟩,(R u108 Z2487 108),(R Z4546 u60 60)⟩,⟨⟨(R u7 Z337 7),Z6966,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1597,Z7677,Z1597,Z1597⟩,Z2873,(R (R Z5417 u26 26) u60 60)⟩,⟨⟨Z611,Z7095,Z611,Z611⟩,(R (R Z1815 u100 100) u107 107),Z3413,(R Z5821 u60 60)⟩,⟨⟨(R u84 Z945 84),Z7224,(R u84 Z945 84),(R u84 Z945 84)⟩,Z2047,Z3763,Z6732⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6873,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u94 Z1326 94),Z7463,(R u94 Z1326 94),(R u94 Z1326 94)⟩,(R u116 Z2602 116),(R (R Z4614 u60 60) u107 107)⟩,⟨⟨(R u1 Z389 1),(R Z6998 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1637,(R Z7742 u28 28),Z1637,Z1637⟩,(R u121 Z2957 121),(R Z5586 u60 60)⟩,⟨⟨(R u7 Z716 7),Z7123,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1909,Z3501,(R Z5872 u60 60)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z7259,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u121 Z2126 121),Z3868,Z6753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6787,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u94 Z1104 94),(R Z7333 u28 28),(R u94 Z1104 94),(R u94 Z1104 94)⟩,Z2339,(R Z4286 u26 26)⟩,⟨⟨(R Z297 u78 78),Z6909,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z7541,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R (R (R Z2741 u49 49) u54 54) u61 61),Z5221⟩,⟨⟨(R Z491 u78 78),Z7047,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1712,Z7800,Z1712,Z1712⟩,(R (R Z3258 u125 125) u128 128),(R Z5698 u100 100)⟩,⟨⟨(R Z808 u78 78),Z7158,(R Z808 u78 78),(R Z808 u78 78)⟩,Z1977,Z3614,(R u58 Z6425 58)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6817,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),Z7383,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2441,(R Z4464 u60 60)⟩,⟨⟨(R u71 Z325 71),Z6937,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z7644 u28 28),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,Z2850,(R (R (R Z5376 u26 26) u42 42) u50 50)⟩,⟨⟨(R u76 Z583 76),Z7074,(R u76 Z583 76),(R u76 Z583 76)⟩,Z1767,Z3355,(R (R Z5768 u42 42) u50 50)⟩,⟨⟨(R u84 Z901 84),Z7194,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u71 Z2018 71),Z3689,Z6718⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6843 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1207 u20 20),Z7436,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u121 Z2535 121),(R Z4560 u42 42)⟩,⟨⟨(R u7 Z341 7),Z6976,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1602,(R Z7692 u28 28),Z1602,Z1602⟩,Z2877,(R Z5441 u60 60)⟩,⟨⟨(R Z649 u78 78),Z7100,(R Z649 u78 78),(R Z649 u78 78)⟩,Z1822,Z3427,(R (R Z5841 u50 50) u60 60)⟩,⟨⟨(R u84 Z997 84),Z7233,(R u84 Z997 84),(R u84 Z997 84)⟩,Z2059,Z3820,Z6737⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z6888,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1341,Z7469,Z1341,Z1341⟩,(R u116 Z2642 116),(R Z4642 u60 60)⟩,⟨⟨(R u65 Z421 65),Z7006,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u94 Z1644 94),(R Z7748 u28 28),(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5630 u60 60)⟩,⟨⟨(R u7 Z723 7),(R Z7131 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1920,Z3517,(R u58 Z6001 58)⟩,⟨⟨Z1046,Z7271,Z1046,Z1046⟩,Z2171,Z3882,Z6759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6794,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u94 Z1110 94),Z7347,(R u94 Z1110 94),(R u94 Z1110 94)⟩,(R (R Z2346 u110 110) u125 125),(R Z4334 u107 107)⟩,⟨⟨(R u7 Z305 7),Z6914,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z7583,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,(R (R Z2766 u118 118) u125 125),Z5246⟩,⟨⟨(R Z518 u12 12),Z7057,(R Z518 u12 12),(R Z518 u12 12)⟩,Z1746,(R Z3263 u125 125),(R Z5704 u100 100)⟩,⟨⟨(R u65 Z843 65),Z7166,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1987 7),Z3620,(R u58 Z6489 58)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6824,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1167 71),Z7399,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2450 u107 107),(R Z4484 u100 100)⟩,⟨⟨(R u71 Z329 71),Z6941,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1553,Z7654,Z1553,Z1553⟩,Z2856,(R (R Z5391 u26 26) u50 50)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z7079,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,Z1773,Z3375,(R (R (R Z5777 u42 42) u50 50) u60 60)⟩,⟨⟨(R u84 Z906 84),Z7207,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u71 Z2023 71),Z3738,Z6722⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6849,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1265 121),(R Z7446 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u121 Z2544 121),(R Z4570 u42 42)⟩,⟨⟨(R u71 Z361 71),Z6984,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1606,Z7709,Z1606,Z1606⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5508 u60 60)⟩,⟨⟨(R u14 Z657 14),Z7107,(R u14 Z657 14),(R u14 Z657 14)⟩,Z1879,Z3469,(R (R Z5858 u50 50) u60 60)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z7243,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R Z2077 u100 100),Z3825,Z6742⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6892,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1374,Z7478,Z1374,Z1374⟩,(R u116 Z2693 116),Z4662⟩,⟨⟨(R u65 Z430 65),Z7017,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1666 1),(R Z7754 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z3057 121),(R Z5652 u60 60)⟩,⟨⟨(R u71 Z739 71),Z7139,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1924,Z3531,(R u58 Z6049 58)⟩,⟨⟨Z1070,Z7294,Z1070,Z1070⟩,(R (R (R Z2210 u41 41) u44 44) u59 59),Z3931,Z6772⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6801,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,(R Z7359 u28 28),Z1129,Z1129⟩,Z2407,(R Z4364 u60 60)⟩,⟨⟨(R u7 Z316 7),Z6923,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u94 Z1475 94),(R Z7592 u28 28),(R u94 Z1475 94),(R u94 Z1475 94)⟩,(R Z2771 u125 125),(R (R Z5301 u50 50) u60 60)⟩,⟨⟨(R u76 Z573 76),Z7061,(R u76 Z573 76),(R u76 Z573 76)⟩,Z1758,Z3326,(R (R Z5715 u42 42) u60 60)⟩,⟨⟨Z859,Z7181,Z859,Z859⟩,(R u7 Z1995 7),Z3649,(R u58 Z6581 58)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6833,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1174 71),Z7405,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2463,(R Z4516 u42 42)⟩,⟨⟨(R u71 Z333 71),Z6960,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1566,Z7667,Z1566,Z1566⟩,Z2864,(R (R (R Z5406 u26 26) u50 50) u60 60)⟩,⟨⟨(R u76 Z593 76),Z7088,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1782,Z3385,(R (R Z5794 u60 60) u107 107)⟩,⟨⟨(R Z938 u20 20),(R Z7217 u28 28),(R Z938 u20 20),(R Z938 u20 20)⟩,Z2038,Z3757,Z6726⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6855,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1276 121),Z7455,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2551 121),(R Z4592 u107 107)⟩,⟨⟨(R u71 Z367 71),Z6989,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7735 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u116 Z2923 116),(R (R Z5549 u42 42) u60 60)⟩,⟨⟨(R u7 Z707 7),(R Z7118 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1902,Z3488,(R Z5866 u60 60)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z7252 u28 28),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R Z2082 u100 100),Z3830,Z6748⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6896,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1391,Z7516,Z1391,Z1391⟩,(R u116 Z2703 116),(R Z4704 u60 60)⟩,⟨⟨(R (R (R Z464 u12 12) u26 26) u42 42),Z7038,(R (R (R Z464 u12 12) u26 26) u42 42),(R (R (R Z464 u12 12) u26 26) u42 42)⟩,⟨(R u65 Z1694 65),Z7770,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 (R u108 Z3117 108) 116),(R (R Z5672 u100 100) u107 107)⟩,⟨⟨(R u71 Z746 71),Z7146,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1954,Z3550,(R u58 Z6141 58)⟩,⟨⟨Z1075,Z7300,Z1075,Z1075⟩,(R u108 (R (R Z2289 u100 100) u107 107) 108),Z4200,Z6779⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6784,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1088,Z7325,Z1088,Z1088⟩,(R (R (R Z2320 u41 41) u46 46) u61 61),Z4238⟩,⟨⟨(R Z294 u78 78),Z6904,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u84 Z1431 84),Z7533,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2719,(R (R Z5206 u26 26) u60 60)⟩,⟨⟨(R u76 Z481 76),(R Z7043 u28 28),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1703 65),Z7782,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3254,(R (R Z5691 u60 60) u100 100)⟩,⟨⟨(R u14 Z774 14),Z7153,(R u14 Z774 14),(R u14 Z774 14)⟩,(R (R Z1974 u110 110) u118 118),Z3608,(R u58 Z6301 58)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6812,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1141 7),Z7377,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2430,(R Z4416 u60 60)⟩,⟨⟨(R u71 Z321 71),Z6933,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z7622,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,Z2833,(R (R Z5350 u26 26) u60 60)⟩,⟨⟨(R u76 Z578 76),Z7071,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1763,Z3351,(R (R (R Z5755 u42 42) u50 50) u107 107)⟩,⟨⟨(R u84 Z894 84),Z7189,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u71 Z2012 71),Z3668,Z6715⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6840 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1198,Z7417,Z1198,Z1198⟩,Z2489,(R Z4548 u60 60)⟩,⟨⟨(R u7 Z338 7),Z6970,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1598,(R Z7689 u28 28),Z1598,Z1598⟩,Z2874,(R Z5425 u50 50)⟩,⟨⟨Z638,Z7096,Z638,Z638⟩,(R (R Z1816 u100 100) u107 107),Z3422,(R (R Z5826 u50 50) u60 60)⟩,⟨⟨(R u84 Z948 84),(R Z7228 u28 28),(R u84 Z948 84),(R u84 Z948 84)⟩,Z2048,Z3803,Z6733⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z6875,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1328,Z7465,Z1328,Z1328⟩,(R (R Z2611 u118 118) u122 122),(R (R Z4616 u60 60) u107 107)⟩,⟨⟨(R u1 Z392 1),Z7002,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1638,(R Z7743 u28 28),Z1638,Z1638⟩,(R u121 Z2961 121),(R Z5606 u60 60)⟩,⟨⟨(R u7 Z719 7),Z7127,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1911,Z3503,(R u58 Z5957 58)⟩,⟨⟨(R u84 Z1017 84),Z7262,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u121 Z2128 121),Z3875,(R Z6754 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6788,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,Z7336,Z1105,Z1105⟩,(R (R Z2342 u110 110) u125 125),(R (R Z4306 u26 26) u60 60)⟩,⟨⟨(R Z298 u78 78),Z6910,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z7546,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,Z2757,Z5222⟩,⟨⟨Z493,Z7048,Z493,Z493⟩,⟨Z1713,Z7818,Z1713,Z1713⟩,(R (R Z3259 u125 125) u128 128),(R Z5699 u100 100)⟩,⟨⟨(R u1 Z814 1),Z7160,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1981 7),Z3617,(R u58 Z6457 58)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6819 u28 28),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1158 71),Z7385,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2443,(R Z4472 u100 100)⟩,⟨⟨(R u71 Z326 71),Z6938,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z7645 u28 28),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,Z2852,(R (R Z5378 u26 26) u42 42)⟩,⟨⟨(R u76 Z584 76),Z7075,(R u76 Z584 76),(R u76 Z584 76)⟩,Z1768,Z3357,(R (R Z5774 u42 42) u50 50)⟩,⟨⟨(R u84 Z903 84),Z7196,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u71 Z2019 71),Z3696,Z6719⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6845 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1215 84),Z7438,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u121 Z2538 121),(R Z4564 u42 42)⟩,⟨⟨(R u7 Z342 7),Z6977,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1603,Z7699,Z1603,Z1603⟩,Z2878,(R (R Z5471 u42 42) u60 60)⟩,⟨⟨(R Z650 u78 78),Z7101,(R Z650 u78 78),(R Z650 u78 78)⟩,Z1825,Z3428,(R Z5850 u60 60)⟩,⟨⟨(R u84 Z999 84),(R Z7238 u28 28),(R u84 Z999 84),(R u84 Z999 84)⟩,Z2064,Z3821,(R Z6738 u28 28)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z6889,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1358,Z7471,Z1358,Z1358⟩,(R u116 Z2646 116),(R Z4644 u60 60)⟩,⟨⟨(R u65 Z422 65),Z7009,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u94 Z1646 94),(R Z7749 u28 28),(R u94 Z1646 94),(R u94 Z1646 94)⟩,(R u121 Z3045 121),(R (R Z5641 u50 50) u60 60)⟩,⟨⟨(R u7 Z725 7),(R Z7132 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1921,Z3519,(R u58 Z6005 58)⟩,⟨⟨Z1047,Z7278,Z1047,Z1047⟩,(R u108 Z2177 108),Z3885,Z6764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6795,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R Z7355 u28 28),Z1114,Z1114⟩,Z2401,(R Z4336 u107 107)⟩,⟨⟨(R u7 Z306 7),Z6916,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z7589 u28 28),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z5271 u42 42) u50 50)⟩,⟨⟨(R u76 Z522 76),(R Z7058 u28 28),(R u76 Z522 76),(R u76 Z522 76)⟩,Z1755,Z3317,(R (R Z5705 u60 60) u100 100)⟩,⟨⟨(R u65 Z849 65),Z7173,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1990 7),Z3642,(R u58 Z6513 58)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6829 u28 28),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1169 71),Z7400,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2452 u107 107),(R (R Z4490 u50 50) u100 100)⟩,⟨⟨(R u71 Z330 71),Z6943,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1554,Z7655,Z1554,Z1554⟩,Z2859,(R (R Z5395 u26 26) u60 60)⟩,⟨⟨(R u76 Z589 76),Z7081,(R u76 Z589 76),(R u76 Z589 76)⟩,Z1776,Z3378,(R (R Z5781 u42 42) u60 60)⟩,⟨⟨Z910,Z7209,Z910,Z910⟩,Z2030,Z3739,Z6723⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6850,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1268 121),(R Z7447 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 Z2547 121),(R Z4576 u42 42)⟩,⟨⟨(R u71 Z362 71),Z6985,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1614,Z7712,Z1614,Z1614⟩,(R u116 Z2910 116),(R Z5515 u50 50)⟩,⟨⟨(R u14 Z663 14),(R Z7108 u28 28),(R u14 Z663 14),(R u14 Z663 14)⟩,Z1893,Z3470,(R (R Z5860 u50 50) u60 60)⟩,⟨⟨(R u84 Z1007 84),(R Z7249 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R Z2078 u100 100),Z3826,Z6743⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6893,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1388,Z7487,Z1388,Z1388⟩,(R u116 (R u84 Z2696 84) 116),(R Z4666 u60 60)⟩,⟨⟨(R u65 Z431 65),Z7019,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1672 1),(R Z7760 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z3059 121),(R (R Z5661 u60 60) u100 100)⟩,⟨⟨(R u71 Z740 71),Z7140,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1931,Z3545,(R u58 Z6057 58)⟩,⟨⟨Z1072,(R Z7297 u28 28),Z1072,Z1072⟩,(R u108 (R u76 Z2281 76) 108),(R Z3939 u107 107),Z6773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6807,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1132 7),Z7364,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2409,(R Z4376 u100 100)⟩,⟨⟨(R u7 Z317 7),Z6924,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u94 Z1476 94),Z7599,(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2826,(R Z5308 u60 60)⟩,⟨⟨(R u76 Z574 76),Z7062,(R u76 Z574 76),(R u76 Z574 76)⟩,(R Z1759 u100 100),Z3328,(R Z5736 u60 60)⟩,⟨⟨Z864,Z7182,Z864,Z864⟩,(R u7 Z1996 7),Z3651,(R u58 Z6597 58)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6834,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1175 71),Z7406,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z4518 u107 107)⟩,⟨⟨Z334,Z6963,Z334,Z334⟩,⟨Z1574,Z7668,Z1574,Z1574⟩,Z2865,(R (R Z5410 u26 26) u60 60)⟩,⟨⟨Z599,Z7089,Z599,Z599⟩,Z1791,Z3386,(R (R Z5800 u60 60) u107 107)⟩,⟨⟨(R Z940 u20 20),Z7219,(R Z940 u20 20),(R Z940 u20 20)⟩,Z2041,Z3759,Z6728⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6858,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1277 121),Z7456,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2556,(R Z4594 u107 107)⟩,⟨⟨(R u71 Z368 71),(R Z6994 u28 28),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u94 Z1633 94),(R Z7736 u28 28),(R u94 Z1633 94),(R u94 Z1633 94)⟩,(R (R Z2928 u118 118) u128 128),(R (R Z5575 u50 50) u60 60)⟩,⟨⟨(R u7 Z710 7),Z7120,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1903,Z3489,(R Z5868 u60 60)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z7256 u28 28),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u121 Z2115 121),Z3854,Z6749⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6898,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1392,Z7517,Z1392,Z1392⟩,(R u116 (R u84 Z2705 84) 116),(R Z4716 u60 60)⟩,⟨⟨(R u76 Z469 76),Z7039,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u65 Z1695 65),Z7771,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3211,(R (R Z5673 u100 100) u107 107)⟩,⟨⟨(R u71 Z748 71),Z7147,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1957,Z3589,(R u58 Z6245 58)⟩,⟨⟨Z1076,Z7301,Z1076,Z1076⟩,Z2295,(R Z4208 u100 100),Z6780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z6785,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z7326,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2332,(R Z4248 u60 60)⟩,⟨⟨(R Z295 u78 78),Z6906,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z7534,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,Z2735,Z5208⟩,⟨⟨(R u76 Z482 76),Z7045,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u65 Z1704 65),Z7788,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3256,(R Z5692 u100 100)⟩,⟨⟨(R Z783 u12 12),Z7155,(R Z783 u12 12),(R Z783 u12 12)⟩,(R (R Z1975 u110 110) u118 118),Z3611,(R u58 Z6321 58)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6813,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),Z7378,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2435,Z4426⟩,⟨⟨(R u71 Z322 71),Z6935,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z7624,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,Z2836,(R (R (R Z5361 u26 26) u60 60) u100 100)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z7072 u28 28),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,(R Z1764 u100 100),Z3352,(R (R (R Z5759 u42 42) u60 60) u107 107)⟩,⟨⟨Z897,Z7191,Z897,Z897⟩,(R u71 Z2013 71),Z3670,Z6716⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6841 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1203 u20 20),Z7418,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u108 Z2498 108),(R (R Z4554 u42 42) u107 107)⟩,⟨⟨(R u7 Z339 7),(R Z6972 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1600,(R Z7690 u28 28),Z1600,Z1600⟩,Z2875,(R Z5429 u60 60)⟩,⟨⟨(R Z646 u78 78),(R Z7097 u28 28),(R Z646 u78 78),(R Z646 u78 78)⟩,(R Z1817 u107 107),Z3424,(R Z5835 u60 60)⟩,⟨⟨(R u84 Z952 84),Z7230,(R u84 Z952 84),(R u84 Z952 84)⟩,Z2049,Z3806,Z6734⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z6884,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u94 Z1331 94),Z7467,(R u94 Z1331 94),(R u94 Z1331 94)⟩,Z2613,(R Z4620 u107 107)⟩,⟨⟨(R u1 Z398 1),Z7003,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1640,(R Z7745 u28 28),Z1640,Z1640⟩,(R u121 Z2962 121),(R (R Z5611 u42 42) u50 50)⟩,⟨⟨(R u7 Z720 7),(R Z7129 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1914,Z3505,(R u58 Z5969 58)⟩,⟨⟨Z1032,Z7267,Z1032,Z1032⟩,(R Z2131 u107 107),Z3880,Z6756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6790,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u94 Z1107 94),Z7337,(R u94 Z1107 94),(R u94 Z1107 94)⟩,(R (R Z2344 u110 110) u125 125),(R (R Z4308 u26 26) u60 60)⟩,⟨⟨(R u7 Z302 7),Z6911,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1447,Z7572,Z1447,Z1447⟩,Z2758,Z5234⟩,⟨⟨(R Z514 u12 12),Z7052,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1743,(R (R Z3260 u125 125) u128 128),(R Z5701 u100 100)⟩,⟨⟨(R u1 Z817 1),Z7162,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1984 7),Z3618,(R u58 Z6465 58)⟩⟩,⟨⟨⟨Z35,Z6821,Z35,Z35⟩,⟨(R u71 Z1163 71),Z7387,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2448 u107 107),(R (R Z4474 u42 42) u100 100)⟩,⟨⟨(R u71 Z327 71),Z6939,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z7646 u28 28),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2853,(R (R (R Z5380 u26 26) u42 42) u60 60)⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z7076,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,Z1770,Z3372,(R (R Z5775 u42 42) u50 50)⟩,⟨⟨(R u84 Z904 84),Z7197,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u71 Z2021 71),Z3719,Z6720⟩⟩,⟨⟨⟨Z88,(R Z6847 u28 28),Z88,Z88⟩,⟨(R u84 Z1227 84),Z7439,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u121 Z2541 121),(R (R Z4566 u42 42) u50 50)⟩,⟨⟨(R u7 Z343 7),(R Z6982 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1604,Z7706,Z1604,Z1604⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z5497 u50 50) u60 60)⟩,⟨⟨(R u14 Z653 14),Z7102,(R u14 Z653 14),(R u14 Z653 14)⟩,Z1831,Z3430,(R Z5852 u60 60)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z7240,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,Z2070,Z3823,Z6740⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6890,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1368,Z7474,Z1368,Z1368⟩,(R u116 Z2647 116),(R Z4650 u50 50)⟩,⟨⟨(R u65 Z424 65),Z7010,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1659,(R Z7751 u28 28),Z1659,Z1659⟩,(R u121 Z3048 121),(R Z5642 u50 50)⟩,⟨⟨(R u71 Z733 71),(R Z7136 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1922,Z3521,(R u58 Z6009 58)⟩,⟨⟨Z1049,Z7282,Z1049,Z1049⟩,(R (R Z2187 u110 110) u122 122),Z3886,(R Z6769 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6796 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u94 Z1116 94),(R Z7356 u28 28),(R u94 Z1116 94),(R u94 Z1116 94)⟩,Z2402,Z4340⟩,⟨⟨(R u7 Z314 7),Z6920,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R Z7590 u28 28),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z5275 u42 42) u60 60)⟩,⟨⟨(R u76 Z525 76),Z7059,(R u76 Z525 76),(R u76 Z525 76)⟩,Z1756,Z3319,(R Z5706 u100 100)⟩,⟨⟨(R u65 Z854 65),(R Z7178 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1992 7),Z3645,(R u58 (R Z6537 u28 28) 58)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6830,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1171 71),Z7402,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2453 u107 107),(R Z4500 u100 100)⟩,⟨⟨(R u71 Z331 71),Z6953,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1557,Z7659,Z1557,Z1557⟩,Z2860,(R (R Z5397 u26 26) u50 50)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z7085 u28 28),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,Z1777,Z3382,(R (R Z5784 u42 42) u60 60)⟩,⟨⟨Z915,Z7210,Z915,Z915⟩,Z2035,Z3750,Z6724⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6851,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1270 121),(R Z7448 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 Z2548 121),(R (R Z4584 u42 42) u60 60)⟩,⟨⟨(R u71 Z363 71),Z6986,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7718,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u116 Z2911 116),(R Z5519 u60 60)⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),Z7110,(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,Z1894,Z3471,(R (R Z5862 u50 50) u60 60)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z7250 u28 28),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R Z2079 u100 100),Z3827,Z6745⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6894,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1389,Z7495,Z1389,Z1389⟩,(R u116 (R u84 Z2699 84) 116),(R (R Z4688 u50 50) u60 60)⟩,⟨⟨Z436,Z7028,Z436,Z436⟩,⟨(R u65 Z1689 65),(R Z7762 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z3069 u107 107),(R (R (R Z5666 u42 42) u50 50) u100 100)⟩,⟨⟨(R u71 Z742 71),Z7142,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1945 u46 46) u54 54),Z3546,(R u58 Z6081 58)⟩,⟨⟨Z1073,Z7298,Z1073,Z1073⟩,(R u108 (R u76 Z2284 76) 108),Z3947,Z6774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6808 u28 28),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1135 7),Z7367,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2413,Z4396⟩,⟨⟨(R u71 Z318 71),Z6925,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u94 Z1481 94),Z7607,(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2827,(R Z5310 u60 60)⟩,⟨⟨(R u76 Z575 76),Z7065,(R u76 Z575 76),(R u76 Z575 76)⟩,(R Z1760 u100 100),Z3335,(R (R Z5741 u50 50) u60 60)⟩,⟨⟨(R (R Z887 u20 20) u50 50),Z7183,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,(R u7 Z1997 7),Z3661,(R u58 Z6633 58)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6836,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1177,Z7412,Z1177,Z1177⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z4520 u107 107)⟩,⟨⟨(R u7 Z335 7),Z6964,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1577,Z7673,Z1577,Z1577⟩,Z2866,(R (R Z5413 u26 26) u60 60)⟩,⟨⟨(R u14 Z602 14),Z7090,(R u14 Z602 14),(R u14 Z602 14)⟩,(R (R Z1813 u100 100) u107 107),Z3388,(R (R (R Z5805 u50 50) u60 60) u107 107)⟩,⟨⟨Z943,Z7221,Z943,Z943⟩,Z2042,Z3760,Z6730⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6860,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u94 Z1319 94),Z7461,(R u94 Z1319 94),(R u94 Z1319 94)⟩,(R u116 Z2589 116),(R Z4596 u107 107)⟩,⟨⟨(R u71 Z369 71),(R Z6995 u28 28),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u94 Z1634 94),(R Z7740 u28 28),(R u94 Z1634 94),(R u94 Z1634 94)⟩,(R u121 Z2955 121),(R Z5576 u50 50)⟩,⟨⟨(R u7 Z713 7),Z7121,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1905,Z3498,(R Z5869 u60 60)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),Z7257,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R u121 Z2117 121),Z3861,Z6750⟩⟩,⟨⟨⟨Z247,Z6900,Z247,Z247⟩,⟨(R u84 Z1422 84),(R Z7524 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u116 (R u84 Z2707 84) 116),(R Z4722 u60 60)⟩,⟨⟨(R u76 Z470 76),Z7040,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u65 Z1698 65),Z7776,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R Z5679 u100 100) u107 107)⟩,⟨⟨(R u71 Z749 71),Z7149,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1963,Z3591,(R u58 Z6265 58)⟩,⟨⟨Z1077,Z7313,Z1077,Z1077⟩,Z2310,(R Z4216 u42 42),Z6781⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18501 ok18501)
