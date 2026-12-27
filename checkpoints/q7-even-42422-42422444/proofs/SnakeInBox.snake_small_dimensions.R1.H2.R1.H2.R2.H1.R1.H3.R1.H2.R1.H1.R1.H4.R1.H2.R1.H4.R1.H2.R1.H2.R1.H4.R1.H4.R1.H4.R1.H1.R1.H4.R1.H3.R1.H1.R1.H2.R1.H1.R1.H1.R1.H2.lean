import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s39245 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309881) (lf 7674755353052736733222) (lf 90117)) (node (lf 12148056227) (lf 1026937269984591896) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311491) (lf 8043735281518988918842) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101206689) (lf 1130531062570352702) (lf 15101206689) (lf 15101206689))) (node (node (lf 42334217805837) (lf 3162479) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 8412670146501176623132) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291179273090748661770) (lf 125357748158536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712016073) (lf 8191147077034557440008) (lf 16712016073) (lf 16712016073))) (node (node (lf 117110136283283) (lf 864791188308672523) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550840499) (lf 7896026217641687826484) (lf 12550840499) (lf 12550840499)) (node (lf 114912858317001) (lf 1053968765098475622) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023543) (lf 7010438369321756573716) (lf 2023543) (lf 2023543))) (node (node (lf 121506840682651) (lf 15301959780) (lf 121506840682651) (lf 121506840682651)) (node (lf 1126004372998013082) (lf 8633941017687197483062) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 136353804878024) (lf 1130534358420930582) (lf 136353804878024) (lf 136353804878024)) (node (lf 3211535) (lf 7674728322658879438870) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3490121) (lf 7674728336952530599984) (lf 1335435)) (node (lf 10846928735012479320070) (lf 119855223881752) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893181635) (lf 9150639005135377612858) (lf 13893181635) (lf 13893181635)) (node (lf 8634112179769926238370) (lf 5534653800828964536328) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 647185) (lf 3383707) (lf 647185) (lf 647185)) (node (lf 130304007577741) (lf 8043591158634331406380) (lf 130304007577741) (lf 130304007577741)) (node (lf 8634058124478159274122) (lf 9150639015030982262860) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444023324234301610) (lf 5682263784414951669772) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 84023517546408279848181766) (lf 102263910547514) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 134152566751380) (lf 109963242962996) (lf 134152566751380) (lf 134152566751380)) (node (lf 14295916739) (lf 1130500272620437512) (lf 14295916739) (lf 14295916739)) (node (lf 16577650871) (lf 7231862348601457147924) (lf 16577650871) (lf 16577650871))) (node (node (lf 2080595991) (lf 1116978477548142616) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405495) (lf 9150503894947532996662) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305051) (lf 1130496975696117792) (lf 15101305051) (lf 15101305051)) (node (lf 3195163) (lf 7010510430214329516058) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9463472261) (lf 3391829) (lf 8781587038866296668234) (lf 9463472261)) (node (lf 15637815463) (lf 7527082315773431414812) (lf 15637815463) (lf 15637815463)) (node (lf 57729796874309) (lf 8265123235300205346880) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 5682272789415183171592) (lf 1892455) (lf 1892455))) (node (node (lf 2214731785) (lf 837755301926486044) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 8486367059599694495788) (lf 7449468967) (lf 7449468967)) (node (lf 130305886822541) (lf 8486529212276024311894) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503516619794991923246) (lf 7453160222693544607756) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2214797321) (lf 981896878281670732) (lf 2214797321) (lf 2214797321)) (node (lf 855784546461073558) (lf 8634085131775761973300) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832804037) (lf 1130496974353940492) (lf 14832804037) (lf 14832804037)) (node (lf 8523604031) (lf 8560199058696801173524) (lf 8523604031) (lf 8523604031))) (node (node (lf 87046201075363972919820304) (lf 98964502642712) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362477601) (lf 125356540198966) (lf 4362477601) (lf 4362477601)) (node (lf 69825498701903) (lf 1130534359360454692) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195173) (lf 8191093047033168429088) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760533807327459983364) (lf 3514795) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 100066027552796) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15638012041) (lf 12885934144) (lf 15638012041) (lf 15638012041)) (node (lf 66527500755045) (lf 7231844327605877866504) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161207443) (lf 981879286095626284) (lf 14161207443) (lf 14161207443)) (node (lf 1369121227842879504) (lf 9150566939844758159404) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14966989007) (lf 1053962168028708954) (lf 14966989007) (lf 14966989007)) (node (lf 2007267) (lf 7453250294686092181516) (lf 2007267) (lf 2007267))) (node (node (lf 837755303000948874) (lf 1008923973604081750) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1405158271735988248) (lf 7822257256844736544822) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 122609976631447) (lf 1103492969312894996) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293443) (lf 7453223278585886048278) (lf 3293443) (lf 3293443))) (node (node (lf 12013838499) (lf 12885426200) (lf 12013838499) (lf 12013838499)) (node (lf 1859779) (lf 8412580091001303466042) (lf 1859779) (lf 1859779)) (node (lf 123160269373654) (lf 1130525563669954602) (lf 123160269373654) (lf 123160269373654)) (node (lf 3457325) (lf 7453340379872779288612) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286727) (lf 3506491) (lf 8191291208715307974694) (lf 286727)) (node (lf 12148121765) (lf 1117009263874179096) (lf 12148121765) (lf 12148121765)) (node (lf 117111478853765) (lf 963872583295090746) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181475939) (lf 1103496271471706186) (lf 7181475939) (lf 7181475939))) (node (node (lf 95118293049477) (lf 3342703) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068262641749675245580) (lf 9150539909450900865052) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 120410416455883) (lf 128656283091016) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630363545429098570) (lf 8781505937789120135176) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 117110136283269) (lf 12214255627) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388643) (lf 100067638165556) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229322191048) (lf 136355146301546) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147447) (lf 8191029990041315360788) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506840682645) (lf 128651317035019) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738356244535) (lf 7527172402059630149686) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909840411) (lf 1130496975293464602) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 8560199059796312801302) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597603) (lf 3260747) (lf 8781560002974881234992) (lf 1597603)) (node (lf 12282290339) (lf 15301640216) (lf 12282290339) (lf 12282290339)) (node (lf 15503843529) (lf 1116994970625966138) (lf 15503843529) (lf 15503843529)) (node (lf 1603338648727339044) (lf 7453115184498247565320) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 253959) (lf 102263909990424) (lf 253959) (lf 253959)) (node (lf 1062946280693907596) (lf 6863008545114027376684) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 42336231399437) (lf 123159530176596) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726093) (lf 6272559594774731063308) (lf 15906726093) (lf 15906726093))) (node (node (lf 14362534034) (lf 1053947875249963072) (lf 14362534034) (lf 14362534034)) (node (lf 3691405351) (lf 8043735278220454035508) (lf 3691405351) (lf 3691405351)) (node (lf 14430134419) (lf 1130514566271811592) (lf 14430134419) (lf 14430134419)) (node (lf 16712130793) (lf 7453250299084138692628) (lf 16712130793) (lf 16712130793))) (node (node (lf 6375596055) (lf 1008900880973791256) (lf 6375596055) (lf 6375596055)) (node (lf 105565935583414) (lf 954863185017077814) (lf 105565935583414) (lf 105565935583414)) (node (lf 15101305045) (lf 1130514567882424352) (lf 15101305045) (lf 15101305045)) (node (lf 3375389) (lf 8781415875692177211418) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000375941) (lf 3539285) (lf 10000375941) (lf 10000375941)) (node (lf 15637717129) (lf 8633886960198017777692) (lf 15637717129) (lf 15637717129)) (node (lf 1477237857751474244) (lf 9150593972437638709312) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 15638257891) (lf 7010438362724686807048) (lf 15638257891) (lf 15638257891))) (node (node (lf 5436088337) (lf 963856091493089308) (lf 5436088337) (lf 5436088337)) (node (lf 12819243183) (lf 9150485875051465343020) (lf 12819243183) (lf 12819243183)) (node (lf 8707854109071898132620) (lf 9150621006130030886998) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407411994799) (lf 6272586616372495335436) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 50029725442067) (lf 13690830855) (lf 50029725442067) (lf 50029725442067)) (node (lf 1107989974220062870) (lf 125356405981236) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1761367) (lf 1130514566540247052) (lf 1761367) (lf 1761367)) (node (lf 1040449) (lf 5903651740395191353366) (lf 1040449) (lf 1040449))) (node (node (lf 12886220956) (lf 918834384642424856) (lf 12886220956) (lf 12886220956)) (node (lf 106115624206496) (lf 1035927978309894198) (lf 106115624206496) (lf 106115624206496)) (node (lf 69825364451407) (lf 1103492970520854566) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162407) (lf 7453277327278972731424) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13490004101) (lf 3457381) (lf 13490004101) (lf 13490004101)) (node (lf 90068884532267569981440010) (lf 8043618171436002656284) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13490495625) (lf 8633995070778330677320) (lf 13490495625) (lf 13490495625)) (node (lf 1621361843598311524) (lf 7231862342004387381256) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1220629) (lf 1053936880133685292) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 1008900882987483180) (lf 11879702701) (lf 11879702701)) (node (lf 16040714443) (lf 126458870415456) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 7453367388276404027404) (lf 2023603) (lf 2023603))) (node (node (lf 981886983751221386) (lf 117657073336406) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1531963) (lf 8486340043499488362550) (lf 1531963) (lf 1531963)) (node (lf 15101255893) (lf 1130534358286712852) (lf 15101255893) (lf 15101255893)) (node (lf 3211529) (lf 7453232285785140805654) (lf 3211529) (lf 3211529))) (node (node (lf 15235080355) (lf 981894675969933336) (lf 15235080355) (lf 15235080355)) (node (lf 46734143692867) (lf 9150449853951027707962) (lf 46734143692867) (lf 46734143692867)) (node (lf 1843297) (lf 1130511270421233712) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 8191264186018032074788) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548883) (lf 3244351) (lf 7674755355251759988778) (lf 548883)) (node (lf 15369412773) (lf 1053959967663112216) (lf 15369412773) (lf 15369412773)) (node (lf 125907840311429) (lf 9150566947541339553850) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772459235) (lf 1130531063375659082) (lf 15772459235) (lf 15772459235))) (node (node (lf 774704907278172292) (lf 3473779) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97318390292645) (lf 981870489130188828) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314784459) (lf 9150566957436944203852) (lf 129207314784459) (lf 129207314784459)) (node (lf 130307900334283) (lf 8560172030501967134728) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 954862087049461892) (lf 918836583665713159) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 6863008549520194945170) (lf 7822284277342989189172) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728595) (lf 1130480481410842632) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 7231817312605183361044) (lf 7986798679) (lf 7986798679))) (node (node (lf 990879889489084564) (lf 1032203) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 69823350956063) (lf 900819989488533558) (lf 69823350956063) (lf 69823350956063)) (node (lf 1558295504352788506) (lf 1103492969715548186) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277077) (lf 6272613645666841002010) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 8191264200311683235902) (lf 1409359877)) (node (lf 15503646887) (lf 1117021358502264856) (lf 15503646887) (lf 15503646887)) (node (lf 15503909059) (lf 7822338327135587500096) (lf 15503909059) (lf 15503909059)) (node (lf 125909316706469) (lf 5682263782215928414216) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433739) (lf 119856096296984) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 100067101294636) (lf 3288719403) (lf 3288719403)) (node (lf 1495237412451287052) (lf 126458065109076) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906480301) (lf 7453151215494289850380) (lf 15906480301) (lf 15906480301))) (node (node (lf 13745439023113) (lf 954873077803057163) (lf 13745439023113) (lf 13745439023113)) (node (lf 7986405415) (lf 8634031088580233429044) (lf 7986405415) (lf 7986405415)) (node (lf 1744981) (lf 1130534357481406472) (lf 1744981) (lf 1744981)) (node (lf 2056379) (lf 7453340371076686266388) (lf 2056379) (lf 2056379))) (node (node (lf 35736342732825) (lf 11543085080) (lf 35736342732825) (lf 35736342732825)) (node (lf 1581121) (lf 8265123229802647207990) (lf 1581121) (lf 1581121)) (node (lf 14832803997) (lf 1130494776941264932) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 7453367395972985421850) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 127554490237064) (lf 6863008536317934354460) (lf 127554490237064) (lf 127554490237064)) (node (lf 1646789) (lf 1026926276613275712) (lf 1646789) (lf 1646789)) (node (lf 15638257831) (lf 8191029983444245594120) (lf 15638257831) (lf 15638257831))) (node (node (lf 1812111379) (lf 10469212171) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 112161729380396) (lf 16040452267) (lf 16040452267)) (node (lf 5436465227) (lf 14362329174) (lf 5436465227) (lf 5436465227)) (node (lf 131407344681134) (lf 6272613637970259607564) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 50031738707987) (lf 981901276328181844) (lf 50031738707987) (lf 50031738707987)) (node (lf 8120623157) (lf 128654940913716) (lf 8120623157) (lf 8120623157)) (node (lf 1761491) (lf 1130485979774369812) (lf 1761491) (lf 1761491)) (node (lf 3162371) (lf 7453178242589612261398) (lf 3162371) (lf 3162371))) (node (node (lf 1335331) (lf 1116992771199516696) (lf 1335331) (lf 1335331)) (node (lf 5033730115) (lf 136351656640566) (lf 5033730115) (lf 5033730115)) (node (lf 105785658228184424664121374) (lf 1130531060959739942) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309863) (lf 8560172043696106668064) (lf 3309863) (lf 3309863)))) (node (node (node (lf 352267) (lf 3228009) (lf 352267) (lf 352267)) (node (lf 129205167022243) (lf 8043645193033766928412) (lf 129205167022243) (lf 129205167022243)) (node (lf 128107132035209) (lf 8043744296414825070664) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835916005) (lf 7453232278088559411208) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 46732801187861) (lf 864790093830291508) (lf 46732801187861) (lf 46732801187861)) (node (lf 105564995961004) (lf 1035922480751755308) (lf 105564995961004) (lf 105564995961004)) (node (lf 1712209) (lf 1117015861346893920) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 8191264172823892541452) (lf 1859795) (lf 1859795))) (node (node (lf 15944730714125) (lf 14630871130) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414164371814629402) (lf 837769594705231926) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16711950551) (lf 1130494776001740822) (lf 16711950551) (lf 16711950551)) (node (lf 3326217) (lf 7453250300183650320406) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 1117002666804314136) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 109963645616186) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510223393) (lf 1130525564072607792) (lf 6510223393) (lf 6510223393)) (node (lf 3375413) (lf 8191120071929467584550) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 8191291210914331230250) (lf 1204357)) (node (lf 125906229436549) (lf 1008926169741606936) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412634141899923931268) (lf 1026922978078392378) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007363) (lf 1130531064717836382) (lf 15504007363) (lf 15504007363))) (node (node (lf 7527046286980775231620) (lf 3449251) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 136349911810076) (lf 130303739125925) (lf 130303739125925)) (node (lf 8043708269824413548682) (lf 8634103159368411021388) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411962027) (lf 8781559980984648679432) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 30238650343447) (lf 1053944574500093959) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557072917) (lf 8412580087702768582708) (lf 3557072917) (lf 3557072917)) (node (lf 6107619411) (lf 1130491476527284232) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 6272613642368306118676) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214846491) (lf 1026906483658555416) (lf 2214846491) (lf 2214846491)) (node (lf 96111964126363120197550110) (lf 8412634131997808754742) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9224371956933029675162) (lf 1130531060154433562) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227927) (lf 8191075029336124031002) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 8781695118660283990078) (lf 2483134469)) (node (lf 11879637157) (lf 136347898544152) (lf 11879637157) (lf 11879637157)) (node (lf 126458200129730) (lf 954868682575216704) (lf 126458200129730) (lf 126458200129730)) (node (lf 9003074085041039229092) (lf 7453151213295266594824) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1140957193) (lf 196619) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 8043618180232095678508) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871693) (lf 119861129461846) (lf 130305886871693) (lf 130305886871693)) (node (lf 61030076833871) (lf 8781316788803793485836) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1677910025) (lf 1026930672914726923) (lf 1677910025) (lf 1677910025)) (node (lf 105015642742935) (lf 117659824472116) (lf 105015642742935) (lf 105015642742935)) (node (lf 1531270608053633044) (lf 1130488178260787212) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1941725) (lf 8560172037099036901396) (lf 1941725) (lf 1941725))) (node (node (lf 53330676293657) (lf 1035926877187244056) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356162593) (lf 981884782781349942) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034767) (lf 1103492970386636836) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277089) (lf 8560199061995336056858) (lf 3277089) (lf 3277089)))) (node (node (node (lf 319495) (lf 3277151) (lf 319495) (lf 319495)) (node (lf 32438747504683) (lf 7822239228152575868956) (lf 32438747504683) (lf 32438747504683)) (node (lf 15638077641) (lf 128655746220096) (lf 15638077641) (lf 15638077641)) (node (lf 16040911015) (lf 7453178234893030866952) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 864785690750451719) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715651750) (lf 963864886713696300) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449731147) (lf 8634112174264247173210) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 7453223273088327909388) (lf 811059) (lf 811059))) (node (node (lf 85232590957988797898440714) (lf 14227767307) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362510361) (lf 12080627764) (lf 4362510361) (lf 4362510361)) (node (lf 2023639) (lf 1130494775867523092) (lf 2023639) (lf 2023639)) (node (lf 3227907) (lf 7453205264187376533526) (lf 3227907) (lf 3227907))) (node (node (lf 3422871587) (lf 12482723864) (lf 3422871587) (lf 3422871587)) (node (lf 14161584323) (lf 7527136375461634375738) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195727) (lf 1130511270018580522) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244331) (lf 8191102056431446442020) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1400971) (lf 3441003) (lf 1400971) (lf 1400971)) (node (lf 8633913991695816810634) (lf 7822338307344378200092) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 58829979623499) (lf 981894678385999944) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638257865) (lf 7453250292487068925960) (lf 15638257865) (lf 15638257865))) (node (node (lf 83418980840614172431630340) (lf 1116991672963498036) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3959873587) (lf 11543756844) (lf 3959873587) (lf 3959873587)) (node (lf 12396576851988690042896) (lf 1053967665586847844) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2040053) (lf 8560226075896518934540) (lf 2040053) (lf 2040053))) (node (node (lf 1279038238836817932) (lf 15033171979) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911276699) (lf 7896071254737473241142) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711852233) (lf 1103492969447112726) (lf 16711852233) (lf 16711852233)) (node (lf 3260685) (lf 7453340372176197894166) (lf 3260685) (lf 3260685))) (node (node (lf 10773132750418740527108) (lf 1053954470104891416) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926681079912863791333380) (lf 8265060181606887161914) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025113761) (lf 1103492972131467326) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178809) (lf 8191210143922015158310) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 8191264187117543702566) (lf 155653)) (node (lf 15369281699) (lf 1035944469373550616) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182403) (lf 116560715481146) (lf 125908377182403) (lf 125908377182403)) (node (lf 1013431976714698912) (lf 1130534361105285182) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 80999653353768227677749252) (lf 3244399) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 8486457122796149047324) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291233317385855918090) (lf 9150611991234194735176) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1117020816129425608) (lf 7231979435594699227144) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 99516339626117) (lf 918834388870463542) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170915) (lf 8043600170231632674868) (lf 12148170915) (lf 12148170915)) (node (lf 123709085573325) (lf 136354877866086) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523817079) (lf 7231799298206673846292) (lf 8523817079) (lf 8523817079))) (node (node (lf 86322065875085) (lf 15435874315) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126002723126591642) (lf 105565330604086) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136354475983048) (lf 1130491477735243802) (lf 136354475983048) (lf 136354475983048)) (node (lf 3244303) (lf 8560172038198548529174) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3162443) (lf 7674755358550294872112) (lf 1597579)) (node (lf 10847144907794593103878) (lf 1053965465221333016) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430052547) (lf 1053944575842664506) (lf 14430052547) (lf 14430052547)) (node (lf 1876069) (lf 5682227753418909384712) (lf 1876069) (lf 1876069))) (node (node (lf 253963) (lf 85771235328024) (lf 253963) (lf 253963)) (node (lf 130303739076749) (lf 8486313016404165951532) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 136353133035596) (lf 1679437) (lf 1679437)) (node (lf 9224435015574619766954) (lf 5903624713299868942348) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 84023517546408279781031942) (lf 981890277923356679) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098977826827436180) (lf 7822338320538517733428) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14295916691) (lf 1130507969201946632) (lf 14295916691) (lf 14295916691)) (node (lf 1117028512710705334) (lf 7453223277486374420500) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 4228112411) (lf 85770362912792) (lf 4228112411) (lf 4228112411)) (node (lf 106115691405487) (lf 918834387998048310) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832853205) (lf 1130500274231050272) (lf 14832853205) (lf 14832853205)) (node (lf 3244315) (lf 7453232287984164061210) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 8560289160376162697290) (lf 10000343173)) (node (lf 15637733513) (lf 8043591149838238384156) (lf 15637733513) (lf 15637733513)) (node (lf 44535120437257) (lf 981890280339488832) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029942616103) (lf 5903633718300100444168) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3288473609) (lf 864776894657298439) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 8633941012189639344172) (lf 7449600047) (lf 7449600047)) (node (lf 8707854109071898132676) (lf 125358687682646) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503584176538449985582) (lf 7674521151578461880332) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1269787) (lf 1008918476045942860) (lf 1269787) (lf 1269787)) (node (lf 1107989974220161190) (lf 123157382692916) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832803989) (lf 1130500272888872972) (lf 14832803989) (lf 14832803989)) (node (lf 69826438225983) (lf 8781559987581718446100) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 87046201075363972919787536) (lf 837769590141796376) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691323553) (lf 1026920779055136822) (lf 106115691323553) (lf 106115691323553)) (node (lf 69825498701855) (lf 1130496976098770982) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227941) (lf 7453232291282698944544) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205138888510980100) (lf 3375461) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 819740902544556060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027399365) (lf 1116998269160849472) (lf 14027399365) (lf 14027399365)) (node (lf 57731273498697) (lf 7453205256490795139080) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12013756563) (lf 1008900880973791243) (lf 12013756563) (lf 12013756563)) (node (lf 11215908654132681342992) (lf 8412724198492798189612) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040730831) (lf 136354072559706) (lf 16040730831) (lf 16040730831)) (node (lf 2056439) (lf 8191120057635816423436) (lf 2056439) (lf 2056439))) (node (node (lf 981870491076804746) (lf 1053959969877868630) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1405189058732671028) (lf 7896044233139708969014) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 14430134423) (lf 1130514567077117972) (lf 14430134423) (lf 14430134423)) (node (lf 3318163) (lf 8191093041535610290198) (lf 3318163) (lf 3318163))) (node (node (lf 15235063971) (lf 105561572507672) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 8486367067296275890234) (lf 14161633475) (lf 14161633475)) (node (lf 123160269373646) (lf 1130531061228175402) (lf 123160269373646) (lf 123160269373646)) (node (lf 3506477) (lf 7453367401470543560740) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 155659) (lf 3522875) (lf 7453277332776530870314) (lf 155659)) (node (lf 11611185285) (lf 116556688949272) (lf 11611185285) (lf 11611185285)) (node (lf 125907571875973) (lf 8265123232001670463546) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181492323) (lf 1130517869235929162) (lf 7181492323) (lf 7181492323))) (node (node (lf 112710479093893) (lf 3482023) (lf 112710479093893) (lf 112710479093893)) (node (lf 1351106279510458404) (lf 954848891365916700) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129206509478091) (lf 136352864600136) (lf 129206509478091) (lf 129206509478091)) (node (lf 1630363545429098538) (lf 7453367386077380771848) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 810733704834072708) (lf 12214951990) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12282388627) (lf 819754096684089396) (lf 12282388627) (lf 12282388627)) (node (lf 114912791199944) (lf 15704506474) (lf 114912791199944) (lf 114912791199944)) (node (lf 8523800679) (lf 6125012668180596998164) (lf 8523800679) (lf 8523800679))) (node (node (lf 121506840682637) (lf 128652189614186) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356244511) (lf 8412616117599299239990) (lf 35738356244511) (lf 35738356244511)) (node (lf 1558297154224275530) (lf 1130500273828397082) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178773) (lf 8560226081394077073430) (lf 3178773) (lf 3178773)))) (node (node (node (lf 873787397950750852) (lf 3293515) (lf 7453367415764194721854) (lf 873787397950750852)) (node (lf 15503515811) (lf 125352782102552) (lf 15503515811) (lf 15503515811)) (node (lf 15503909065) (lf 109964048269376) (lf 15503909065) (lf 15503909065)) (node (lf 1603336999258325028) (lf 7674476113383164837896) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385055) (lf 105562444922904) (lf 385055) (lf 385055)) (node (lf 1062944631225090188) (lf 7084369473998944649260) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388872717) (lf 8634103163766457532500) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726061) (lf 6493920523659648335884) (lf 15906726061) (lf 15906726061))) (node (node (lf 117659959222418) (lf 12885426183) (lf 117659959222418) (lf 117659959222418)) (node (lf 4228309031) (lf 8265096207105371308084) (lf 4228309031) (lf 4228309031)) (node (lf 14698569923) (lf 1130517864806744072) (lf 14698569923) (lf 14698569923)) (node (lf 136905708437736) (lf 7231916391796985692180) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 6375858207) (lf 1026915279751708696) (lf 6375858207) (lf 6375858207)) (node (lf 105565935583406) (lf 8265105215404137693238) (lf 105565935583406) (lf 105565935583406)) (node (lf 15101305037) (lf 1130517866417356832) (lf 15101305037) (lf 15101305037)) (node (lf 3440925) (lf 7453277323980437848090) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 11074117765) (lf 11074117765)) (node (lf 15637815433) (lf 98966515908636) (lf 15637815433) (lf 15637815433)) (node (lf 1477237857281671176) (lf 1008911878103760960) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16040927463) (lf 7231799291609604079624) (lf 16040927463) (lf 16040927463))) (node (node (lf 5436219409) (lf 981870490002604060) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 900814491930394668) (lf 16040468655) (lf 16040468655)) (node (lf 8707854107422429315212) (lf 128657222615126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344877774) (lf 7010456379322219577356) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 50031738724379) (lf 13690830859) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 1026919679543509044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1540295950055694418) (lf 1130517865075179532) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 991329) (lf 6272586621870053474326) (lf 991329) (lf 991329))) (node (node (lf 15033704604) (lf 981884780365135896) (lf 15033704604) (lf 15033704604)) (node (lf 106115624206496) (lf 128655075131446) (lf 106115624206496) (lf 106115624206496)) (node (lf 69825364451359) (lf 1130514568285077542) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211559) (lf 7453340377673756033056) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13422895236) (lf 3506533) (lf 13422895236) (lf 13422895236)) (node (lf 129205167038635) (lf 8633913981795782049820) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595131529) (lf 112163608428616) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621353597059760200) (lf 7453223270889304653832) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 29139004497941) (lf 11543085067) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783085) (lf 125355869110316) (lf 106114751783085) (lf 106114751783085)) (node (lf 1827023) (lf 128657893703776) (lf 1827023) (lf 1827023)) (node (lf 2056419) (lf 7674728317161321299980) (lf 2056419) (lf 2056419))) (node (node (lf 1286173) (lf 1008926172627337306) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 8633913996089433210934) (lf 34638576050203) (lf 34638576050203)) (node (lf 14430150857) (lf 1130488178931875862) (lf 14430150857) (lf 14430150857)) (node (lf 3227913) (lf 8191102048734865047574) (lf 3227913) (lf 3227913))) (node (node (lf 12013887651) (lf 1026930672914726936) (lf 12013887651) (lf 12013887651)) (node (lf 55530236715075) (lf 864793391492759610) (lf 55530236715075) (lf 55530236715075)) (node (lf 6510338129) (lf 1103492971191943216) (lf 6510338129) (lf 6510338129)) (node (lf 3244337) (lf 8781559996377811468324) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548899) (lf 3277119) (lf 8191264189316566958122) (lf 548899)) (node (lf 15369281669) (lf 14362001432) (lf 15369281669) (lf 15369281669)) (node (lf 125908377182341) (lf 981886981804605498) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 1130534361910591562) (lf 15369789635) (lf 15369789635))) (node (node (lf 918820095354028164) (lf 3506547) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 97318390292621) (lf 123155772080156) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410416439491) (lf 981896877409255500) (lf 120410416439491) (lf 120410416439491)) (node (lf 130307900334251) (lf 7674755336560062316552) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 7822230220957683957892) (lf 918836587893719098) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 7896071253637961613364) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 1130484879457419272) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 7453178241490100633620) (lf 7986798647) (lf 7986798647))) (node (node (lf 990879889489084556) (lf 1138814) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 34638576148511) (lf 7822338321638029361206) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245066955) (lf 1130514567479771162) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293461) (lf 7010483408616565243930) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 8560199081786545356862) (lf 2483101701)) (node (lf 127005875298467) (lf 128651317035032) (lf 127005875298467) (lf 127005875298467)) (node (lf 15503909071) (lf 8265060184905422045248) (lf 15503909071) (lf 15503909071)) (node (lf 130307766132901) (lf 5903624711100845686792) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1695883) (lf 123151744958475) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 819749698637578284) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082885) (lf 128657088397396) (lf 114912724082885) (lf 114912724082885)) (node (lf 1067481769849749676) (lf 7674512144379207122956) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1677910037) (lf 963880280748900424) (lf 1677910037) (lf 1677910037)) (node (lf 34638307581975) (lf 116560312827956) (lf 34638307581975) (lf 34638307581975)) (node (lf 186922681647172) (lf 1103463281961631756) (lf 186922681647172) (lf 186922681647172)) (node (lf 2056429) (lf 7453367392674450538516) (lf 2056429) (lf 2056429))) (node (node (lf 53330676293661) (lf 94566456066072) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592305) (lf 8486484158687564480566) (lf 4362592305) (lf 4362592305)) (node (lf 14832738461) (lf 1130496975964553252) (lf 14832738461) (lf 14832738461)) (node (lf 3178785) (lf 8560172040397571784730) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221798021) (lf 3440987) (lf 13221798021) (lf 13221798021)) (node (lf 127555161342088) (lf 7084369465202851627036) (lf 127555161342088) (lf 127555161342088)) (node (lf 15638012101) (lf 8634112159970596012096) (lf 15638012101) (lf 15638012101)) (node (lf 16040911075) (lf 8559964864919107715080) (lf 16040911075) (lf 16040911075))) (node (node (lf 1812127763) (lf 10470121500) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 9150503889449974857772) (lf 12819226791) (lf 12819226791)) (node (lf 6376005711) (lf 8634085152666482901082) (lf 6376005711) (lf 6376005711)) (node (lf 131407076245678) (lf 7010483400919983849484) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 85231410240267290920763402) (lf 1008922871206674443) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362526745) (lf 9150639001836842729524) (lf 4362526745) (lf 4362526745)) (node (lf 14430134423) (lf 1130488178797658132) (lf 14430134423) (lf 14430134423)) (node (lf 3187075) (lf 7674539171474529533974) (lf 3187075) (lf 3187075))) (node (node (lf 2617548835) (lf 100064014286872) (lf 2617548835) (lf 2617548835)) (node (lf 11880144581317376901187) (lf 12214845494) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 105785658228184424395685918) (lf 1130534359494672422) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326247) (lf 7674755349754201849888) (lf 3326247) (lf 3326247)))) (node (node (node (lf 614411) (lf 3309929) (lf 614411) (lf 614411)) (node (lf 6862972516324592599178) (lf 8633941003393546321948) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012041) (lf 8265105225299742343240) (lf 15638012041) (lf 15638012041)) (node (lf 15638257893) (lf 8560036922513145774088) (lf 15638257893) (lf 15638257893))) (node (node (lf 46732801122309) (lf 918833289358835764) (lf 46732801122309) (lf 46732801122309)) (node (lf 1466419) (lf 128654404042796) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 126459138850916) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859763) (lf 8560199054298754662412) (lf 1859763) (lf 1859763))) (node (node (lf 18143888187405) (lf 119856096591962) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814563866) (lf 7379562420672666271798) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16711868617) (lf 1130496975025029142) (lf 16711868617) (lf 16711868617)) (node (lf 3178765) (lf 8191120063133374562326) (lf 3178765) (lf 3178765))) (node (node (lf 55528894275619) (lf 954875276826345496) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530505183301) (lf 900822188511789114) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457250336) (lf 1130531061630828592) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473717) (lf 7453277330577507614758) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335429) (lf 3457347) (lf 8560289142783976652842) (lf 1335429)) (node (lf 8412526040113556504708) (lf 1053962166686400536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 126456320278586) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007331) (lf 1130534363252768862) (lf 15504007331) (lf 15504007331))) (node (node (lf 139275) (lf 3187075) (lf 139275) (lf 139275)) (node (lf 130303739125901) (lf 10470015004) (lf 130303739125901) (lf 130303739125901)) (node (lf 8634004080183119200394) (lf 125358016593996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411765419) (lf 8781650052977196253192) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 47832447000599) (lf 1053944576715079738) (lf 47832447000599) (lf 47832447000599)) (node (lf 1387137825643986964) (lf 8633941016587685855284) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107586627) (lf 1130493675550572552) (lf 6107586627) (lf 6107586627)) (node (lf 16712130743) (lf 7010483405318030360596) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214846487) (lf 1035913683047514136) (lf 2214846487) (lf 2214846487)) (node (lf 96114251527134608856825886) (lf 8486421108292781178934) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9224371956933029609626) (lf 1130534358689366042) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277079) (lf 6272631660065350516762) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630618117) (lf 3293521) (lf 8560199085085080240196) (lf 4630618117)) (node (lf 11208532105) (lf 94568469331996) (lf 11208532105) (lf 11208532105)) (node (lf 126458200178888) (lf 8265105220901695832128) (lf 126458200178888) (lf 126458200178888)) (node (lf 9003056068993060733092) (lf 7674512142180183867400) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 2214731789) (lf 136348770959384) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 8633913990591875072044) (lf 4228243499) (lf 4228243499)) (node (lf 114912724033677) (lf 981902374967394390) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324303) (lf 5682272791614206427148) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 18143619751945) (lf 13422362635) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802505322663) (lf 8265123228703135580212) (lf 135802505322663) (lf 135802505322663)) (node (lf 186922681532436) (lf 1130491476795719692) (lf 186922681532436) (lf 186922681532436)) (node (lf 137455329968348) (lf 8781532965983954173972) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 87045020344130017658339344) (lf 1053941275965161496) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4362592305) (lf 8634085132875273601078) (lf 4362592305) (lf 4362592305)) (node (lf 69825498701915) (lf 1130514568150859812) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293473) (lf 8781559990880253329434) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 8264961085922410414108) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027399305) (lf 9150639008433912496192) (lf 14027399305) (lf 14027399305)) (node (lf 16577781927) (lf 8559982879317617229832) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161191059) (lf 918828891312324652) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 8265123224305089069100) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 126458467762266) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 7231871351402665394188) (lf 679987) (lf 679987))) (node (node (lf 85232590957989897410068490) (lf 14228217940) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120705077) (lf 7084387493895012302902) (lf 8120705077) (lf 8120705077)) (node (lf 1761431) (lf 1130496974890811412) (lf 1761431) (lf 1761431)) (node (lf 3252619) (lf 8191075027137100775446) (lf 3252619) (lf 3252619))) (node (node (lf 6644097059) (lf 1116994970222805016) (lf 6644097059) (lf 6644097059)) (node (lf 15235326147) (lf 7822284280641524072506) (lf 15235326147) (lf 15235326147)) (node (lf 123710025162959) (lf 1103492970789290026) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260715) (lf 7453250307880231714852) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1663115) (lf 3457387) (lf 1663115) (lf 1663115)) (node (lf 8633913990596238000266) (lf 8633995046589074866204) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 58829979639883) (lf 123158724870216) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835899593) (lf 8560054936911655288840) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 83418980840616371454885892) (lf 98965375664180) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3959840803) (lf 1116987274044571692) (lf 3959840803) (lf 3959840803)) (node (lf 12396644407632502292496) (lf 136354743648356) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007269) (lf 5682272796012252938260) (lf 2007269) (lf 2007269))) (node (node (lf 1279039888305586188) (lf 1117015860944044043) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911211163) (lf 8043645207327418089526) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711950537) (lf 1130514567211335702) (lf 16711950537) (lf 16711950537)) (node (lf 3293453) (lf 8191210135125922136086) (lf 3293453) (lf 3293453))) (node (node (lf 10773348923200854310916) (lf 13690830872) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713432342723) (lf 112162668904506) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101305041) (lf 1130514569895690302) (lf 15101305041) (lf 15101305041)) (node (lf 3211577) (lf 8781505954281794551846) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 8560199068592405823526) (lf 286725)) (node (lf 125905692565667) (lf 1053958868151468056) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747322053) (lf 954865384040333370) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859683) (lf 1130514570298343492) (lf 1859683) (lf 1859683))) (node (node (lf 81000833945388945089052676) (lf 3285391) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 8634031075386093895708) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291233317385788735498) (lf 8634112164368642523208) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 7453340364479616499720) (lf 1925227) (lf 1925227))) (node (node (lf 117108525670533) (lf 981884783653765174) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170899) (lf 8264961099116549947444) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573321) (lf 15436071014) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147495) (lf 7453160227091591118868) (lf 8121147495) (lf 8121147495))) (node (node (lf 121506572230805) (lf 15704342535) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227823600260169882) (lf 9150449851752004452406) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136354475966664) (lf 1130493676758532122) (lf 136354475966664) (lf 136354475966664)) (node (lf 3260687) (lf 7674755344256643710998) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3195211) (lf 8191264192615101841456) (lf 1335443)) (node (lf 10847144912193109417990) (lf 15033171992) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15503794371) (lf 136351925076026) (lf 15503794371) (lf 15503794371)) (node (lf 57731139018789) (lf 6124949611188743929864) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 385035) (lf 94567328481304) (lf 385035) (lf 385035)) (node (lf 792728653582860428) (lf 8633886968994110799916) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388921925) (lf 13691240524) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444022773874507946) (lf 6051198665889813790732) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 118209782145171) (lf 1053947873035026439) (lf 118209782145171) (lf 118209782145171)) (node (lf 134152566636692) (lf 8265060178308352278580) (lf 134152566636692) (lf 134152566636692)) (node (lf 14698602707) (lf 1130511267736879112) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 7453232284685629177876) (lf 2039929) (lf 2039929))) (node (node (lf 6375596059) (lf 963864884028997656) (lf 6375596059) (lf 6375596059)) (node (lf 106115691372719) (lf 8265096208204882935862) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832853197) (lf 1130507970812559392) (lf 14832853197) (lf 14832853197)) (node (lf 3277083) (lf 8191102050933888303130) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074084997) (lf 3473749) (lf 8781695136252470034526) (lf 11074084997)) (node (lf 11879620745) (lf 8412526031313100505116) (lf 11879620745) (lf 11879620745)) (node (lf 57729259970569) (lf 8634085138372831739968) (lf 57729259970569) (lf 57729259970569)) (node (lf 65427989127207) (lf 6124994647185017716744) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 5435957257) (lf 900805696709787676) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 864785694911365164) (lf 11879702699) (lf 11879702699)) (node (lf 8117504253868195217548) (lf 1026938371241181270) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503584176538181550126) (lf 8191029985643268849676) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 32437673631771) (lf 1026932874555457612) (lf 32437673631771) (lf 32437673631771)) (node (lf 1107989974220161174) (lf 1008905281033994292) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14295802005) (lf 1130507969470382092) (lf 14295802005) (lf 14295802005)) (node (lf 1040505) (lf 8560226080294565445652) (lf 1040505) (lf 1040505))) (node (node (lf 87046201075363972785569808) (lf 864791188308672536) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12953567408) (lf 8634112154473037873206) (lf 12953567408) (lf 12953567408)) (node (lf 52232909938767) (lf 1130500274633703462) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260709) (lf 7231889376796291186720) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205143286557491204) (lf 3391845) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90068884532267570048622602) (lf 7084387479601361141788) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912455598217) (lf 7896125307828606435400) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500755017) (lf 8191075019440519381000) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14161240211) (lf 1008900883859898412) (lf 14161240211) (lf 14161240211)) (node (lf 1369129474381430800) (lf 8634085127377715462188) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1695947) (lf 14630764634) (lf 1695947) (lf 1695947)) (node (lf 2023651) (lf 7453277316283856453644) (lf 2023651) (lf 2023651))) (node (node (lf 981886983818403978) (lf 14362001419) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1405189058732671000) (lf 8043618185729653817398) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 14967038103) (lf 1130517865612050452) (lf 14967038103) (lf 14967038103)) (node (lf 3514795) (lf 6272640665065582018582) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 918844280247222296) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 8633941019886220738618) (lf 15235375299) (lf 15235375299)) (node (lf 123160269340878) (lf 1130534359763107882) (lf 123160269340878) (lf 123160269340878)) (node (lf 3522861) (lf 7674728330355460833316) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286731) (lf 3162431) (lf 7453340383171314171946) (lf 286731)) (node (lf 15369347237) (lf 981902372551442456) (lf 15369347237) (lf 15369347237)) (node (lf 125908377247941) (lf 8634058113476532584506) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913024067) (lf 1130525565817438282) (lf 6913024067) (lf 6913024067))) (node (node (lf 112711552835717) (lf 3359091) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351104630041640972) (lf 9150548916650155622428) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 120410282221763) (lf 13422805064) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630361895557480490) (lf 7674728314962298044424) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 954848892909928580) (lf 1116992772475125814) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824099) (lf 8043618184630142189620) (lf 12550824099) (lf 12550824099)) (node (lf 123159329751240) (lf 1117021358905032810) (lf 123159329751240) (lf 123159329751240)) (node (lf 8523800663) (lf 6272586620770541846548) (lf 8523800663) (lf 8523800663))) (node (node (lf 121506572181645) (lf 16643981323) (lf 121506572181645) (lf 121506572181645)) (node (lf 69823350956091) (lf 109963377180726) (lf 69823350956091) (lf 69823350956091)) (node (lf 1558297154224275482) (lf 1130507970409906202) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195157) (lf 8781650060673777647638) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3342667) (lf 8781532989073698357310) (lf 1089541)) (node (lf 12282355879) (lf 15435874328) (lf 12282355879) (lf 12282355879)) (node (lf 14430101699) (lf 9150485886046581620800) (lf 14430101699) (lf 14430101699)) (node (lf 1603338648727093284) (lf 8190984947447971807240) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 647199) (lf 112159514787864) (lf 647199) (lf 647199)) (node (lf 1062946280693858444) (lf 8264961094718503436332) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1495239061920104516) (lf 125358553464916) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906676941) (lf 7010429357724455305228) (lf 15906676941) (lf 15906676941))) (node (node (lf 14362787991) (lf 1116998270033264704) (lf 14362787991) (lf 14362787991)) (node (lf 4228309015) (lf 8412670159695316156468) (lf 4228309015) (lf 4228309015)) (node (lf 14698569875) (lf 1130525561388253192) (lf 14698569875) (lf 14698569875)) (node (lf 2056427) (lf 7453277320681902964756) (lf 2056427) (lf 2056427))) (node (node (lf 1318945) (lf 1035922479140667416) (lf 1318945) (lf 1318945)) (node (lf 105565935550638) (lf 117659958689846) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101304989) (lf 1130525562998865952) (lf 15101304989) (lf 15101304989)) (node (lf 3473693) (lf 7453340374375221149722) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221601413) (lf 3408215) (lf 13221601413) (lf 13221601413)) (node (lf 96768164659336) (lf 9150395794262824747036) (lf 96768164659336) (lf 96768164659336)) (node (lf 12101532530700077006856) (lf 8634103152771341254720) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 131407277777063) (lf 7453160220494521352200) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1204243) (lf 1026906486276390940) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 8265060173910305767468) (lf 11745452199) (lf 11745452199)) (node (lf 8707854109071898083468) (lf 1053959969005453398) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407344877742) (lf 7231817308207136849932) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 32437673615379) (lf 13691347020) (lf 32437673615379) (lf 32437673615379)) (node (lf 4362526773) (lf 8634112153373526245428) (lf 4362526773) (lf 4362526773)) (node (lf 12618104422856248672278) (lf 1130525561656688652) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 991297) (lf 7010456384819777716246) (lf 991297) (lf 991297))) (node (node (lf 123158188531868) (lf 1053942375476805656) (lf 123158188531868) (lf 123158188531868)) (node (lf 12953452704) (lf 9150639002936354357302) (lf 12953452704) (lf 12953452704)) (node (lf 69825364418639) (lf 1130517866820010022) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227943) (lf 8781505950983259668512) (lf 3227943) (lf 3227943)))) (node (node (node (lf 106507) (lf 3539301) (lf 106507) (lf 106507)) (node (lf 102816082649251) (lf 102265050841116) (lf 102816082649251) (lf 102816082649251)) (node (lf 15638077641) (lf 918844283602698312) (lf 15638077641) (lf 15638077641)) (node (lf 1621361843598311496) (lf 8191093033839028895752) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 46731190542357) (lf 94566456066055) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953460911) (lf 126455380754476) (lf 12953460911) (lf 12953460911)) (node (lf 1958095) (lf 136354475212896) (lf 1958095) (lf 1958095)) (node (lf 2056403) (lf 8560172032700990390284) (lf 2056403) (lf 2056403))) (node (node (lf 18143888236565) (lf 1053962168901124186) (lf 18143888236565) (lf 18143888236565)) (node (lf 32439015923739) (lf 102266795671606) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711868629) (lf 1130491477466808342) (lf 16711868629) (lf 16711868629)) (node (lf 3260681) (lf 8781397859094644441110) (lf 3260681) (lf 3260681))) (node (node (lf 15235113123) (lf 1053952271081603096) (lf 15235113123) (lf 15235113123)) (node (lf 46734412128323) (lf 7527172404258653405242) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332689952801) (lf 1130514568956166192) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260721) (lf 7010528451209908797478) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309887) (lf 8560199070791429079082) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 1117010363385823256) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 123157785346106) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 1130525566220091472) (lf 15369789603) (lf 15369789603))) (node (node (lf 918828891447050372) (lf 3539315) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304007577771) (lf 125354795368476) (lf 130304007577771) (lf 130304007577771)) (node (lf 129207314800843) (lf 123158993305676) (lf 129207314800843) (lf 129207314800843)) (node (lf 130307900137643) (lf 8191264170624869285896) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 954862087519248516) (lf 981886979388424199) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3557187621) (lf 8043645206227906461748) (lf 3557187621) (lf 3557187621)) (node (lf 6107603027) (lf 1130485978969063432) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 8191048004439824875540) (lf 7986667575) (lf 7986667575))) (node (node (lf 990878240020267148) (lf 918820090991050776) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 69823216705591) (lf 8043699250522946633782) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245001371) (lf 1130517866014703642) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 7231844337501482516506) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630585349) (lf 3539277) (lf 8781560010671462629438) (lf 4630585349)) (node (lf 127005875364007) (lf 16643981336) (lf 127005875364007) (lf 127005875364007)) (node (lf 117661570236610) (lf 918839885556187200) (lf 117661570236610) (lf 117661570236610)) (node (lf 128108474179749) (lf 7010429355525432049672) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1695919) (lf 128652189450264) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 7084387488397454164012) (lf 4228259887) (lf 4228259887)) (node (lf 130306155323595) (lf 136353669906516) (lf 130306155323595) (lf 130306155323595)) (node (lf 1957999) (lf 8191020978444014092300) (lf 1957999) (lf 1957999))) (node (node (lf 18143619768329) (lf 1008916274136809483) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642841255) (lf 9150539922645040398388) (lf 105015642841255) (lf 105015642841255)) (node (lf 186922681647124) (lf 1130484879725854732) (lf 186922681647124) (lf 186922681647124)) (node (lf 2056413) (lf 7674728321559367811092) (lf 2056413) (lf 2056413))) (node (node (lf 35736342700049) (lf 981883680853491736) (lf 35736342700049) (lf 35736342700049)) (node (lf 4362592289) (lf 8634058111277509328950) (lf 4362592289) (lf 4362592289)) (node (lf 1826911) (lf 1130500274499485732) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 7674755346455666966554) (lf 3211553) (lf 3211553)))) (node (node (node (lf 73735) (lf 3473755) (lf 73735) (lf 73735)) (node (lf 127555161325704) (lf 7379517370382741323804) (lf 127555161325704) (lf 127555161325704)) (node (lf 13490495625) (lf 126456722931776) (lf 13490495625) (lf 13490495625)) (node (lf 15504007335) (lf 8781325793804024987656) (lf 15504007335) (lf 15504007335))) (node (node (lf 10134659219) (lf 85771236130844) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 116559775957036) (lf 16040452263) (lf 16040452263)) (node (lf 7449747535) (lf 123159932829786) (lf 7449747535) (lf 7449747535)) (node (lf 1076488969238724782) (lf 7231844329804901122060) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 85232590831888008332066826) (lf 1008922874092453972) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120705079) (lf 1053941277307781172) (lf 8120705079) (lf 8120705079)) (node (lf 1827031) (lf 1130491477332590612) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 8191048005539336503318) (lf 3195139) (lf 3195139))) (node (node (lf 2885984291) (lf 864793387331960856) (lf 2885984291) (lf 2885984291)) (node (lf 1614019) (lf 1116992771602710582) (lf 1614019) (lf 1614019)) (node (lf 105785658223678075989245982) (lf 1130500274902138922) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162411) (lf 8191264183819008819232) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1155211) (lf 3342697) (lf 1155211) (lf 1155211)) (node (lf 8633913991695816810658) (lf 864776898818342940) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1663051) (lf 963880279876485192) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 7010528434717234380808) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 83417800140907063963435012) (lf 963869285632622644) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691421747) (lf 1053936879261270060) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 1035953267077333092) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 8781559983183671934988) (lf 1728691) (lf 1728691))) (node (node (lf 1279039888305635348) (lf 1026943867054456843) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414162721943142426) (lf 7527136373262611120182) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101239497) (lf 1130500273559961622) (lf 15101239497) (lf 15101239497)) (node (lf 3195149) (lf 7453277321781414592534) (lf 3195149) (lf 3195149))) (node (node (lf 55528894341157) (lf 1008918473160097816) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042054213) (lf 7822338323837052616762) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321425) (lf 1130534360165761072) (lf 15101321425) (lf 15101321425)) (node (lf 3506485) (lf 8191147093527231856678) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 7453340386469849055280) (lf 1597573)) (node (lf 1368103) (lf 14630469656) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 1035930177333149754) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442819) (lf 1130534363923857512) (lf 15772442819) (lf 15772442819))) (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 1116978477951549468) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058124478226456714) (lf 126457528238156) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 9224444023324234498250) (lf 8781695088973470040072) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 84022336846697872777953286) (lf 12482723851) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 99517816152213) (lf 105565196386356) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430150867) (lf 1130494775062216712) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 7231844334202947633172) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228128799) (lf 1053928081825431576) (lf 4228128799) (lf 4228128799)) (node (lf 96114251527134608588390430) (lf 8633995060882726027318) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9224362949183415074970) (lf 1130493677161185312) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293463) (lf 7453223280784909303834) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483200005) (lf 3342673) (lf 8191291228506517274698) (lf 2483200005)) (node (lf 15637733541) (lf 6715425576528734748700) (lf 15637733541) (lf 15637733541)) (node (lf 126458200178882) (lf 117660629778496) (lf 126458200178882) (lf 126458200178882)) (node (lf 9003074083391570215076) (lf 8559955857719852957704) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3288473613) (lf 9329164312) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 837764097147093036) (lf 7449468971) (lf 7449468971)) (node (lf 121510062301325) (lf 123159664394326) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826438324271) (lf 7010438364923710062604) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 2214797333) (lf 13422911560) (lf 2214797333) (lf 2214797333)) (node (lf 135802505322647) (lf 8634058110177997701172) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295916741) (lf 1130493675819008012) (lf 14295916741) (lf 14295916741)) (node (lf 8523735135) (lf 7674755343157132083220) (lf 8523735135) (lf 8523735135))) (node (node (lf 87046200935750735069642768) (lf 12080021528) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4362477601) (lf 123157516910646) (lf 4362477601) (lf 4362477601)) (node (lf 53332690034719) (lf 1130517866685792292) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326241) (lf 7231862355198526914592) (lf 3326241) (lf 3326241)))) (node (node (node (lf 40133852274697) (lf 3342687) (lf 40133852274697) (lf 40133852274697)) (node (lf 58827831894059) (lf 8412535038512355262492) (lf 58827831894059) (lf 58827831894059)) (node (lf 1908937) (lf 1053947874377547840) (lf 1908937) (lf 1908937)) (node (lf 9076870068535266394278) (lf 6125039683181291503624) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403111059) (lf 954857688331354156) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 8634058105779951190060) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448523) (lf 128657491050586) (lf 14027448523) (lf 14027448523)) (node (lf 1666396739890462770) (lf 7453232280287582666764) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 120407060603027) (lf 116557561708628) (lf 120407060603027) (lf 120407060603027)) (node (lf 8120606745) (lf 7379535399074901999670) (lf 8120606745) (lf 8120606745)) (node (lf 16577650839) (lf 1130500273425743892) (lf 16577650839) (lf 16577650839)) (node (lf 3260675) (lf 8560009908611962896406) (lf 3260675) (lf 3260675))) (node (node (lf 11208532131) (lf 102263037575192) (lf 11208532131) (lf 11208532131)) (node (lf 1663171) (lf 7896071256936496496698) (lf 1663171) (lf 1663171)) (node (lf 122610245099727) (lf 1130514568553513002) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309867) (lf 8191120070829955956772) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1155085) (lf 3506539) (lf 1155085) (lf 1155085)) (node (lf 8633913991695749628042) (lf 9150503880653881835548) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 58829979607107) (lf 1008916276150272072) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712016101) (lf 8781415865796572561416) (lf 16712016101) (lf 16712016101))) (node (node (lf 99516339626131) (lf 837769590141796359) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959840787) (lf 7084369478396991160372) (lf 3959840787) (lf 3959840787)) (node (lf 12396644407632502259728) (lf 15301853284) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007253) (lf 5903633724897170210836) (lf 2007253) (lf 2007253))) (node (node (lf 88521223397525) (lf 123154631475296) (lf 88521223397525) (lf 88521223397525)) (node (lf 1126004372998078634) (lf 8412580088802280210486) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123159665344712) (lf 1130517865746268182) (lf 123159665344712) (lf 123159665344712)) (node (lf 3326221) (lf 8781505945485701529622) (lf 3326221) (lf 3326221))) (node (node (lf 10773348927598900822020) (lf 981901273039798296) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125907571876035) (lf 9150503897146556252218) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101304993) (lf 1130517868430622782) (lf 15101304993) (lf 15101304993)) (node (lf 3227961) (lf 7453367402570055188518) (lf 3227961) (lf 3227961)))))) (node (node (node (node (node (lf 548869) (lf 3473723) (lf 8781559997477323096102) (lf 548869)) (node (lf 125906229436579) (lf 14227767320) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840344261) (lf 8043744288718243676218) (lf 125907840344261) (lf 125907840344261)) (node (lf 6913040483) (lf 1130534361507938372) (lf 6913040483) (lf 6913040483))) (node (node (lf 81000834017446539126980612) (lf 3309935) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 116558702215196) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813212455107) (lf 126457259802696) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076604459) (lf 8560145008904202862600) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117110136348821) (lf 1053942377691824182) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550856883) (lf 8633895980591412068404) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556937) (lf 1117019159881777254) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147479) (lf 7674521155976508391444) (lf 8121147479) (lf 8121147479))) (node (node (lf 88521223348365) (lf 15704342539) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564735) (lf 864791192469504054) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 1130494776270176282) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 8191264178321450680342) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3244363) (lf 8560199074089963962416) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 123153758814232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430101705) (lf 12483280954) (lf 14430101705) (lf 14430101705)) (node (lf 1603338648727339076) (lf 7231754255613330292744) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 647179) (lf 98965375057944) (lf 647179) (lf 647179)) (node (lf 1062946280693907620) (lf 810742499382820908) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535388921869) (lf 1117004866230616140) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726117) (lf 6124985642184786214924) (lf 15906726117) (lf 15906726117))) (node (node (lf 12215050386) (lf 1053947873035026443) (lf 12215050386) (lf 12215050386)) (node (lf 1499191) (lf 112162266251316) (lf 1499191) (lf 1499191)) (node (lf 14430134467) (lf 1103492968507588616) (lf 14430134467) (lf 14430134467)) (node (lf 991337) (lf 7231889370199221420052) (lf 991337) (lf 991337))) (node (node (lf 4228112407) (lf 981879282806915096) (lf 4228112407) (lf 4228112407)) (node (lf 864796144299327662) (lf 116560447045686) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14832853149) (lf 1103492970118201376) (lf 14832853149) (lf 14832853149)) (node (lf 3293467) (lf 7453250302382673575962) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221568645) (lf 3490133) (lf 13221568645) (lf 13221568645)) (node (lf 15637815461) (lf 8486313007608072929308) (lf 15637815461) (lf 15637815461)) (node (lf 57729796874249) (lf 123158187999296) (lf 57729796874249) (lf 57729796874249)) (node (lf 13208400242012188368994) (lf 6272568599774962565128) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 3288604689) (lf 954848892238331932) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 109962706092076) (lf 11879702695) (lf 11879702695)) (node (lf 8707800064226900869260) (lf 126458199326806) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407411994831) (lf 6125012663782550487052) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 50029859676187) (lf 1053954472319729740) (lf 50029859676187) (lf 50029859676187)) (node (lf 1107986125593821334) (lf 8634103146174271488052) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9003002017000365523092) (lf 1103492968776024076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040481) (lf 8781650059574266019860) (lf 1040481) (lf 1040481))) (node (node (lf 123708011454621) (lf 900819985864507416) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953567392) (lf 126456051843126) (lf 12953567392) (lf 12953567392)) (node (lf 69825364451415) (lf 1130507971215212582) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309861) (lf 7453250305681208459296) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205143287027277830) (lf 3424613) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90068884532266470469812234) (lf 7527109337371195686940) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15638012101) (lf 8043699260418551283784) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738633) (lf 8560009900915381501960) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7748434236364146507923) (lf 1035922481624170540) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1369129474381414416) (lf 123156845821996) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14966972619) (lf 125359358771296) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 7453340366678639755276) (lf 2023635) (lf 2023635))) (node (node (lf 8043618171440365453450) (lf 14362435670) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1405189058732654616) (lf 8412553067204515938358) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 16577650839) (lf 1130525562193559572) (lf 16577650839) (lf 16577650839)) (node (lf 3178761) (lf 7010510428015306260502) (lf 3178761) (lf 3178761))) (node (node (lf 12013854883) (lf 954873077803057176) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 105565599039546) (lf 1613893) (lf 1613893)) (node (lf 122610177982670) (lf 1130507971886301232) (lf 122610177982670) (lf 122610177982670)) (node (lf 3178801) (lf 7674755351953225105444) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286739) (lf 3211583) (lf 7453367404769078444074) (lf 286739)) (node (lf 12148056197) (lf 1008923970718318616) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289221) (lf 119859250413626) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 1103509465611436106) (lf 15504023779) (lf 15504023779))) (node (node (lf 112711552966797) (lf 3424627) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351106279510409228) (lf 8634058096983858167836) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129206375243971) (lf 116561923440716) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407546245291) (lf 8191237149027105013768) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 954862087519248530) (lf 864793387331960839) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12550824083) (lf 8633913994989921583156) (lf 12550824083) (lf 12550824083)) (node (lf 123159329734856) (lf 16644030584) (lf 123159329734856) (lf 123159329734856)) (node (lf 8523800631) (lf 7010456383720266088468) (lf 8523800631) (lf 8523800631))) (node (node (lf 720662262378037388) (lf 16644137080) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 69823350956087) (lf 9150485880549023481910) (lf 69823350956087) (lf 69823350956087)) (node (lf 1558297154224209946) (lf 1130511268944838682) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227925) (lf 6125039693076896153626) (lf 3227925) (lf 3227925)))) (node (node (node (lf 872488965) (lf 3375437) (lf 7674755366246876266558) (lf 872488965)) (node (lf 15503581351) (lf 15704342552) (lf 15503581351) (lf 15503581351)) (node (lf 15503843523) (lf 900825487046672448) (lf 15503843523) (lf 15503843523)) (node (lf 128108474425509) (lf 5534689829625983565832) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 81605370723245044590002182) (lf 117657073008664) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 8633895976193365557292) (lf 1433647) (lf 1433647)) (node (lf 1495239061920104460) (lf 1026937271729553492) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906676909) (lf 7231790286609372577804) (lf 15906676909) (lf 15906676909))) (node (node (lf 18143619768341) (lf 918844284475113544) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691307031) (lf 8486457135990288580660) (lf 3691307031) (lf 3691307031)) (node (lf 8043744303020015894674) (lf 1130531058946473992) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056411) (lf 8781442893991406600212) (lf 2056411) (lf 2056411))) (node (node (lf 53328528793625) (lf 1053936877918584856) (lf 53328528793625) (lf 53328528793625)) (node (lf 105015844192430) (lf 963870384271835190) (lf 105015844192430) (lf 105015844192430)) (node (lf 14832804045) (lf 1130534359092019232) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 8191210137324945391642) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 11074183301) (lf 11074183301)) (node (lf 127555161342116) (lf 810733703289798684) (lf 127555161342116) (lf 127555161342116)) (node (lf 14027399365) (lf 125357211287616) (lf 14027399365) (lf 14027399365)) (node (lf 16577798375) (lf 7674521149379438624776) (lf 16577798375) (lf 16577798375))) (node (node (lf 1543675923) (lf 1053928084040663068) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 8633995055385167888428) (lf 12819226795) (lf 12819226795)) (node (lf 1695823) (lf 136353804124246) (lf 1695823) (lf 1695823)) (node (lf 1076488969238724782) (lf 7453178237092054122508) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 50031738740763) (lf 963886877818667092) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691421721) (lf 126455917625396) (lf 3691421721) (lf 3691421721)) (node (lf 1540295949585891350) (lf 1130534357749841932) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 794689) (lf 7231817313704694988822) (lf 794689) (lf 794689))) (node (node (lf 15033958561) (lf 12214255640) (lf 15033958561) (lf 15033958561)) (node (lf 1597507) (lf 1053942376819408950) (lf 1597507) (lf 1597507)) (node (lf 105784551419033653416149022) (lf 1130525563401519142) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260711) (lf 7453367399271520305184) (lf 3260711) (lf 3260711)))) (node (node (node (lf 221195) (lf 3359079) (lf 221195) (lf 221195)) (node (lf 129205167055019) (lf 837755301054070812) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027399305) (lf 116561655005256) (lf 14027399305) (lf 14027399305)) (node (lf 1621361843598295112) (lf 7231871349203642138632) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 46732801155093) (lf 94567329153068) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460909) (lf 9150620983040286703660) (lf 12953460909) (lf 12953460909)) (node (lf 16040845519) (lf 15033417824) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 7674755338759085572108) (lf 2056371) (lf 2056371))) (node (node (lf 18143888236557) (lf 14630469643) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414164371814629418) (lf 9150422830154240180278) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101255881) (lf 1130493676490096662) (lf 15101255881) (lf 15101255881)) (node (lf 3293449) (lf 7010528442413815775254) (lf 3293449) (lf 3293449))) (node (node (lf 8338730055520019054755) (lf 13422362648) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042021443) (lf 8043681238323460374586) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510338081) (lf 1130517867491098672) (lf 6510338081) (lf 6510338081)) (node (lf 3309873) (lf 7453250308979743342630) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 8781559999676346351658) (lf 1138821)) (node (lf 125905692565637) (lf 117656200593432) (lf 125905692565637) (lf 125905692565637)) (node (lf 7822338331541218279556) (lf 125356808634426) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772475619) (lf 1130534362313244752) (lf 15772475619) (lf 15772475619))) (node (node (lf 918828892453707914) (lf 3252619) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 95119232770189) (lf 1026906485403975708) (lf 95119232770189) (lf 95119232770189)) (node (lf 129207314768067) (lf 1008918475173527628) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411962059) (lf 8560199052099731406856) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1237015) (lf 981886982677020730) (lf 1237015) (lf 1237015)) (node (lf 3557187605) (lf 8265006135112823734324) (lf 3557187605) (lf 3557187605)) (node (lf 5704933443) (lf 1130488177992351752) (lf 5704933443) (lf 5704933443)) (node (lf 16712130791) (lf 8781343814799604269076) (lf 16712130791) (lf 16712130791))) (node (node (lf 990879889489035404) (lf 981870486713761816) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 69823216705567) (lf 8265060179407863906358) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956933029675210) (lf 1130525562596212762) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211543) (lf 7453205266386399789082) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 8781587032269226901566) (lf 1409392645)) (node (lf 1035927981531652258) (lf 1032216) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 126457663258818) (lf 116561118134336) (lf 126457663258818) (lf 126457663258818)) (node (lf 9003074085041039229124) (lf 7231790284410349322248) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13825851530) (lf 196615) (lf 13825851530) (lf 13825851530)) (node (lf 7449485359) (lf 7527109346167288709164) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082829) (lf 14228111444) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324327) (lf 8559955859918876213260) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214797335) (lf 1008916277022687304) (lf 2214797335) (lf 2214797335)) (node (lf 105015642841239) (lf 954862085505450036) (lf 105015642841239) (lf 105015642841239)) (node (lf 1531270608053633044) (lf 1130485979237498892) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007277) (lf 8191237155624174780436) (lf 2007277) (lf 2007277))) (node (node (lf 53328528744465) (lf 1026919677798285336) (lf 53328528744465) (lf 53328528744465)) (node (lf 532543) (lf 119858981978166) (lf 532543) (lf 532543)) (node (lf 53332690034775) (lf 1130507971080994852) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244321) (lf 8191264180520473935898) (lf 3244321) (lf 3244321)))) (node (node (node (lf 188423) (lf 3490139) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 7527091322972686172188) (lf 1400875) (lf 1400875)) (node (lf 1712329) (lf 1035933475868033088) (lf 1712329) (lf 1712329)) (node (lf 16577847527) (lf 5903651732698609958920) (lf 16577847527) (lf 16577847527))) (node (node (lf 10403094675) (lf 837764092583575559) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 9150548925446248644652) (lf 16040583343) (lf 16040583343)) (node (lf 6375989323) (lf 1008926171754922074) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 7453205258689818394636) (lf 811091) (lf 811091))) (node (node (lf 85232590957989897477251082) (lf 1053958870366240852) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120623129) (lf 136351522422836) (lf 8120623129) (lf 8120623129)) (node (lf 14967038103) (lf 1130493676355878932) (lf 14967038103) (lf 14967038103)) (node (lf 3219847) (lf 7010483406417541988374) (lf 3219847) (lf 3219847))) (node (node (lf 2886000675) (lf 981886979388424216) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 7379562422871689527354) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195735) (lf 1130507971483648042) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195179) (lf 7453232293481722200100) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1269899) (lf 3359083) (lf 1269899) (lf 1269899)) (node (lf 8633859947400709554314) (lf 900805695837372444) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50032947060803) (lf 8265123239698251857992) (lf 50032947060803) (lf 50032947060803)) (node (lf 16712016103) (lf 7231889363602151653384) (lf 16712016103) (lf 16712016103))) (node (node (lf 83418980732527781374738436) (lf 12080021515) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959857203) (lf 136350985551916) (lf 3959857203) (lf 3959857203)) (node (lf 101553310987325458780586000) (lf 128658162139236) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9224480056518695862450) (lf 8191291194421656813580) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1279039888305635340) (lf 1053965465221333003) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015911276715) (lf 7822284278442500816950) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711950549) (lf 1130507970141470742) (lf 16711950549) (lf 16711950549)) (node (lf 3244301) (lf 8191147084731138834454) (lf 3244301) (lf 3244301))) (node (node (lf 55528894275589) (lf 1026932871938015256) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042086981) (lf 8043699252721969889338) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321377) (lf 1130511271360757822) (lf 15101321377) (lf 15101321377)) (node (lf 3522869) (lf 7453340380972290916390) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204363) (lf 3408201) (lf 7453367408067613327408) (lf 1204363)) (node (lf 56628540137507) (lf 1117012562409111576) (lf 56628540137507) (lf 56628540137507)) (node (lf 8412670172896167501956) (lf 128655343566906) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772442787) (lf 5460866824533992112136) (lf 15772442787) (lf 15772442787))) (node (node (lf 385041) (lf 3416479) (lf 385041) (lf 385041)) (node (lf 130304007577765) (lf 6715425585324827770924) (lf 130304007577765) (lf 130304007577765)) (node (lf 8634058123378647646346) (lf 1035940072937799756) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9224444023324234498218) (lf 5534689831825006821388) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 84023517438318590189256710) (lf 12483387450) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134152566751396) (lf 864790092957876276) (lf 134152566751396) (lf 134152566751396)) (node (lf 14698586323) (lf 1130496974085505032) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 7453205263087864905748) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375612447) (lf 10469212184) (lf 6375612447) (lf 6375612447)) (node (lf 96114251522628260181950494) (lf 112162400469046) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9224371956382669815962) (lf 1130494776672829472) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162395) (lf 8191093043734633545754) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630814725) (lf 3375445) (lf 8560226109981379395658) (lf 4630814725)) (node (lf 11879637129) (lf 7084360458003596869660) (lf 11879637129) (lf 11879637129)) (node (lf 1646665) (lf 963875881829974080) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 8781316786604770230280) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5435957261) (lf 774704907143184412) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 8043645201829859950636) (lf 4228243495) (lf 4228243495)) (node (lf 130306155323533) (lf 1008923972731666518) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438291535) (lf 7231799293808627335180) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1677893641) (lf 963882479772155980) (lf 1677893641) (lf 1677893641)) (node (lf 135801968320663) (lf 119858847760436) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295916693) (lf 1130494775330652172) (lf 14295916693) (lf 14295916693)) (node (lf 8523735103) (lf 8191264177221939052564) (lf 8523735103) (lf 8523735103))) (node (node (lf 87046201075363972919820312) (lf 1116991671687872536) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 532513) (lf 1008906380545622070) (lf 532513) (lf 532513)) (node (lf 69825498701911) (lf 1130525563267301412) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178789) (lf 7453223284083444187168) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9739988966106397196292) (lf 3408225) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831861283) (lf 8486322014807327686684) (lf 58827831861283) (lf 58827831861283)) (node (lf 1646729) (lf 136352327729216) (lf 1646729) (lf 1646729)) (node (lf 1908841) (lf 7010483398720960593928) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 963864887586111532) (lf 12013723795) (lf 12013723795)) (node (lf 1369129474381430828) (lf 119858310889516) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1712335) (lf 9150639022727563657306) (lf 1712335) (lf 1712335)) (node (lf 2056437) (lf 8191102043237306908684) (lf 2056437) (lf 2056437))) (node (node (lf 120409073885339) (lf 981902375839809622) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120705049) (lf 7527109351664846848054) (lf 8120705049) (lf 8120705049)) (node (lf 14967038163) (lf 1130507970007253012) (lf 14967038163) (lf 14967038163)) (node (lf 3285391) (lf 7010501420816051503126) (lf 3285391) (lf 3285391))) (node (node (lf 11476967587) (lf 900825483422728216) (lf 11476967587) (lf 11476967587)) (node (lf 1728707) (lf 8043645209526441345082) (lf 1728707) (lf 1728707)) (node (lf 1008928926708973774) (lf 1130517867088445482) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3375405) (lf 7453277329477995986980) (lf 3375405) (lf 3375405)))) (node (node (node (lf 24740152582149) (lf 3539307) (lf 24740152582149) (lf 24740152582149)) (node (lf 1417261) (lf 8043735265026314502172) (lf 1417261) (lf 1417261)) (node (lf 99739700883462732043010058) (lf 8486529204579442917448) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638241481) (lf 7453277314084833198088) (lf 15638241481) (lf 15638241481))) (node (node (lf 117108525670547) (lf 837769595577647158) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282405043) (lf 7822239241346715402292) (lf 12282405043) (lf 12282405043)) (node (lf 12396644407632368042000) (lf 128658296356966) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007221) (lf 6272568606372032331796) (lf 2007221) (lf 2007221))) (node (node (lf 88521223397517) (lf 15301640203) (lf 88521223397517) (lf 88521223397517)) (node (lf 1126004372998078618) (lf 8486367065097252634678) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136354475983060) (lf 1130525562327777302) (lf 136354475983060) (lf 136354475983060)) (node (lf 3162383) (lf 7453367393773962166294) (lf 3162383) (lf 3162383))) (node (node (lf 11611185315) (lf 1008922871206674456) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289283) (lf 7896161328929044070458) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709890896033) (lf 1130525565012131902) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277113) (lf 7674728331454972461094) (lf 3277113) (lf 3277113)))))))
set_option maxRecDepth 524288 in
private def p39245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xea4838c6ef0dc60d1a578c8a11119097e8778de50e6207cc55e872d15ea097412f88ef11da028c8698aeb00e21bbc371910f078636bc1d780b7064e133c5788dd3068e088487487cd1b361d6c3c180af0192385c88584dd221a386a578c6df046209045788e1d0cc241c2887c3b121de37943988abd0e5a2bd412e88ed00e2028c6fa90df1c2e23bc878c4df016d43be398872d06c701e487741f3a1e20ec40f980a30e5e01c48878e1b221602c405a82af05a60b246e98df500b20d8a885c0710762028c39883af064e0ce46e9805903ae0ae411087c90f9a1d4c3ad87e70f0644446fa910b05b9444605183c31b5e444405b84cf09c202bc889c0c91c2d44466d7873500ea01dc6a781931b3605bc45f510f80e243c41d881f301461cc486b9103075e0c9c19c8dd300b2075c15c82210f9a1d6c3c180af22160f0c6d780bb0192353c70b807521d202dc6cd84dd221b1624709510b876237d486f80bd0186385c6a78d3100ea0104882c06b016e140404a5103a1ae1cbc39680b1016a0abc16982c921d2374c6fa8d9b00b2439c2c490df017a440c70944b7896e1272878c1f30e620ea41d5832706720abc16482cf1ba637d46f2805903ae08843e487530fce43c2881c49d21ef385c25b8d4ea1e31d2416f50cb8196385a0f9c0a30e621cbc6c090f71c3607cc1d580b5059e179c6f285492206420606680d3219507ce87b8e1b1b02015c051872f076207cc05880b5055e0b241678df51bca01c41b1c7ed21be36bc13ad05f1c2d07ce1d890f71c36360405190d315d61cc4397872d0dde1b8c1d78327068e08a413a8de5220a366c069836303e60f3c8788e1300f64202878c72d08fa23a488441f38f2e1d5c3aa87950ea61dcc069807100ae07cc016801503aa3704027804b047635a46a78d31017205c4041436380ae1cbc091811d0a9204dc87885e083e70ec402b87950f2e1d4c3ab87f90eaa443410d8363221637040f98014a21b0ec43778313212e0d8411d81391a61442e10d836303ee3702884c4eb016d0d8e3a28362a20b015c398872f0dde1b7c03b81690032033406b8d69064204cc10d811d1b821e5418c87530ff20d8287bcd8100ae028c86987310e5e1bbc36f90d70b8e43ec03985891b3601dc0b490f70032009406680d71bca35a488183b1220a0ebc193812306421e5410d87531b821efc0ea9107863200f40fc510580ee1cbc3988165014602d415782c91bea1fb48738daf017a05fc6a7510380ae1cc41d483ab064e0abc16981231ba644063ce81d721ff088487ec7630fa143ee397872d21a943e63e880af0ec61e1a874c7310e5e43a287bc7310e5a43be1678278a1db417c70d40a38e6243ac6d790ef07560f0c0518df4a1d71cc439781990336366c6c080a980ee43a2051c73121de0eac1d883af064e02ac051809d0e5e1cb416d82dd079a1f9c3f487530eae1f243ba90ed016609e48758de51c3613842738e171c2602a46e983391b0206846cd816502fa05fc6b48d4f094e00dc04340a9815602a487ac1d7044143b639790ed1b3606840d28d811c3643ce2ab85e6a1db1cbc03b90ed21d6178c70d50ef8e621cbc05880b521d6386c2f385e321de366c0b480dd1b02066c878c5f71b5d43be0d085571b0143b6398872f02ca05a40e380dd1b5e066c6c050eb8e621cbc0d481a51b02366c874c0dd02d1439e16e90e5815e438e3f390e191361dfa86fc72f0e5a032c16e87e70ea61dfc05784d121a91fb6398872f018e0b743f387ed0ea61d7c3bf87b9015e435c70d85e30bd207040b590db02ca366a86ec2470799436e0b5816d02de35a46a790d98092024286bc72f0e5a135c86ad0991c25434e86986e30dbe19f439550d3a19e2bda868c3cd0755433e3a28af8a19b1bac37182310cb9432e8638d9aa193084484b50c78e621cbc862c07702d1430e39890c185ae0eaa85fc1e703d21bda85ec14b02e942e637f90b8a1771c442a550b985fe0c8285bc1e30055217e420889f10bd42d628a8534911f223c36e47ab8f56210e44c8842a1670dc442bc85710c22022858c83f10a3228442850af8a9642b641f884b9142212a3b2c7f50eca211c29a50ab8dee188601280270c4142a638a811b0a99429e37586e120ad42961678272a1470b3413b50a18a2614ca0f0c1e103be0e0a84fc37f070601e40ef82cf04ed157e2b2855f01cd42762d581caa1370c7406c810a89330f7424c509980f613941ee84a0a12f1bfc18f4c9d9936328c3308c9ca12b0b84849c7c92123226c3f343838e620e0a847c4eb0aca177a406c89b10194236442879aa11710dc844c6490c9e1bda843c301063d4216059802a83c707840f186f6a107139421a508189ce128283fc46f00d541f627780b6a0f716ac264507989a213ea83bc46900d541d62c3905f20c941ce06a810c899b16ac26650718dc61cac57d506f8bf241b6270850ca0d71cb43988c22a0d3226c41b449980f6139424c50678bfe1cea832cd290b1234b2831c4df089e41861ea8436a0b3137c82c505f8bf213842f1505d89be116c21b446588ca01aa82dc4df08b610d282cc45b0a19081e10c82070055415e2d9873a90cb227c43250558b561cea829c4790b21414632c904a8a0b141405b504f81ca058a826c5210a4600aa825c1e5059a08da824c5b70a32162a823c4f50891) (ReplayFast.packedGroup 6 0x432e44287a4a1030b4c3988229075d051e398872d21d5028e39987310e5a028c8658075028e44bc1699081054e43ae0f2827ca103028c3989137225e44646d790eb028e370419383391b02015c09b9081023a1e543a98767047e34c401980c100bd44be0a38dc11ba6074c02c80a304fe1ccc398912f013a02ac8758daf223237d415382cf075e0eac89dc327076244a289cd09305b944be051912f226a37d289bc2ef075144d6164873122630bbc1d5512f828e37046e981d3219601d4051827f0e661cc439682db054e0b3c13e801b004a431c6cd806f225e433406580c31c2e41fc698512f859e432c03a9111899e02da866c2b300b21cc405790e70f060ec43ad83a90f9a0c9c1104147a196028c14e8df5052e3794158807104fe1cc4866816b222e366c0a382d3075e0eac19c83b1079a360411d8057034234c406190ec828f374c88890cb01460a746fa81471a620a5c6f28dd303ae0164866827f225d23b647687c8a1db1cbc876512f818605ac88b8d9b056201c439781c9225e0ec43a987d504c20514876d0df21ce385c86b90ec828f432c05182971bca374c02c90cd02d6445c6cd804b00ea024c14e8df5056201c413f87310e5e44c403581cb0392141c1d88e1721be051c0a28c0ea263374c888d1111b5d44960d0811ca19b44c419390cb01460a746fa90cd1a6201548928daf052e3794158827f0e6244d41d582d31ba643d43e48753225d44d686591251b5e44cc6cd9131064e028c14e8df5219a34c40618055052e3794158807100ea09fc1d883a5225e02dc3a984cf0f92439c87a81a11ba60ce46c0513382fe445a897c0c300aa1d9c3f382dd076207240c3912ea263432c051829d1bea433469880c300aa0a5c6f282b104fe1cc41d483af07620b4c6e981d705ba1f9c3f587530eb61f243b58221065e360409380d5225f35a4896c031027e017a866d0cb01460a746fa82971bca0ac4038804b00ea09fc398823b1ba6075c86683a9076201ac89687c90ea61f9c16e80cb08b6385a896c05904420cbc6c090e9025a159422d8d9b1c36385c0d290dea19b432c051829d1bea44946d7823b1ba60a5c6f281d700b20ac4038807504fe1cbc39686ef0dc61b7c193834721d208846cd87c90f96083412487530eae387439590cd0fce1e843eb8263225a02dc1d281c9030e023c6b4849d193a0344709847902aa0274170512da196028c14e8df5052e3794158827f0e6202d41d583b105ba032c895c4df1c2d449689282d31ba6444686580a3052e37940eb8059053a37d406381ad056209fc88883bd064e44a616e90930441449e44d87c8a24b06b486580a3053a434639890d0a20b22743d050cb814609d416487310756028c17782758e661cc439682a9055a01e4167827491830ab413ac1df04f9028e8778de5118244646fa80a30506353c03a82811b82012c04881871ad205fc6cd90cb02d609d2865c04b027e34c4414c45f00d509d605190ef1bca230488c8df50506353c03a82811b82012c04881871ad20ac4038872f01a2432c4148d8100ae0684882811d0f321d6c3c180af21aa435c7098e1b09a209d2414c0a321de379446091191bea0a0c6a78075050237040258091012a20a486a8e130b12386c2ab87310e5e179c2f080b5038e0eaa86ac72f0e5a4262414c72f0e5a20a486a50ff815e1e8487bc89d0f01275e2fb85e2905337d41418d4f030e35a406884a300e21cbc39690f71c2e13444eb88290ebe1e940ac825b1435275e03887310e5e120c12d89d6a1ef128c397905f0976386c70390d7034a43fa865c8c1223237d439790cb1c26032c70b905f1c36162487b51198e620b241e183aaa1ef1cbc50e50cb814643bc6f287310e5e1cb403d90cb075602d416490f6a197446403d88c1074a0f0c05b8df509ba432a88cc07b1182028c8778de50e621cbc39683a9075e0f0c05a90f79bea127414180cb21ed44163988327065e0ebc1698dd2a1ff0f440aa847f0f4a221441450db80e20ac41de80c7223d23066d790ff21b6230287fd0ef1bca444488c83391ba60ae40eb8059064e36bc8758071027a35a406a81290aae386c86b9105015e43fc3c348c1a1de379405188c12222446419c8dd30572075c02c83271b5e43ac0389105224644841648df491831cd4398872d00ea01dc0c988cf04b62302891c059077a08840dd87c911361eca890c731075602dc1d884cf223f06ec88ec0af223743843d951059b5e02ec06080c9018e353c6988e171bea01d402082c92209446688883271b5e43ac39886ef0dc6360402b8137068e0b4c1d583b1079a420408e87950ea61ecc86d81bb018208fc69850db82d6445c86d8d9aa22f1cc4397911580ee059286dd0db02de01d46a751118e620ea41d782c90799443e3a9876700bd443606a8126a2070884869c79b110a1f3a56fc0c3157b047402f89b38f2a23b644d87668fdb22743c6425f808241fa0f9c4a308fd028e051872f15bd028e05190ef1bca01c4398872f0e5a07cc47688ef157a2bd412e89b30762097c05a82d305920e946e98df51566437c3f68e171b5e417c70d9103065e36024d9d0ef1bca07cc39883ab158a02d41648df521a60ef46d7910d15b226cc0e7835f0ae22bea886c8ef21d2366c397872d0a92179c70d85891c261284885c0270251434e39883ab05a6)) (q (ReplayFast.packedGroup 6 0x2be46c5809b00ea0b0402c87310e5e348406080c51b4637bc82f824d04a637c4025917d0eae1f2c8a48223064e19041d780b508b2460e2ad843aa2fb01d48b687d7104a137c25b8ded0d0e1624131848304fe128c04a44b780ea1cbc39684b68ebf43a404e8acf01461bb46e282c100b235d48bd8dd503ae45f469080c11b4644cc1978d8b0442034c3e7875f0f36460609c811ca2fb2b3c8bac041105145be39886ef0dc60d1c1e683a8a1d32b3c03a86ed1b8a028c8ba917b1baa45f405a918121d245ba8c0c72f0e5a2be46c590991bda1a1c8bf91451be145fe39790f2a2fb1bb46e280a3159e45ec6ea81d700ea45d48b682c100b21cc437786e3075e0c9c1a38221016e2be43e68d8b0eb61e0c05781a509d637c28bdc0750e621cb41678279052e09f400d824d22f3093c8bbc46100d545d6398872d00de01c46c58dd5218e0b3c8b8c02504f945be6ba916d0582016405787830eb61f34197914980b21cc4396822121ea07446ea82cf04f943a603a90e9229241c68998da2959f028c8b686ed1b8a0b0402c87310e5e09d46a190ef00da375483883a9159e45bc05783af016202d48748da322e235d48a481a9222e37c48b9c1c70bc543a60cc819b1b1643a46ba51718e5e2be46c581a521e637c28b7c2c100b21e0c3ad87cd21ea0cbc6ba91678ab604b2567d0710e6209d48778dd51a861bb405180bf017237bc69083af016a459c5678de9808a41fa567cd431b6a0a146a187350e661cbc396909920c637b46f484cb0d0e12a456751678e6a1ccc397872d0dd61b8c32e86792132142c26590d1808e01aa838c6ed014643446f78dc504ea43bc6ea81d70582016419382210f9a1d6c3c18d4300da45b483880af0176459c6d1516d8e5e1cb426c90991bd9459e6a1806d0e5e417c6f884db015e02e469084df22860e9405b801720fd450e30081cea0e31cbc8388af91b1606940cc8df120be368a868cdc504ea43bc6ea81d70582016419382210f9a1d6c3c18d4300da02fc26a80af20e22be46c581a5033237c44fc8da295f301dc87449f989d61cbc4eb48e78bee073a376c0a30e6a1ccc398872f0e5a0b4c376827522ce239c1d583af067208c41e68af91a8635d48a481a9222e05f46f881c71aba417c2f181331bde139c6f684c90d0e129c4fc4af9a1a20a0c3968aed15f22bca868c3cd0e5a34dc0d08d39222e05f469a813311df28b451b86b7145d239e0519167057a01c4376827521de0b4c398872f21a20eac1d783b1064e0ce4118914311de34dc47382811a7a08ec688916109aa136c6a5905f1a99239e69b8057057a01c4473915d21e2352a477c3b10506420426780b711cf1cb447788e90d6e239a8a1c2bd00e21cbc6a18d7500ae450c82f8def017e1354057916b0f0234843ab823b0fae36d414281d504c62bb457cc6b715f1450e6ba82bd00e237c426d916b1a4208ec8a18db5218e445c0be80cd228235728b5c057005e02e409c90eaa2871ccc37586df0476090c6da91430c7237cc142804300d62bac31284551bd142060388283017a42028b3c6ed04ea43bc0518dd51a8245ac86880bd00da0adc169873122ce0eac1d783b1064e0ce46b9908122c20a1c68f823b1b6545ae376827521de350416987350e661cc439783ab075e0ce48688d73228e06a488b817d1bc2071c6ad905f0bc604cc6ef84e70992377425389faa2d31e6408e51678e5e135426d8ddf20be37828b2c0cd01a6431c6c450d185a643428b1d0991b252a8e0698aa2a2c3015c0618139015e1dfc3c187530eb61d9c3cc915f80be000c08e515d8196135487347ef8fde1354695515b81060b743ba9159913a1fa28abc07b09ba02da558c7310e5a2db4558825b179545568a680ae95472a8c0575153912e1e628a8c72d18c2316435b8c54a29f031c1de90e6a29b1e6489fc8970f052a8e3c2908d02391bb61698aa300ea051c051873107560ebc05b83b1079a0ce489986ed04fe44fa3f7c2b7154e439a171c2e30ec71d8c3f7513fa27e13ac8a5d14b1b2e06a46b5514b834206946bf513f8e5e1cb489f8d8b1baa42642758ded1be21a1c8a2c58919b944fe56f84cf2102137c11d8aa6a1030adc397872d05ba439c3f3800900ae1d4c6b987d52132098c3438d7a95bf01bc0388d88954f032c0618d2a8ddb077402580750e661bbc37686eb0dbe025486c832101ce086c842823d080218da551c2d300ea051c05187330e621bbc36f82a721020eac1d783b1064e0ce418f83cd016e44cc86c8adf227e2a8c18c8d5d1aa2354c15b81a122892a8e3968aa7154a08c435b8aa2a28b01bc267805701a6439c065914109be359289fcd85228a44fa56fcadf228a451c14091499b1606846ba51479b1206846b951459ade06846c24adf8e660a9c1e690d90dde1b7c18f83b122862b7c6c2913f80de44fa8a1cd8b1b6a35d46ae80d32281436603a818721b1450602b831902660d8408e913d0ff12b7e03a82811b1235cc02b80d32282024401680490082356c56f8d1ea283061c6ad8319026626f289fc4cf0e660a9c03a86ef0dda36d46b78d851b66015c069913f012a0244251818701ce355c8428133079e121c08e8dbb0f2e1a1c3ab8825090144fe02b802d009201046ab8d1b15bf04cc56f513d91361e5289bc0570066030409a90eb80be438605790e10ecd) (q (ReplayFast.packedGroup 6 0x372a3afc72f0e5a13648c3429780ae02bc8a6812284eb1bb4397872d04ea461c397872d21320a5a3a9c0cb015d0a5e37682970e621b8c377834707520ec402c827501461d7c15b8d7b15ba0cbc0eb82210f921d4c3f3914722ba030c05e8d2922ee35228aec2b705c9451e37586e30cba45cc70850819142200a83ac27f050243bc6ee4dd18e620eaa665c2cf07552b766658ddc8eb7031c0618d188eaf066c0d08d828b971f5c8ac82e084eb374405184d9052e1d7c37687310e5e1cb437786e3068e45bc1d48883076202c405a82cf0eb635cc3438275210234dc8998d6b0eae09fc1408d6f009602440e385e31afe16242e58bb48eaf01cc3ab45cb8e5e1cb437786df030e286c190834f167909d605182970dda45bc44182cf0eb635cc34380b50e621b8c377834707521d7c397872d20ea445c89981c704ea34dc2f182831afe2bd42e58adca0eb027405182970dda220c167875b1ae61a1c6e884d900e61d7c15b91991ad51d6e376829722de220c16780b50e621b8c377834707523744051872d0eb606a41979075228e1a1c5e550758e5e1cb4863911701ae071c2f18de11ace1a1c553c13313991d6e376829722de220c16787310dc61bbc1a383a9076206b46e880590146136423a80730ebe0adc397872d065e45848ca915d1a3e1a1c84090f5176a34443e691330eb6345c3c19075154e02ba8aec883059e1cc437186ef068e0ea41d884d90e661cb412482a722ee45748d291650d0e42045578d3d850234f28d2c04300d545761248073056e11c48b586871b6635046ef828722b945968b28db32282356a8bbc04122ed465637586e30cba45ac3438de322e7190c5e3516b8e5a2f2a6e8c0a309b201cc14b875f056e1bb4398872d0dde1b8c36f8d711996370c343834722de0ea444183b1016a46548b9916b1a3a09246e8872b0e4e34228b5c057018604e405790e722d61dfc13f8d3f0ea643643b38d59233b00c402f51738e5e06840d48d871b9e45cc88b51959b861ccc39686ef0dbe0a9c6d8831f05022a94557834f135d332e16788838e621bbc3718347075d0a5e37687310e5a0a5c376872f0e5a332c4419187a132372a8a2c89d0ee9439687282e09107028c3768af91106332c8a2919515be1d7c15b87310e5e1cb402c8643213245fc8c38e111c1a0a0426d81a51b76092469480c3015e1dfc3c187530eb61f9c3e6919d21e946660eb80590e621cbc3968cdd183e469c0a78753015e1f9c3c182e50eb60ec43e683a9232f0c9c87a51458e5e1cb48b14ccba32a2be4051872f0e5a1a1c8a2917f1b2e337468585c70ab6332a8a2c0a3232a1bb48a286870e5e1cb48cc917f1b9d451605191950d0e136423a8af915be1d7c15b872d00b2075c8a28757232e46948d387530fce0b948d4c7491a15469e3bf87d5015e053c13451a58e5e1cb466e519784fe2be4397872d018e032c06180bd2342468c8cb8cdca34745fc70a5197a32e41d28d0d17f1a9941d683a8d188eaf075c02c8687056e1cc413187d50fae1d4c3ab87e70f9643d419383a9233f0ec416f4af18dba2bc44315145814645148ca51998b12338639e8ce0a32b2be456f888301461d7c15b86ed0e621cbc3968dc31b12016484c917f233237746f084d9034a1624057877f0f021e0c3a987570eb61f9c41287cd232a08848cec3270752466e1d882e4a32b1cb439790991bba136400984850d6e33928c9c04b0121220e57c80a30ebe0adc376872f0e5a42648bf88832326370c6f08d891bba136c039919900b245fc6f08731034a465405790e70f060ec43ad83a90f9a0c9c11251998196030c05e8ddf1a3e097c6a05195a2fe37842c481a500e6016457c827f232a02bc06580c3017a377c68f8d41232f45ec22d9148a32b09fc03980590e621e043c187570eb61e8441287cd044a088c193800f00260ebc0aa847f016205ac2518081012e35028c9c7310e5a0a5e03c82cf04f209f414b81ff049e118413a918b808201aa441d17f15f2028c3af82b70dda220c8c386872322361c8c58dcea32301c402c81d713f2463e13187cb231b22743eb518b81461bb43af8883230e4516343872f0e5a45128c3c07122fe1cb4397909915f2364c6e58e0d034a075c26d90cd0196030c05e8e0b1a52097c6a4513fa27e1f324c2c1c70799220e8bf8af9056e461c26c86870d82220c3ad87cd130a373c8c4c05913f12616397872d130a33744fc85891b0d461e141828104fe01c48bf872d0e5e426457c82b71a92364c6e58dbb1c1a01644fc804b09b606943e587cd0eae1d6c3d08783110602bc36080cb04b6461c705517f89d645fa8c3c0750e5a1cbc84c8af91b260adc26f809122fe05ac70684db034a02bc0a980c701a236a486c8d62a30b18040e5517d8efe226c3b942978e621cb403c82cf04f20a5c13a517b80ea0104048514980d643a639a80410086065225bc4dd096d37ce3c180ae852f01d4398872d059e09e414b824c99b31f244fc4acf83a209f24fcc1d704451d7e37680a31b8a2b3c874809b0ebe2be48bd8d8b1baa4524020917d1bde03246d1806b13f237c46e28df30e5e1cb437586e3213211846f6865d0d0e162466c4df38c8611846f9517d8082075c57c8d8b058246143e5875722fa37c4270917ea30b0b0402c82230c8637cc238806aa29337148bd8dd503ae) (ReplayFast.packedGroup 6 0x124048816b0e8e06fc0de83b101820ea468b823f068d316e8778d890e620ebc1d583390762361c02c90f50f92226c3fc8c5b028204f468b8d5322f6010406a8111229234362b5812898b71d141b24ab184fe0bf48778d8904b247843c681af100622843f887311b0a2ac41d783ab0672361c02c90f50fa2216c3b78c5b078609146c18d17028203048f1805f05ee00c418d4c5b84fe43bc6c491e104ea362c1418d39179b01d45a6c4ed016d2ac68f086ef0dc61cb439883af068e08c411c83738d9a09d217ec78d05fa363413f8b0706e6375a3c6c2fd064e2ac457c882b1aee2f345a6878c979b0c9c4158af9065e35da58dcdfb09b2380a583c0770e5a1cc4583478d95f20c9c4158d7700ae01dc13f86df0dc61cb43988dc7163636dc11d81dd047a08e4691827b0e56379c8f581391bae030c141805f1a8a1da48f4889d1abe1e3406791ed069a0d4462d4b1ba18e1bbc36f81f1063e0c9c415807704fe1b8c3968731004a035c13d8d5f1bae0c641408b1b1bce0d541208b538e562d4a5a6c327105601dc13f872d0e620cbc1e383c51b8e0bb411c913304f236dc6a282851bad20ae398882a95630c9c17e87311b1a20ae8f083ae85fb09fc396873115620bf41938395131620ac6c4827b004a07946c38333024e35aa415c72d131609fc3988af910562c1e13d8aa7804a431a415c32d1ae50bf6558838704fe1cbc37786e30e5a1cc417e838d105601dc57c834517020f14176816904f2035c6b98aa71ab520ae13f872d0e623624415807905f50bf6558838704fe1cb4398898b05fa2be46c4882b05f7074413d41af835e0e1c558837505f60be417b882b15f201dc36f872f0dde1b8c3968731068a2c1c19080d702d120ae13f872f0e5a1cc46c4807904f609e400d802903be079405a82af058a0b442508d851b0e362c6cd8d93050e0164110807309b234e43e8809510b6128c3c3882b09020f446c784bb1b2a032c05783971a152ac61c391e51a1a47c41c68b4d04fe1b7c37786e30e5a2ac48fa8239048e0d0c3958bcd06ba27328fac72d078a3162558c6df0dde1b8c3968ab1078a2c6c5c0821106863134118823d18a61cac6cc91f38cc2316a558c6ef0dc608e41a18ab0969b09fc36f86ef0dd61b8c399872d1b0a0a041428d8b1a720c7c8f98343046209043958d990c7247d45a38b4d0cc22d4a8fac27f0e5a07d418c8c4d1aa643641e351f38e5a2e0458383c7063243646a951f1870e1cb45e791f11b0a0a046c586df0dde1bac37187330e5a0d0c18f824116ab2d5431c81f519f147c61c386ef0dc61cb41a182391b160f141d98c5c9a1b47943968395071231746868387078a08e41958d869a1b1b7c37786eb0e661cb46c2909716aa07d467c86390cfa0d4468651e5a3ca0e543968d0aa3cb0e1c1b9caf904fe1bbc371834515610bf637786e30e5a0d145e741af8dbe1bbc396837106e60bf417c82f704b206bc5aa8321063e46ec3988d8d23c247c48f28d16a3e3478413f8731048a362c14183ab1a72479e86c83cc835f09fc8f391f123be345c8f981af1a720a141418d85048a362a8f9c27f23ea44646c5828323e634e28fad1e10dbe1bbc396873107560f34122831f137547ce36f86ef0e5a436419089ba835f01d40208095094645ec8f080710dbe1cbc377872d0e6201ac21f91f31ad60ebc1d580b70672133c2808d871b2a016487a87d110b61e1c41d81af1b06446486c81c704ea0c845a084ef167a16ec6cb41af819202bc0d784f6a3e704cc6a990d9026e360a8f8c27f1b1a348c57c8d7723de35148bd91e902fe357c6d2812f15f235dc8bd817f1b4a066c8f48d5f00ae04743ca879b113622143c587cf23da43d401e8dc7047636da8f7c285050636dc1228de6a3cf1cbc39891e71b1a01dc57c8d7723e236940b4913301ae35146af80b9026247ba8f8caf91aee030409a91efa3d6015402f87670ed2226c44e87c90f1a43d46e391ed1a8a0a141418db70472379a8f6c0770e5e1cc48f48d5f01ea05ac0b251e980ee1cbc39891e8a3d701dc3978731005e00c46a28d5f23d3035c0c18166a3cf1cc48f091df23cb0eac8f1c0550762478c1e18d83018205041b088010ffe216c442876f0f9e017c87a80331b0e08e46c251e384fe362c1418d390dbe1bbc39683cd21b2354c190813f1375478616b82c904e9477e8dd86df0dde1cb41908b50a37b2be437786e30e5a1cc416d827505ae0ebc8de8346a3bb04d40988d55226634d28edc72d05ae476627186d0a3af36243438d92a0cb419468b51d58e5a474e27786d0a3a30b6c13a91cf85ae473639691cb89da1b428e4c72d0da1471e27180b6a38b0ac41598dc2a3870c640fc51c18c821b328dfc2db04ea0b5c3968731075e46f611886cca30f135c8c351bb81ae431a8dcd1b9237634d40b68d38a37705cc0b78d52a37335546c181711a75355e6ab812f1add46de6d4819b1af51d5e3ab8d6b033235b28dacda10332066c6c48af91ae546ce08e80d3019e354a8d8c26321ef02bc87b87d6a2ef226c3ea4d3da2ee34f46a051af8e5e1cb484c8ddca35b01e416787310e5a09e413e827f03a243328d5c0af227e43d28d3c8970f9946766b98d5b1a3e4666098811ca32b030c05e8d10a0eb41d46dd5177850e0a0c6d951738f6e45be44b876aa2cb01648ce4add8d0e)))) (q (q (ReplayFast.packedGroup 6 0x482684c8da8a40f1e14902c8851025480e6d091511b39446e2f680af2236070a887d10f0efd480626b80aea3ff379c1998d74a3fb1cc48fdc2c9075d47e606981a100e20dac199815320d6454c3d1498b93162f928fbc78704c247d642d87dca3e703548f851eda3da366a8a8c1df22a147c62ab8128a3db0dac6f251e3834601bc8f1481d912e2072149c0750e5a1cc41498278a3cb0b2c36851e38732054c40a885b0f4d477e8be80aea3bb1e040575069815e13f4834877ea37f03440678d8715f235c28d9cdd506d6379a8c7c07914094546396873100f20a4413d5137a2e606ea890c74519f92d5637586e30e5a2d52848d16f0eed41ae069811c9ba30dac1304d8f8a3216dc2c64d5380e2098262dcaa5015d314e86380d7032d3136399872d0e620ab41558c21858a09f2502c72d0e6228125e7c0550182066c0dd811d22a61eda5e5c8850fb5059603b872f0e62059439a90c701ae065c03e8af923ba354409d8d6c96a715242f08d968efb20f440b877c96631f74587c85b0ef52a1603a829d2325292688c8d8a940b0794166827c933b26744dd8b3101da29224cec99d01d603bc542499d940a03c44ce4acf8fba0054561c85b0ec12ac600c8041032e059a557d11d03812a96442878491d31e1c057489f9b1a2be46bb48419ad646ec6a846bf913e21020d7c2f706e1051e0d78803161e051c57c88e91aee2a946d2819b00ae379c35f87350e5e1cb4398816902ca009401380d7032e2ac46eb8aaf239a380c56184cf09b212846fd4ac3856201c48a74aaf9bce375c15886bf0e5e1cb405a84a11bf62abc16a8dc705124642557cde71bae0ac40388aaf1c052ac657c8d770336015c397872d0e622c1c13e808f016a0abc168849d1c0637ec0398aaf89b2453a552c6bf11d22ac457c8de70e5e1cb4398816902ca44cc01280d702d635146af806d017a00dc0418775113a1fa4552827d055e0b82552c6df0dde1b8c399872d05522b0c1a28321155e0d345524ab19bce1cbc396873107620f240b481652266009406b816b1a8a357c03680bd006e020c3ba889d0fd20b7415782b104fa375a474caf9156223a437786e306892ac637786e3068a262e1d8872d0e622ac20a3cb0f0e5a1cc46c6814713160ec4558cb53156241aa4c5cb0f1b1a051c40188e9878a23a24c4c7d521220b72474c72d0e6223a20a3c147161e1bbc371822d068524a68bf8d96924f1cb43988abb15ea0e34561438ba31e43d20a3cb0f100606bc0a3838b1b0d051e6c686bf0e5a1cc40a38927046224a455d8af5071a0f1456149299b16363436f86e30e661cb4153823d041a0f143958d99076631348f98c52924f362c6c6872d0e620f141d988e996a62f921c5c803161e08741e2838a8d7f1ccc396807900ea0aa4474438b9006362c5878d8d0e5a1cc41c583b317c90e2e35f8d83161e361c4018d8b1b1a06bc1c580c3019602f40e481cf1a2e365469c914900ea14121c5cb53064e016415a872d12520e341c5898b124e1f4442d878722222624057492780b21cb4398892692530164396873112520b743f588970f9a249e87a8221159e362235fcb0f1b0e01644018d8b1b1a0ad40d7872d0e6206741dc80c717ca249c62e82dd21ce0e543f584cf112e1f3411291c90d7e366a587c803035e2c3c8e88d8a97031f341104b0fa3c21bbc37187330e5a1cc403b8af9105646ec86383ab004a0d1c1e6827d226646fc15489af1aea04cc6ae4803835e1cb440182ef15e5200e0d7880323c23742401c8030e5a2c3c6c68b81071a342a5c0c803161e36345c082ef16a60ba437786e3179608c41a14bcb8e5a1b348a88d9a97031cb45794b538e5a2d4c1c4839518b92d4e3968bcf071a2e02587caf900ee200c39786ef0dc61cb43988345161e0bbc57a8aaf072a05a46bb80d71abe04cc4d74b0f8e5a316437786e3068a200c3968b0f071a0e245e74b0f8dde1b8c1a2872d1aee2f2c36f86ef0dc61cb4197834d06aa371c11c8241063e2d4a401c6df0dde1b8c396873120d62aec17782e917ca37444018af9068a2dac1c78d77065e0d346e38b0f04720c7a5aad1cb0cb9200e4018d8c8f1b225c3e690f4835f06bc3c64ab1871e2daa401d06b0dbe1bbc371872d0e620e3c5b583430472090418f872b161e0d6c610478d8e5a1cc460f437384d21f6444b87cd05fb27e4144c6410d9506be37786e30e5a06bc40188a10fbe1fc417e91e10f1a2be4415834704620dcc03b872f0e6205940b591e1237a46ec57c87350dbe1bac399872d223208e4120823f032e18e403e91df051207d467b428985ee35bc144831b1b3a346c02b819b00e2096409980c122411e3617e878d0dbe1bbc371872d15622f3c62d8d8f2232360c5aa8141027a0d1c68b8d53048a010c06a831f00d604a4861c56b0221363e396898b04fe43bc6c491e104ea362c14082831b0a34e40258d8f1b060f341de8c5c9b1f025439a873321b202dc6a984e909c604fc26190771a2d316e3968ab114652d5636f86ef0dd61ccc3968c5b047209046c2831f16a9316e13a83cd21852ac613f82fd21de362412c8adf23c21e3436f86ef156207c41408285063e362c69c911900ea360c62d8d6b0eae015c6c7885b0fa243d46c3823f1a2e444489b4d8fa232360c6b5813700ae1d5c03a86ef0dc61cc43ce87bb2366) (ReplayFast.packedGroup 6 0x49a46d481c9024e05ac066815282a30dcc86b806f034a248415780550b120b146f680c3015e1e0444e8755016228146e58e13059e37ec3a180b5250a05448e686410c86418c7088e0508b200d421d84370a920f3c00a821f0ab60a5c93451cd815e1e1c42d88870d8924861b985891c26435c0d2806f00aa1cc48e68ddd057a4a544908dfb075e0c9c93e80af0f06225c3cc87cd245e4a6293ec0c1018649f46d449219242377294ac4df250948be95086eca39b0dcc2c48e1321ae06940379295239a48ba94ac0c3017237b41498d48a50b0dcc2c4929d250a377494a929fa3c237ea942d0d700de069470580c500aa0abc057877f11361f9c16782c51bf64a146f6529d8b12382c06283731c26435c0d2806f00aa1cc494e922f1bba0af40578783112e1e643e69299253e37ec1d786ed064e4a8619c911924d2492c6d4529f9242384a94cc2bd0e62372c4908dfb075e0c9c94c49218e620dac3a18921016d48be02a872d0e6201e4502827d1b9600a40e881df058236ec05780330efe43e444d8641245d4a762c48e0b018a0dcc70990d7034a01bc02a8731239a377415e80af0f06225c3cc87cd252a49841d783272532372c19c92692537034c8c0529980aa43d294ac5891c260dac3a18731184d4a3e199916724d1473605983730b12384c86b81a500de01543968731140a09f46e5802503a20b040578783112e1f341108327024e0ebc93483331bf50dce397872d21320dca866d16f0fb10dce94790cd00de01543968e0d239a138c94a82af05960b5416b82d11be2373c6ff8de10186075c0d1929908f60dca94cc4e3252f0154945c72d25154a5694491cda51e383403780550e5a385406284d1239a02d415782d505ae0b446e78dff1bc2075c0d1928aa5271f9c942509385ca424c87a525780aa1cb43988a0504fa373c0ef82bf24ae36fa947d1cd0b120694866806f0e5e1cb484c928ea523030c05c8d42a51f0b4416a82cb055e02d402a8ddd1bda372c06181d70e5a1cc4365864121f21724613528d906e13e2945c28921f14a161dd82e4a4fb44646f6524785064912916c079016d43360a7814b02a24334923922d05ae49f46ff522d9afe01bc396873124fa37fc1d783ab064e0ec49268dad245a44648c78df11bc20ac48b0927b899e1b42923c14b029e01bc02a927b250a13c494582af05960b5c16892471bae48f46f380b9005e0a0c8ef8082a5174a14944c4e323914a1693d928505ae4982942d28509d24722942d27b0b1243340a8814b029e01bc39892691bf6382c16b83af0756134c19383b1249a36a44419119231e37b46ee82b122c143360a7872d0e62433493e8dff05ae0ebc19c8dcf23b20b5c39883af064e0eac02a872d1c2a031494192871c194a0e70a806f09a24a149418de0a50b3854268806f0e5a1cc403c8279235a0bbc6f8527d80de1cb4398836b1bc201e450282d124fa09f46e78e0d03a20afc94291d91c294a1602a872d018a13448e090f88dab13b436a50cda4f649848ed927b24c20b5c2c4814f00de1cb486692871c16134c94250cda4f616240a790cd24be134c93e8e0aa50f13a4368528580aa1cc46fd8e0b05ae03141d783270672372c941c2b923554a0616b86d0a19b433403d84e924fa375c93fc2d7016d4336037872d0e6237746fd8e0b00f20b3c50282790756031413e8dcb04fe074486682ef1bd949ee2c4814f00de1cb4398836b24be01e450282d104fa074493e91d924f549f639880790e5a0b4413e80290e5e13a4250527b80aa1cb47058dcb09da031426982bf0daa49e632090f8a4ef138c93ac72d05a21b4292bc0af0066495a939c6010a19491e6ff8dfd1a8a16249234acf80aa00cc0ea8acf04d149c66ff926f99c237ea936cd811c06034c1b5815aa4d735dc6bd924f24a148563a192148f131e240574c2386d61cb43988c22a4d335fc2c48d7aa4cf386c2c490faa4cb46bc26c8de4a4bb484492e526387620bc2930c72f0e5a37fc84c85891bf5497e8d785891bc149766eb82bd1c05496e3a1839ea4b302bc92bc77f11361d9c031525580aa04d408f5253828e475c6cd52518d0e1212548c72f0e861624548521185764842834c5ed20d1308e343873f1845493e15d836b0022004c0ad847d04d145a609a80d3112e45a2926c135179d492e09a906aa4931dfc0575247896e37ea922c3b906d62ad2921d21b056a375a920c0af21ca1dfc44d87e7241e375c1408db6a47f1cbc39684d722c5438e87182e4a47b1cbc39684d7247742646fd5239a4720b041618dc6a473374c15f8e02a46f4264706522f8ece48ba91ac687181943e687c822299c31a1c670523389a202ba904c72f0e5a13649045207a40e02ba918c6871bad48be21b843f00c548b64418dfe961f020c58787d09703225c5c0520b8e5e1cc49058389071e304a915c72f0e622dec621839517bd488602a9220a4530dac1cc5227a2de1faa912c3d50869488e02a8066a44300cc02f521f826a03041598abca43b37948a88dc0a21f0154887521b85760ac46f352198e9e06f290bc6590da948563438e0ca42700bc0188d3f23d235628c3c72f0e5a461a908c2c31bc9483e1dc82e4a41b0cb46fd4abd80aa457c42d87d10442003c0028abca2bf01543b7879d22bd435e26d90d6a27f44fc112520b8e5e1cc45dc838d16c9)) (q (ReplayFast.packedGroup 6 0x48c44b6524fa4ae485490ec4df1bf948563979215099e4734397872d243a435c70d84d9246d48762678aa2a42b4a540a4872f0e624b5c55192d9034601bc02a925725ae2a8c91c80af0f0a221442c81490e5e1cb43989099243a493c1b58c0d242a304a927d24f25c74a7c6f0524f83460524397874312e617442f480b7058a377c927843f0a19493e0a4872f08ae31e2548c16f152148760d1806f00aa02bc3c0889d104a1f5c3d081490e5e1cc490e90fb06d6075c927847f122e055c13084a3010205ac13f80971a9d4b5e0d19257029201bc02a872f0e5a1cc405980b509da48e4057877f11361dcc3b387bf09be385470b874318260dac6ef92b522a209f413c802f1b7a006c01281d104fe48840fc8083062603ac0b5810b1ac94b561b592d18e82304a8e0c72d238149e644e8824a4af495c397927923994a7e03c92d6893b01ec24e527989d6495e0a4806f00aa1cbc396925725b64b446ff8dc7034a42646fd8aa324720e6c057877f0f02226c44e8767104a4b541e78013253e10fc93c52db8e5e1cb426984d1246d4b4692b81490e5e1cc4551923925a24b666e78dd30e86304c4b9836b1b864b5e16280b6a5a31cb4397909900de068c02a80af0f02227441281490e624b4496b92d906d6304c96d81a300de05243c0889d0f420dac0ad80cd24da4b862ad8128a5b31e1444288590f02227441281a3029201bc96c921ca5af10fc03781a300aa0f3c0099279a4f210da968c781113a1e843bf889b0ece068c0a4806f00aa4b4496b836b02b6000c03152dba4a24b6a96bc72d0e5e42643c0889d104a0524037921d25ae4b7e3a18ce4a5bb0154057877f11361d9c031800521f1495e0a4806f00aa1cbc39680b3016a133c92b8dff034a42642768dfb24720e6c057877f0f02226c44e8773104a4b5400392dd19c333846eb52dd8e5a1cc414982791a8a09fc2538086a5ab494423f8dd7094e0a4c6a25257899e052403780550e5e1cb439881a309da48e405787810f0a2274442882510b2426492b8e0725aa4b641b5925118264b6e3a18e0ca5b313c439a872f0e664b5c3a185d109ea11fc64991af0526132296bce0d1bc211fc14984a71a994b5602a814909da133c03781a3247202bc7038781113a1e843c2888510b24b5492b843f0f06225c3e683cf0022004c0ad836b25ae152421c864104454b5e0d184cf016a02cc396873106e617546bf8de104fa156c9664e078f0222743eb87a1034601bc87d921d249e381a96ac1a3099e373c9698dd2a4af1cb439790990f0a221442c8781113a20940d184cf02924b44703925725a71d0c2f585d0a4af068c26780b50166052403792569c0f1e0444e88250f42068c26780b3029201bc87d921d08fe0dac25184a5094e055c7038d4f02d601340495257a4ae38349288de08bab1d0c2ea52d18efe226c3b3929ea59f35141498dd6a59b009409452cb8dde1b8c1a1812ca593138405b525581a64952963c72f25094b1639785e70dde1b8c39882c9075e155c1a352c3815e453408f52c18e5a4a0295fc72f1bfa417c6d252bd82861cc40cc87571b4a0ce41d752bb8e5e417c88c8dfc894301ec2504c1b8e62306a95cc72f1b46417c6f752b78e5e4ad482f8da1052634ea95acd4b0526377a959cde50526353a917c72d09aa48bc87d52b1888613da957c07b255b0b1c05b52ab87722f92954c72d245d4a9e16391c8a54b4a8436552a3a34635f2950c05524f10dce0d1806f06e54a7e02a800700c54a7627084ef1c2d4a6684880868293052494ac72f252713ac8e6528f858601bc0d1872f1b8645fc2758d730bce034c1998549052d4a162fa85e2a43b1e0c44b87cd1bca01e45028dd3070e48e402a872d0e62487416281d304fa088401283270666049c6c0522f85aa1b428f2c72f09de47362aa85e6a3570ad415f8dc49c0713bc551c72d23c90dce0698333052d0526397872d213205220a8c6b7183d05261b981511c3638340a480c1018602e46d68df11a9a44646ff8e0305270b14149414986e6054470d8e0d09b201bc0a180550e6205246ff87c91bc20af48d58dcf05a61bb41d79119064e0ce46d6814122962a8c93451ab86e6054470d87c91bc20af413a8e0580de015439882c922320ebc6d68327033246aa3e4c06f00aa1cb43988079140a0b3c8778dcf04fa0ebc1d5827f0582074419383b104421f443e4885b11361e1c3f380af05ba06646f891191b5905261b981511c3605248c78e0398463782490c269001e054a0a4c37302a2386c26c806f0346015416180af0f0222743eb8dcf02923784343836b03ae09a20a4c15106e6386c26c806f0346015416180af029237c423bc2c3015e1dfc44d9292829301e43c0889d0eaa1dfc44d877302a201bc02a872d0e620b14149827904fa353413f81d1005e087c0418477029200520a8c72d0e5e42640a8439b8146380a10fc02f010d05462c48921253e16240a88ddd12420abc1b98e1321ae0694037805506d61d0c10f82c71bda030c0578785110a204c1dd839a970317a42e9421f86e61624709874302a237741b58921055e06946e581d7043e0c9c947421f80aa0e7c5c0881082a3248415780b106e6162470990d7034a01bc02a82cf140a0b146fd8dcb1bda1d0c06180af0f021e1444e88850f42204c0a8839f07360c9c19983b10772) (q (ReplayFast.packedGroup 6 0x1cc46e68ddf1bfa0afc03c82d104fa09e40d18cdd83a209fc9784cdb8d7a336c13a8cdb181e1af48ed8dee99b7303c35e8def19b6137c6f38df502924aec95e8df099b7303c35e8def09c6379c0a4872f0e6249d495d91b325a237c2607cc0f099e135426890fb245e4b0426a84d121f64b6c26781490e5e1bbc371872d0e621b4416891af213245fc6fd8dcb069635ec1b5833316c9303e35e916904ea45a40a4872f19ba303c8c78cdb21e64af48e69234a1e745a4607918f0292336c0a1872f0e624ba2607ccdd0e5e43cc8b492392536052403780550e5a1cc4607839b1b8e336c5e780790c82439487c82fb84fe0bea607d169247201bc02a80af0efe226c3f3929b02921cbc3988ce5181e4b4e1c682e4a4bb15242ad83731b01001e0378055015e1e0444e88250f420524016800700060014017847f02aa4bc46a784a302d609fc04c4cdda2d2052466e918f24ba336c0d192d299b71cbc396839b1bae426466d52d380de01540578785110a21648c791690292050c397873109d648d496992e899bb13ac962872d0e5e05248b4929b213248e405a80b300de015439892ef073637ec66e90e50d0e09fc13c8dd6a5df05248b484eb016a02cc396873125de09f413c81d104fe4bc46e992f3a57a373a978c06f00aa02bc3c188970f9a05248738221064e482a977d1690292050c3978731246a4af4974d1ed181d4af639792dea5371af48b481490e5e379c6fa929b24e24aee39791cca54f1d0c362529b8d7a052439784eb24e34b7c6f85169a39e45a4925c4ed255145a639784ed22d243ce0d181a121e545a68b484ed00de1cb49258dc724ea0acc6708dd6a49745a415a81490e5e1cc497484ed0e5a1b2c36882d10512192c2238de2a2d31af4037872d1bce068c2769275255237546e291ab19c3075c952428980de1cb46e1828925b9336e6fd868719b92f3e397872d19ca337435b8cda8d7b0524397872d0d7a463c1638bcf099e4724670839b016e25cc35d896c99c3435c9384bcf8d7a0b1c6708bcf03464af488c92bb25892f3e67086bd058e463c0a4806f0286015439a872f0e5a1cc48b4911907560ebc1d8832706724a6c8e480a3179e0af40578783112e1e649259157016e01d44b681930d0e232c6d4816f1a912f3e6d08d73026a034c05b8bcf00ea05bc6a0529b80de015492a912b057a02bc3c188970f32137c925c0551b56492c6be516999c21af4163918f02924b9c8e492a7253645a497652a79bfa0e6c8ab92a7016d45a6397873122d14bb63978de51bae4bae3a18973016d4b9e27584ed24aa44ac90e923525cb1cbc398836b0e86304a895c4ed2255495626f8ddea2d30dac48b80b69c0f13bc2718e1499c31af4163872f1c0e33840d181a1257a4464879d2c521e635da670ce070d7a0b1c8c7872f0e62495488c83af064e0ce48b492a90146473403780551bc2338415e9154a2d3495435e82c70e620ebc19c832707560ec488c83871c0e463c396916925c9495670386bd24aa4aa494d92951bfd4a9e9188dfaa537463c938c149252a48d6397872d0e62378470d909906d648d470652558d7a463c0a4872f0e5a49549388dd70736426493752719c0e1af4163918f0292050c3978731016e245c4b9874323d9495670392a70d79485625389409c0f1af4163918f00de01543988e07070e44641d583af257a0ec4193833909da028c8b492e7057a02bc3c188970f3213ac670c05519c236b28b4c06f00aa45a415e80af0efe1e0c44d88970f661e6494d9214a2d3015492a8da11ae645a43db5215a42a35b2703ce0709d64b12703c6bd231e13b40a4872f0e5a381c6eb839b213213ac9384e078d7a463c276925d00de01540578785110a21640a4872f0e62381c96992e725d30dac60752e789d63782962c1a3034a37fa670d24b1afd1af637786e30e62338416483af068e1af426787c91546480e16480a321ae13648d1915722fe38323e4c4cf258a4b6a35ecce105920524397872d0d7a1f249018dcd22ae2a8c05b8dcb014601e44b686871b85480e35e8ce10e620b2437186ef075e0d1c88c872f240643cc96b520399c21af497380a300de480a973c2c923911f2635e8ce12232052439a872f09e24b1430187c91b3e373c2f68cd48f93446496b82c9070e1cb43e492e58da20e6a35ecce122321af4972819925ae13846d552e58d7a338427680a300de480c26f8dcca4070b2439883af064e015416080af0efe1e0c44d88970ece1f349018e0580aa381296cc00500bd1af667091190d7a4a5496b46bd89e2338427680a30dc61bbc39882c907560ebc1a383b12232052403780550e6a1cbc39692d91b3e45fc0a086031b9e17b466b8cd303861af488e52d9a52a1f22702c14100be001411047c9858201bc02a80af0f06225c3e6920309e20b2439883af064e446439a860325b238143e48de0a4070b2439883af064e446402a822121ea074c90152d980de015416081490e5e1cb42f68cd719a61adc89fd13f015d4b5e0d281991b59495e15c90f4a4ab368490ac5ed0282070a670c72f0e5a485467084cf1546493e84c8b1a99c3495c90a8dfd00de01543978ce11bfe4afc27081991546179c91c8549015e1e0c8bf88971aee1e6492a4ce1a42a0524397872d249e2a8c1cd90991bf648c405b82c519c148c6397872d00f2) (ReplayFast.packedGroup 6 0x35a48498dd2a29b133c05a80b300aa016c35e8dc31ae601cc19980af229a46728b8c0c5099e02d40598007028e0154397872d0e62366c84c91d71b264544149827900e6361469c827f015e00cc253917d010d45b60d38d811af644a63438d72a1270ccc8cc4df79b5e44cc6a74dc18e6a1cbc399807700ea01ec69c84c9242a364a6a5c6ef0dc60d1411b4cdb857e370a609c077016d303639682cb23952f3600380c1017203146d58d4b2266365256ec0310262017a551c4e315450526003872f0e5a1cc46c68dd700ee052235ec0070e5e1cb43988d931bba05268b881688027069c0d58d7f15f2365a003c007018603140098149252237bc03a827505130b5c8e341498026001c06280b901820b2488c8dab1a7601d487840138d7a052400380c301720314009828901821cbc3968add257e35141cd8dff096e49ba56ec6bd04ae052400380c301720314009828901821cbc396873106d6303484c8add25ca1a1c91a905f1b512b7639780070e62052435e836b0182031400980c301720a246098daf20be1d0470d46bd8292001c06180c50026030439786bd2572379c9388df48d7b052400380c301720314009828901824adc96786bd231e0b1c6f084df25d91af600380b90182031495b80132566052439786ef0dc61af4971874312e602dc176834314091af60a48007018602e4062801309be0a26397872d0e6237bc6fe8e17256a0dac606868715b9004e00380c302921cbc398828909c62a8c00992911bce01d41b580b705aa371435e8b6522ce47fa35ec28909c62a8c003929100ea02dc16a8df68513001c06280b9018637bc6a582cb1799001e35e828904ea0a2400384cf2581173602a90928513001c35e81490e5e1cb439882890b9a435c4128cdb1b820dac6068c130d76386c82f83c91b5e43ee1dc8bde9b83001c2e6872f0e5a493a2e6c0070b9a303e16a872d24f5173600384cf0e5e173491e91cd1bfd173660786bd02921cbc37786e31b821734398872f02920a241b58dcf1bee2d9419991671afd37de37786e30685301e0b581c88b9b0a241b5873102921cbc60980070b9a301c35e8df71c0f0f145024df78dde1b8c2ad834a981f0a2400384cf181e052439786ef0dc61cb43988dfd25520dac6e690991c16135c95191a306660d2c5b24dc1a0be45fc1e4834b140b482c9154289800e133c35e81490e5e1bbc371872d0512435c4128cdb19ba13649328079140a36f482f83c9241242648bf834b1bf60ee49154dbd8e5e1cb491b4cdd8e5e4a1470d4cdb800e303c397872d1c2e136456ed0991c1520968b68df48513001c0f991af09ae47946f041f3899e49d2009cdd500230b4491640078d7a001c13a872d000e0b5c607801123b2492c6e6401199b6004415880070e620b5c1d78327181e01bc02a872d21ea1f4442d8787015e069470386d08023336c607800705ae476c39883af064e0eac1d880550e5a377c03c8a0521de09f46e6827f03a20acc894400799b6303c35e814900de0154397872d245e001c8c79243015e1e0444e87a10fae20940f9828915ba0e6c84c8dfb24621a1c92884830022004c251815504c605ac13f8283012e351256ed243245e01bc397873106d6245c0ad8157001e0344069816b04c209fc141828121aa2b7493592e522fe48d256ecd691a9e2b746e0428983e6303c917806f00aa336c35e8007231e490c0578785110a21640a4872f1bca375c97382890bce4b7c91a42899bca05242a485550baa48d20f9cc0f245e01bc02a8cdb0d7a001c8c79243015e1e0444e87d70f420a2466e81f31bf9337616a8c0f029201bc397873106d6245c0ad8157001e03440b5826104fe0a0c14092891aca352c6de8add809e0242144d18f1bbe07ce27192a8800f303c9178cdb029201bc02a872f0e5a0a2491c80af0efe1e043c1889b113a225c3f387a1104a1f3400381f31bfa371c1cd90991bf627e4928864107a2418c6fb41f3829248e4397872d0e620dac60690d503e62b746e941f3981e48bc037814906d6056c06687310e5e304c02a90f513f20c9c87d812724d9001e607922f00de01541449239015e1e1444288590f022274412877f11361d9c0a4872f0e5a001c6fe921d1b8e42646fd81f320c637dc01a83d100c611fc21f84a3087614242a485550bd2173c6ff41f3815e1e0444e88250dd61b8c320865d21f211640f94007851205240038dd3252a4bca003cc0f245e01bc02a8289247202bc3bf889b0fce336c0a4872f251e01e466e9297016a19040038ce521f71cbc39687310d6e4b4c606400799b601bc02a80af0efe226c3b390fb000e018c21f925d08754a3e1448c0f0d7a052439782d91bca4b9c94792eb24694a5e03c80af0efe226c3f3872d0e6244fc87c832703a2482c13d91b384fe0b7266ec07919b61cb43988cdca1e709ec670c27f21c9337613e8cdd04f10a26607922f0d7a01bc39684ed0512486c8798ce11b8d43ce0378055015e1e0444e87d70f4213b466d81490e5e1cc41b5891702b6055c007816b04c209fc1418281252e46ca144c4ed051249d46eb4289a1e6303c91784ed19b60ad493a91af1b860a2421f806f00aa02bc3c0889d104a13b40a4872d0d964a840f9c50b002607ca917c1a303324afc96251b39a7e464c6d842fd8e5a0bf28b4c4a30a1543ce66d8c0f0e5a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cb48e5912a8d7b05243e4873105a601543978add00ee05a406680b7099e2104057807100e61af2420c1490e620b4c1d7832700aa1dfc3c1889b112e1d9c3cc918102921cc416983af0672001c02a912d10812b760a487c90e620b4c1d78339064e463c0038d9322562b7c6b5813915ba362c607916095bb052439883af064e0eac1d8800700aa1cbc88c8aa31b06365426880af0efe1e0c44d88970f661e640e181210bd217b45a947c982921bbc37187c913f22be46fb8a49868e47f24fcc0c3018205240038a491b051f260a486ef0dc61cc43e482af075e27e457c834693f3052405280071b26361c15982b90582362c6c48d9b2232454414990ef1546360c6c28d3904fe36540a080332442129c94c47c982921f248f08af9110605223e4c7c9000e362c6c98d8713f2133c26b84d11b2e4b1c6ca49f9800e364c039814900aa1cc405791ad0f0644ac6c4889705ae1f348cb83ae8f93052400380550dde1b8c39882c922320ebc193834715f2364c6c38d8300e627e405784cf0f92472490149f98efe1e0c44d88970ece1f3470241498e5e1cb44fc923b000e27e444f8d8d0e5e1cc403b816901ae357c09881491bee47ac0a3807315ba371c8c78dd71a961a1c1cd8c0f181a06a46ff8cdd89de4aa2606c05521d52b76039800713f2227c6c6872f0e6201dc0b480d71abe04c488b816b029237dc8f591650ed222743ba8add0352066c6ff8da5257e44cc6a284a701092b760a489f91bce001c44f8d8d0e5e1cc403b816901ae357c0988df722ca1d9c44d87950efe0acc03980cd00aa02bc08f84cf09ae15242f38dfe93f31cb43979099000e051c4fc8c0d231e44ac57c916d13f230348c7912b0e5e1cc403b816901ae05246fb8af92422015456e8d7b1ac63774018813100e2443c05784cf21ae47347064add93f230348c7912b0e5e1cc403b816901ae05246fb8af9242201540398add015e133c26b84d9239a386a56ec007028e463c89480550efe226c3b38cdd0d0e2b746ad4cdd8efe226c3b3805515ba35a2606c0070e5e30349498012981b05244fc923921e61cbc398807702d2035c6fb8af923ae27e491c814921e601dc57c8df70e5e1cc40b48025019a035c606914d19c2135c26c84d119ba385a670cb0700e61cbc398807702d2035c0668df715f201540578783112e1e64849807300aa3382849c0551aea35748498dc4a29b1cbc398807702d2035c0668af9234645f2879c0071b3644ac6c58d931b0e01cc26c90f3034e004c8bf8d6aa1e7030c03c800700aa1cb439880af0efe1e0c44d88970fce1f348a68d6b066608840e890f2a29b030c03c872d0e624b84012827b04fe0b82894d1291b0141c66f68dd50d0e37d2606c72d0e6202d413e914c93f313b495484ed0292482c57c9071029213b4905807715f237dc397873102d2035c8e482d1019a46ac02a91870bce15244fc8dc31ae235646e580710262047c3ca879b113622143b38785181a02ba4fcc4ed0e5a1b2c276872f230e179c2a48149241601dc57c8df70e6205a406b91c905a203348d580550c8245c44fc807103ae1f44950885b0ede1e746068d7b0666048a606c6ef0dc60d2c0a48007028e1cbc268847b181a281482f83c8a30f0524276920b00ee2be46fb872f0e6205a406b91c905a246ac02a91af1b86484c6b88d591b9e01c4098918721d546be0a484ed241601dc57c8df70e5e1cc40b480d723920b448d59171243a486c8d7521d8e5a1b2a90dc1d700e2015432092a113f2135c3e88d7f1ace216c199813122bd45c66ad91711ae5482e8d580070e5e364c6c391cd000e49d46c481d700e6362c061872d0026365c91f92a4a3af372c8d7cd7b1ac645c61998131157941c6003872f034e067400989d71ad937de06080c320e24a426a5d21b24863752606cbcd1b9a35f46b2813122c9052600381470e5e1cb46068d4b07360524343923a8293352c0a482c51bad352e6068d4b1bee463c1638c13255e44aa6fbc72f0e5a426460692391a961cbc37786e322e22be4609834b239a37da8bec0551b0237946e981a7066644048be4df7858a2be400380131bee468c6de8dcb1af61d0c1998bd2a3471cbc398807702d2035c0668af9000e051c02a807309b21a1c6e18d5b1ae604c4199811d0f3622143c280af018202e46d091331a8137de00380130e5e1cc403b816901ae033457c80551bca386c8be807121ae1e6c44287851bee02ba8b8d29f225537de06080b91bed44ae00392529a97001c0a3872f0e5a352c8b8918f22564954343909909be382a8cecd73249a36828b8c0071a9645c400980b501663034397872d0e6248e48cc8af902d2009406680d704fa42648a684df1799466626f8d94a2e302d40598007028e1cbc396873109c24a742738d951c1605a4343802504fa377a6a5c0b501663034003872f0e6213ac0099199231e48448b88af902d2009406b8d4b0c82463c908800700260314267814700aa1944214919d00e202bc3bf87871136216c3b3888723461a1c9538dbca347031402a8d811ad238740188131088e01828cecde51bc2378c3a184471919466600384eb0026303491c80c5016a02cc397872d0e6245c457c8169004a033406b827d213245362678007028e01548a68071015e1e0c44b879922fa1a1c6e58d7b2126358a8bec0551b02) (ReplayFast.packedGroup 6 0x54a5b8cb951bc12dae39a872f0e661cc415484c916d60dac5cd8b711bde3854141858915712e6e6a68b958b121bbc37183431c0d2dc63978731094e2adc5fb82830b1237c25b5c72f0dde1b8c3988d411bc2377c2c484a717ee324c1ca8343172906ce009881323561cbc1e481b300822a442778b658bc6179c5afc56f00d52a4602c81a300de241c1b581d715221e0444e87d704c209fc52b4a91952237bc6d58e15018e4802548c4d1015e032c0648da294af010403a87350e6645ec04a914908d2130a483c7350c061cbc6ea8da11bc2377c1dc85890bda31020d9c01307921cd439786ef0dc61ccc2648193036613bc481c5e70aae0d2c48141b38e660aa439a872f0e62180c52b836b120e16245348bf718162f7c55c8081036634ea52bc7350c0637546a08da11bc2377c25383b90bda30ca409d1ab034601bc0038d1d1a56347c6908059019613441b581d7015e1e043c2889d110a1e843eb881304c209fc14182811a22346c03a804b14ae4364689809101a205ac0a94a5786d6068c003872f1a3223fc1dc84ef0bce48a419985571a29276670b8d4f1c3a129c64e498b8d0e262a494c05923f10a4e00387351a6241946968d1925ca347c14981931522344248dc58925ca24a2481c7350e661cc4264819312360dac3ae89d9066637346cf89031a7d27663988d6d1afa240c69b491b9bbe36846e18d411ae6129c0b7833314ad241e3988d4d1b5a3854481c16f094e299a47fc7350c06001c397873120ca34b46958d190bda302a3aec72f0e5a1cc45b58b6508f22d7a009c0070e6a1ccc009807905260b144ec875d1b1a364c68b8d871b3634e405b929521e2092c48d91991b2e13246cc84a70e86190c64f475d93b2001c3ae8d2307364a5448d9261179d1d7603789d90e62004c3968079058a09e413f829322a2095c37786e303464a5487888ff12060d2c48d824b0eba38446e58e131b7a190c3a18d048ebb1ccc39a84c9120e2dc456e875d179d2b7656e916b0d6e2f4a5b8cdd306662dc248dc6eb0dc6246a5b8c72f1c2e4acc93384a7172923fe00388ff1a51240e00980790e621cb4162890304f923fe0038d3109b2347402c88fe95bb1cbc3968bb3178a11e45cd49d9802613b439682c50da1241e399873509921cbc39892691afa34dc2538bf719260e545ca4903804a1bbc37189d891ff001c68e8d2b1a36344415f8039094e02fc03fd1df010d004e03f801324a6068c0d092c511fb45fc6bb401391fa3634701801291fb380c962407f8d7a2b7c37786e315ba0d2c4819253120e01fc6fd8dc7073635dc343832f01a60164397872d176a498427585e70a924404091407f8dde1b8c1a586bd0e5e1cb4398836b00fe372c6bd8e1300b2075c069833316e22dac3a186b71c1a089c27585e70fa2152442d879d024501fe37786e306961af403f8bb90666308c6c0475d8b1249a41998dce80ff0dac397872d0e6223f447f8b6516d611ec2c491290d0e11f40698dd31c3613ac0eb85e70a920dcc091879b0f32221444b875d0fb61e8c00a826102a600b403f827f02d602446a74a5194a20e3c5324bb99846374a483c90324a61bbc3718add06961af4003872f1a3e375c6e18d731bca01640698333120e13ac2f3854902461e6c44287cf048a36cc0e982209237092c32e49078e5e378492f87431771240e37786e315ba0d2c39a873305962a8c48381471b1a364c6c38d6b1b2a0ccc27680b700ea240c6e0490795ba241c276929515460b2c37786e306961cd43978733016e01d4264891b1bf649846fe92151a89246e397872d0e620dac47f89171236244c93484790666372a606c32b1ae1241e55182cb0dde1b8c1a587350e5e1ccc3968dd71bba370c6b9833309da02dc03a8907120a240e264847912052f362f68cd29253386c39a892896a70bb405b49298c0624a470b4add8ab64b2a4fcc32b1ba527661a1812692531cbc398836b25ca302c2f68dae91071e344084841839e07242b791488f931624003872f0e624b5469147579bfa03246d246ed800e34640648d2a8d7b1af415d82b91b8d1af666d8dd682cb0cac6e5414996aa1b32003c7310292059435e82d307560ebc1d883270672001c37691190eae21042738c128ddb220c003c1490f9246f435e8149000e1bb43e4807705a61cc41d780b709de0ce40b28d75035237c2003c7c902921af439882d3075e0ce419383ab0762463c88c8c13000e210427780a28f93052435e873105a60ebc19c918f02ca452c66e912a8d7b1af43e48883829209d40a4872d05ae4a1a3e4c7c90d7a052444182748f2322143c8400782ca001c0a391b50d0e46da441c14915f20b5c44148418e5e1cc403b8169019a445c0b58af902ca210492681a91b5921066b6819f1afd1f2635e8165013a02ac0a4800700aa1cb43988d871b161f2403c90ef059e09f413f83ab075e074489d47c982921cb489582d723951af60b28149000e1bbc3718731059244641d7834715f2360c0cf892882cb43540a48007028e1cbc39887c9231e0b4c1d583af07620c9c19c8165179a49f44fc8077222e05a46fb816b019a4464551919d0d0e028a0b2c1490f921cc416983af0672463c35e81650dda473c0a441658e5e1cc4420807702d2033488b816b02920ebc19383ab0762001c0a3911902ca467412e89d89083)) (q (ReplayFast.packedGroup 6 0x1d7c58d8261257e032c23b87530efe0f1444d8837118111de0d088fc84c31d7c0038d231bce371c36f872f0dde1b8c6ff858904c20d0c1e2847708e209248d28db7063e357c18c8b03162a0d4c4da475f8e5e275c6f38dc70dde1b8c9628dff0b120d0c1e284770ebe49dc6eb475f9b8e001c691875f017a097c6a2475f83ae138c26b82b300b201bc94544779bfe4b140038d23056601640378dfd0f921e0444e87a108ee35dc0698c0702a911de420812c88cb011c23241b58366004c6fd81b51b4a06640378de7018e371c02c82b316360bf6057877f11361f9c1de82e484c30e6c37586e30cba2f3a0dacdc723ca36940cc806f1bfe135c0da927709c6379c0638059056602bc3c188970f9a375c159805905f906d66d28de71bfe16241e487350e5e37f430185ed078231020d9c06f0026001c39781a3235606cc0da847720be09846948dcb1bda384c705805909aa032c057877f11361f9c41b875f118307240e790e90bd223023afd19b1bd909860d980130e5e06d423b905f0dde1b8c1e282610ebe0d0c1ddc3bb0e622f9c630839517051d7e1e286ef0dc637141a1832b076e1d7a3aec75d071a2e8a17dc72d0e620dac4c54261a356068c037872d0e6237d46e98e1700b2134406580af0f021e0c44e88970f421f5c3e6826100f227e41d990ed05f60882460c06b087e13f2130c0071a62068c0378de523da075c130827f0506353c8bd90d902d62ecc6b441518e5a1cc4412839502a2306a412cbc70d6e45aa3f7d0e3015d174639687311a3e0dac3438c1e88ef06cc00986ef0dc611dc2e88ded1c2638343a1834302ca0ecc5c345d188ee06cc00986ef0dc6235c5ec8b951b9e0d0c1d9832b0ebd11de00983c486e71a1c70d41b580260f240d991ab034601bc003872f036a34a46e58ded1c2636a402c83b9018e0dcc23b8e0d0ba201045b284cf0fdd17466f68da9018e01bc39a872f0e5a35240c981b902de02d453a8a730bc61aec2f48aae88ef001c6948da91c26068c037872f0e62435c3a180af18862fac3bf814b113629d43d990e9038217b483f8e0a86e737b46d483b907921cc46ee82d986d62f9a0dac013079206cc8d581a300de001c39782d90ba206d423b83731b3e34646d7804116ca016490480790e5a1cc405a84e104f236ac13f80cb21c91d7e39f8b8686e746ac003872f06e6230468e4373818e0ee40d1806f0e5e1d7c26c837300822d943f7c05900f21cb439880b504f209fc8734373834601bc063805909b20ee4003872f0fde179c2a4837322fe34523f7c079000e1cb439880b509c209e413f87ee8ebf0ee40d1806f000e1cbc698804116ca016403c872d0e6202d494e827904fe437a23bc5b523561cd43978193037202d42f185e70bd2152423b8d9f1b5e482469d80bd06e645fc6b64477834601bc1dc80c70ebe34fc0b788c308ed1d7e0d1806f00b211dc0b78d4f09b20dcc8d08d3688ef1cbc3968a70836b004c1e481b30e5e20941dc84771ba61d7c6e78589124606d223bc8d7018e136402c81a300de11da46bcb951c3520965ca8dac8ba30f248d580070e5e34846e28da3104a37d402c81b51be21744460c04109d62d92111c059044517463978d43017606e405a85e70a920dcc8bf8d74837301e4399872d0e62230413c41b5a356068c037872f0b121d0c6218a21037206d42e880af154a216216cc01303660b6446b890300ea4422481c01303660f245b587350e661cc415481931236241c46b8013079246ac397890309c2178c2f48a649207235c39786ef0dc613ac481491ba356370c6d08d4100b20ee40b78bc50e8e29d2487c0070e5a1cc46988d1f1a321a1c1b592aa91af004c0d983c911ae2adc487881323562a4448d8dce96d737546118df4836706cc55dc07915730b445a649079b3e491c69f48d780260f2455b89068367004c37786e30e6206cc6f68ddd06d60d0c1e2816507662d6a3e4c0cb09a602ba0d9c0130e5e06cc5b5905f16e22f9446b825f0e5e417c00387c91a59235e1b580132356068c037872f0e661cb439882a917360a0c05e8ab911ae2aec2c4847b1b9e02bc0eb91f697cb1cbc82f8bd9972a37c25b8c72f20be2dc25b5c1b309c61cbc9428ab694cb01640d1806f0e6a1ccc39687310552064c5e2836b03ae29945b58bd91a760a0c05e8abb04c211ec87b4bd998160dac5b587350e661cb439883b9248a2f9469e8479008a2f6423284ca9817001c3988d19248e3442532c36b0e62368c6a1816f076a29925e2c1a300de1cbc3968dd51a8236840b780bd077229c60e08a7314e21ee423d8c5a97731e140574ab780260f24409825f121f1cd439987310552064c487836b156e2dac2c48dad248e35325b5c72f0e622f7c55c83b9050634ea55bc72f0e62368c6a18df102de1624534490f8e5e37546a08da11bc205bc1dc858914e1204e003872f0e62347c6908d1920ca0dac87d41b3802646ac0d1806f0e62204c0d98dcd1b86371426880cb06d62adc5dc827f078a0ecc48790e6956f37146e18dcd0e6a1ccc39882a9099234fc2538283156d06ce00988130e5e06cc5b589d789de275a3a9c4d10ea52ee60208bb580ea1cd4399809520ee130a5b5c0592356068c5b58b7106d6075c5ca8e1509a201bc6f880cb015e1e0444e87a10fae098413f917b21b205ac6b38bb381a2) (q (ReplayFast.packedGroup 6 0x445c0be91330286051c57c829302a21bb483f831f0e6a1ccc2648757077635ec0998d6282a31b7c57c8143028e44cc03b872f0e6205a4012875d0dc6445c0be829304961cac37582450e6618e418f80cd00320ec4176814916aa01ac0a8845b0ebd1e1e18c8a9e8ebf1cd439984c90ebd054618f82fb1af6358c09981508ebf2b744ec475d8e5a1cc4610475785f61cd439984c9077637747098d7b1c16352403881a7023a135405f91548ddb01dc2e8c2cb169911de23b8a04863f0cb46064293800e1cd439787331a3a34a468a8d131a3e0ccc34381331a62272c5518479099227220b2c1b315f20bec0a18147000e059444f8d231bf6371c6d2819b00e609141258db71c020cbc0e9829304ae0b1496780bb029248e41cd8b1b0c8643e2149c0731b8e1af46eb90f50d0e1f441cd885b15461e1c6fe8757246505960d980770e5a1cc4149816485b30c7c502416583660b64125875d048a059416c884120fd05961e392390366050c57c86ef0dc60d2c0a387330dda0aac8f485d1236e36a46dd8d7b02ca358c1da80cf22811746039912911ae1d7c2e88687026e36ba420c04300ee1cd43978731156105460d386eb0dc6197408e879b0f32221444b87cf10220e740a88dd321ea37921ddca05225211e442083ba8ebf0bec039912911ae069c47e86871ad21d7c06788c291fb069c6e18da11bca377c6f183330192190c89f48c385f601cc89488d7015e1e0c44b8799023a21061998dc30d0e374a3aec1b305b20b2c12581488ddb0f1c0d9814315f21bbc371834b028e1cc435e875d1b5237740b283b50dd91d7637586ef03de281457c82fb0286051c03b87350e6601cc23d847d08f217443ae81a7065a0eec26484c323d2010446181d721ea1f4442d8761108201ac1fd802b019a005409b8d55007a3672461c32d034e367c6ac8db1237e23061da914090831e1c3ce80af023a033c6aa80c91ac91d763988d711ada0ed419586ed96b6096c55541498e5a05222e8c6eb0dbe1ccc31c86e30e560bec6e18da1236a35cc6ef8db31bc60ccc06483b503a643e45c2866116f90c7e23c831f065a0eea23bc47907771d745ba431f9ae235b41da832b16e90bee02b80591ae10b660a1814715f201dc003872d0e6234746948d191a2a0afc0ce8333036a34c43438d1f05270b14553827c836b01cc02c80070e5a1cc41658aa31a561bb426880af0f06225c3e681b5044e07440eb827d1a3d06d616591c08367001c39981b3231e06d46c68d171b12494c16a82931b1608ec8ea83c51b0a0a9c6cb83b305021d045624293836a06cc003823f1a2d06d60d9918f000e1b7c39786ef0dc61ccc0da8d231bf6375c1498de7048608ec39583c51b6e0a9c18f828105b216246ff8cdd10810b665508ae106b62afa149c007077506d60d9918f0dbe1bbc3718733052606d41b582d9048608ec39583c5054e230423b8cdd118645fc1a282fb0ba1230e396873120e2307a460c7311bda230c6dd44778dde1b7c18f836b118211dc3988dbf11870ecc1408ab4918337c423bc58911fd0b660da836b052606cc8c780070e5e1cc469082d908ee0f141d98bde8ba31cc46c083b3065a2d6a23bc00719ba419216cc00708ee34a20dac1b3231e0a4c6a581a3036a2b7c00386df0dde1bac3998d1f1baa3774121823b1bc618e41e282a71b660c7c1d982d9008243646ad83191632189483b8dd885b31cbc6a08d3d017a249c55f88d908f6439a149c1b305260b6411f80071a52308c69842938366001c14981b3036a0b6411f836b1186001c36f86ef0dc6230403a82390e560c7c47e85d111ff1cbc3988bdf18220d6c58648fd8dde1b7c11c831f000e346c03a872f0e620bbc95690d909de344c83283191619230e163872d0c9a1b32460c007154634ac39a872f0e661cc468884c9094e244c5fb85d1a0ca13bc95642d98366463c003823f1a3d06d60d9918f036a0b646fd8dd70ba221061cd8687231e375c6f380071a461ccc396823b1b6e0a9c1408af28ba31cb416a91d91b4a0f2439a872f1bfa4aa427786031bfe16242f68cd70e92310216cc1b5079206cc8c787310ba237b46d48ddd07720b62409c23b054d17460d981b507921744460846f036606d41e485d11026230c1b5884100d5230e0d183c9231e352c56f8dd51bca368426c80c7077208ec49592409183204c0d981b5079217448c7873311860dac420823b054e235c5da88c091af134426c8e16918306cc8c781b50792204c461836b0e6a1cbc399872d0e6213244608915123211e448848c18366463c0da83c90ba208ec40988c30346352c56f88c0918737546f28da107721cfc63048c19182230c6d180bd1a75230e06380bb1a852306057877f11361dcc4608da31b6a350c0b78039050a020a460cd3d21c9210639a872f0e661cb43988043008243a402391b9099629a4535847914cd204e92581b28ba3463c0038d211026337448741b58366001c1dd81b3000e0a4c0da81b3047e17423afd1131b5d17468c7800708ef174469841b583660b1c39691d30366001c0da83bb847e348a0dac1b3000e06d4149c23f1a5106d60d981b5047e0a4a130d0f704d106d60d9918f154608fc0038d1f06d623fa0d9c6ef0dc6004c0d98d8d1b160d0c1e283ba8367004c003806f0366348c6fd8dc71bce016415981b5035a) (ReplayFast.packedGroup 6 0x1e343ec43bb8b96098a1cdc31f04d10e5e2aa85e486e7178c2f285250b390c7e5e587a4828f051c14981a302920c7c7f98fef1ce23da415a83b3018604e4914915f0697216c40a431f83460afc17d8e7f1eea3b9409c80b915790bee15f81a307660b647b88e79018604e455e42d9857e01640d1888324510a4e7fb901d1d0a3de415980c3027207ce0d081b9865e2af20d9c3b3201505a615f81a306d643d41cf87cd112e20420a4c32b065a3da20a3cfa31f5a39647d58f51057e0ccc0618139034e2af2097c07f0dde1b8c0978af9149104be03f82c90e620ebc03f82c90e620eac0b4812f00fe1b8c3778347037206cc8bf814705921bac37182450496052432e80a303e616245e741f39b9e37846a68dbf1c320ae41428643232106e603f82c900ea02dc0dc913500fd06e60208075012a45ec52b8501229106ce37186ef068e45fc39a807f22321cc416483ab0e6606cc6c18d971b12494c69c8aa30992365430185ed094e2fe412d82ef159906ce03f91190e620b241d5872d036602cc0dc8da10d0e1b4489741b98e6a064c397873103721624465891702de350412d82ef11c106e6059872d0da20a4a0d9c07f22320b2405b81b31b421a1c276912e836b205c41641b380fe04bc16486e3064e1bac0d9824b029219745e780a283670b2488c92d70e620eac2c48dcf0526353402c8aa301764a0a097c73100fe0b241d5812f02d30bbc877412f80fe44641648327025e05a403a929500fe001c88c82c920ca43c40038d2d1a321cd4397872d1a56180c5e6416980fe44640038d191a2e0b2439a87330e5a064c688816902de419446792c91a5613242538a7a825f001c68f8d171a320664396812f0d0e02cc3688d3082d3001c68c81470e6a1cbc39681931a2205bc547415191361e7a097c0071a3a347c15c8687036a34c203fc0070dde1b8c39987310366050c57c8151078a0d140a3807f1a5237ec6f68d7b241a0ecc5ad812f231e377412d881305f504be37786e303662be41a28151078a1cc403f8d7b241a37b46fd83b316b6069c02b82b5000e34a40a1814700ee1cbc6e5812f1b5244cc88b81691a9205f406680bd1ac602bc8a08ddd1b7606e412482d1228e384a097c07f02a237b46e583c50dde1b8c0d98af9068a35ec9068dfb07662e1c3988b5b1202069c02b82b50286051c06380af1bba2c1c13f914f0d7607cc70940afa1ea096c89c407f8366050c0a3807f015e463c6eb868724960e6a057c1b3015e44cc03f8d45222e05f46af80370286227c02b81511bce001c691872f0e6201dc0b4802502d601cc37786e315f20d14375872d1b8e0cbc0978dd7160e09f462682d104920e6c32e882517a504be15980bd21ea0a0c587407f815e06cc88b817d2266050c37786e315f20d140a38151078a1ccc3768a0508f611e4097918f1a960aa403f82d9047634f419682fb8e622aac554838d15650b660d98af902a20f140579133222e05f40a186ef0dc60d140a38a0508f611e4097918f1a9601fc03b87350e6641c419682d508ee02dc27184c880ff1ccc8c782a900e61cc46ba8d511a6e35cc1d98037017a0a0c35e8ac5156a0e5c03f412f8366050c37786e315f20d140a38151078a02bc376872f0e6201dc0b4801922661cd4399831f08ee41fc26440af80e606cc0a186ef0dc62be41a2814702a20f141dd80af113e36946f38057033604bc6e3918f0476352c6eb8db70d0e0a041cd8c0f229d04be1de8143113e066c02b8073028e1cbc398832f05662dec5ad847b229e09fc12d8b071bad02be0d98151077601cc0a186ef0dc62be41a28147078a281423d812f231e08ec6a582d9218e069c6a581430dde1b8c57c8345028e0f1406680d705f602bc6ce8d5507660cb48a040af834e015c19680ae85f7069c6d18db51aba0cb446042d980e62be46b68d750ea60ee435e412f83661bbc3718af9068a05441e283bb025e092416c40af8e62031c1dc90e7015e2d6c3c1825b112e356c3cc837285b32be40a1814705b2210403b87350dbe1cbc37786eb0e661cc488b8169004a035c0cb8321011e086c31b840700d504be1e48af90dde1b8c1a580730286051c502847b08fa2be417d91ab0ea601dc397873102d2033406b812f1b3e36746aa833303a600f4110801515861f42097c72f0e6201dc0b480d7222e05ac0d391ab15f20bec3ab80c7077202bc873877f04fe226c58387b3037604bc6ab82811ab51d5e17d8dc51aba36d48ff81d322060dca3a9caf91ada35d46b7819d018e0ee4873827f05022c1c6b943bb800e348c69086ed056a0eea376c073222e05f40b5913315f2001c3978d211a2a46546888d13056a015c0d380370dda020c3ba889d0f021d4c0578d2b09ae417c69646ed800e09fc1418b071a3d1af68c7872d124a492c89443bb95f2001c690875b1a2a34640d383b92376344c067812f000e2be468a805700e61cbc88b816b03761edc3dc8897110a1e643c2811f015e152426784d70bce34b21b9c0cf025e04720a8c1b302860544401823f02a2463c0038d291a3e492c3438d3085270dcc6f04165804e10720a8c1b315f2050c03b80070dbe1cbc37786e30e620d2c0b29133222e05a40be80250eba1af40a8889f1a46371c6a28d5f1bae09148f783211b6e3134197878682a301dc397873102d200943ae80cd0032)))) (q (q (ReplayFast.packedGroup 6 0x556037815482b701bc0ad408380da020a240c0730901055e0378156844f0164113422580b20892091c0570245047e02b811e8243015c090411d80ae047223fc07308fd120e0398482810b01b4042426980e209a2242c07309090996038826482b301bc0ac48819132223a433c89910cd1d6644b875890e3225c43847fd912e1ff23e1c8970f851e3e44b878e90c3226c924475191361d42411c89b1101206644d88229017206440547f790321fda3f2c8190fc91ec640c87b0909f2184427484790c2211a419c8611065208643088208f5f21843d743d391160f4a43dc88b10f520c6445883090d3222c434476191421d8243bc8a110ed21be450886e902f205c4444875902e21d242ec81710b920f640b883c90b7216c443487390b621ca400c85b10011f1e42d87c690b3221442c47ff910a1ffa3dcc8850f711d5644e87548f8322743e046dd912a1b72446c8930db9206e44886dc8ec3223436e43d390360f4a00ac76100291d663ac80148eab1d5400a47518ea20052409c0c100aa204a4ecc36b03460aec1cc413b80aa0664061813b006205b440949d780b2495a4e5c0d300ae44923f0c1990fc1272603c90a2931701e48524989809e426a04cc0750131025603a80948c731bec31c43238dfe0c8a24dc07b0935127e03d849e8d3f1cb434f427d80f209f2139c07904e509de03c827684f301e413c427b80f209ea1bfc73106fd166639785988d471cb4351459b8e5e166a2cec72f0b39165e3978596812701d4049409180ea024204bc075012d18de37d86368c7f1bec31f463b8df618ea31ec6fb0c79151e37e85468d431cb435046a58e5a1a9234ec72d0d390c8637f8320864b1bfc192472b8df21caa1c2c73107090e06398838086fb1cc41be492780ee413a0b1c07702c5058603b816082cf01dc0b3459f8e5e167a097c475025d249637f908692470f748414921808e41da48dc0071a6124660038d2c922f001c6954915800e34a2489c0071a4924460038d20921f001c68f4907800e3472481c0071a3524060038d1891ff001c68948fd800e344246bc0071a2d232e0038d229187001c69748c18082227e0c3879e910712fc39d48418f4a073a416c4cf016e0b5c80384d50dbd209615883bb80e20eea40ad10d1e611f564c48262878306641e087d48f2b01048bd87950412042a3d0c7a10435204e89b805e900738e40b88e288fc301bc068816d02a51f7630e802a8faf12ec28547d5818604ec0b6913722c91f46354873a8f9b222c3f0476b8772067406181d700e20ad403a813b22ca1d9c3b5889b112e1f543db8263037609fc140816b23263e723e4c75303751e9e06191648f4b12fc8334147a2ce051a3d0c6ad0e751e7e03a80930122072c35890548f371594096479988b640423cac04100ea45ec049878d8d620a9a3c3c3b10ade073a3c2c0cd01aa0e6c3c1c78302de05b475847839dae05c478f478184c61f5c3ee889d10b61fa43bd82dd01061dfe1d88c068eeb0a0c1408ed8873701c40d1836b0736054a3afc3c50391172e1dc80c706d6068c15a80410b9609fc8bd816b0ea607040dd813d00d63c9423780d5200247c43aec5ed20051d4e03887b90f6a221444e87db0f4224822e5c2b506d6031c1dc8071131209921c5d1590fad051e0a3838b1fee40747d6900d1ef20acc0d081d70b963f2c06391751dce05bc19781372245172e0eb80d3034201bc15980590b963b9c14182630fb2225c3e6832f21e9172e0eb82b300b20cbc87a87cf110a1f343cd8897023a1f6409982631e6209fc86c438b87163eac7f9900b1eea01bc0d1836b01a60afc0eb833304d21f643eb87dd112e227442d8799101e1e9c2e4922902a60ec40d8816b03923f221c5c2b522ea1d4c1c58f711dc20ccc2e5875b9fb61d5e02288288b9702f402c81d3050e425411043c98fce0b821c5c2b500e2075c1c58f5106d609a43ec88970f9a172a1c5c33303ae01c402c82b507923b3c141838a87930ccc0eb807100b20ad41b583c88ea70ad47f78fa31ed23b7403881a306d6034c05e828304ca1f5c3ee889d10b61fa43d3815302d605bc7e182dd0ddb0ec40e446df88b6400235ec0710f6e1f640dd82630d7705ac13f917a8bc7436478945cb80b20ad40a490f48b93068c02c833320d50a4e0208fa30526032c83f900085273da40698fef06d60ad4149816b02920bee1d991e285270ad48bd847704fe1f5c44e87e907660b720a3c14705263eb2033c0c300be00d4815807504fe025425184bb205e0bec81884eb0aaa019a2e2c05900ce10f43b3864111363362033c05f00ce00d421f922520550bee3e484d30bda1dfc44d883709f5051e0a382fb1fe63fbc7388fa31ed205241cf447780e201d4134826503aa09fc8c98fd6873f034c0d180c300aa0dac03882b508ee056c0a9816b073e400c2e2813508fa3f0a2e2c1a3018601541b582b520d61e5444d876700aa01c48af885b0fba4b64134439f8b8a0a5c09185c90f3a0d2c1cf45c58b8e1714903839e88ef015403887a30f4a225c44287990fb641ac1328135026209fc7e190d91e490bee0a38149057e016417d8e591f563e9c7a880c300e2075c0d3921f21ea2af47cb87cd0262225c78987d921b209fc13142fb857e0164037847705f6402a23ec5f7039511ee30081cc88ef0dac0eb83c984d2) (ReplayFast.packedGroup 6 0x6641de814115863f5c0258ae11e4a2c1c13f8b0f006a3ff45868141077a015406390db0376133c3db87d722de488a3ebc04b087e2b7c3eb4b0f90262c360b58090960f0ac403882dd0faa1fac0028af9a2de017a570c19902da00c44094adf887e111c80285450c6a0f5420d47d78fae400256ec1d50066098c866805e884700247e180c700ce108c567cedd02de0ef414182b100e2228400287d4959b1aac1544ac58072075455ec0831662098a211cfc3008201d4063819900d62af479283bd15863f5c4168dcb1b920ac403882e50fce218402b8f6901aa04a42118563024e1c8485b4ac380e20a040ea87d4957b031c0cc82b102da0ef409e8a9f837629c43dd400980ce2a7c76e80bd05060ac40048f2502e200dc45083b1155707241e4c1cf0b5a0652004cedd001239c45558fd7009e02f414183c907622af255fc32707592af601781c902d6020c3bb916f00be2ade09c8f69156b035497043c9805e02f414182b105ba22843f5816b22de017c09c8f6901aa41cc09485690395002605e8283056200240e4816b079245dc13180051567020c3bd876305c10f2605e83c880132aac7eb91a5009e02f414182b100e20ec416e87d50fd20024002918d114209940b581450396439c416801f0aea0432558c56908692abe4d9805e955702f414183bb856207541dd4aa983161cea1edcaa50e750f661ed83d90ded2a9602582a30982025254fca9f1e4a1d7c7eb804b1b9637243cf818b154a39c409f8aa2954f06942698df2954b2a7c792875f1fae012c4144aa38e762a8602582a3012a1aa45174a9f9b9637240e04a91869a0b92547c041024e009406f832114f71e643d0c2a30e751e663d080948ebf0ac4140803d0527075418c826303f2051e3e187d880cf051c193829300ce1e620d9c17113f1019e0338293028e0c9c0d9875f1f4e40347708fc703460ee40b7834114f639e40178141102529ee7708fc707723e9c0b78a671fb629ec05e82b3044a449c3f3889094f7190412490150c86405c276845f2305299e15980bd00720a1c45041b3828e0a4c3af8fa700ce3b8405e900d05660c9c3ad81b314ce29a689387e705c9299e03f900d1dc20d0473c81b3005e02f46ed82b3064e088411281d103a63f6c53388a104fe29a479480d5009e04a43908343063a262410d818904a618cc39d4a69817a068c03782b300b204fc53490e10f4d299e0b5817114ce3ca2534c02f017a0acc5348a738ede29c63b182e494d329a4031475b8eb602f4159803903a60a1c11087cb224e45143f380830efe0b723afc29303ae0acc0338147064e1d7c767828314d7098c524c7d9113f469c4eb475f83ae0acc3af826904c60dac1418ee680cf0a4c0a3832700ce1e623b5c1351395019e8ba8293028e019c7d3900d1cf2068c3b58fc7077204ec7948141064e22247b8900d07720acc5248221000a074c44f881294930c9c4448f71201a0ee406187cf21fa1ee43b781bb2442227e0b58a671fb51dae15980c30ed640340d1806f1bb60c9c03f81c11e52034444f81db03b2074c7ed804b0f3e05ac09f8a4894d3133c320843f2305292601880d1018640340d1806f056601f402c807f0f4e1d9c3b4876f02a2449c43087ed0ec6055411280f70a2a29243ef83b3051a0b72524c4cf1bb621443b0858b0c8a134c80a901108b21e9628687a50a15227e6ed81c11e5200c406182b300b208843e590fd0ede23a426780630eaa10fc1e78a64901f030c6ed87a700be3ca4016889e8ed740340d18ddb064e01fc7b88abd02623ca40e0c049113d019e14982b322ea051c193807103ae29240e08e851f5a3f2c0cc83c113ae3cc43e590fd231a1dbc13180490282019a2e0c269231a203a0e0c1d700e20acc02c832713ae1f2c3e790fd231a1ee4902826904c60dac1408e591f2e3e74061876b077222240ce8f13073a3d4447480d514ce05ac0e085c123e23eda533c0d51312295e0948721068529260eb82b3064e295c74289d70f9643f48c6876f04c609fc86c8a491e6129962ad843494af0c9c0eb82b313ae1f2c87e918d0ede09a4131836b04fe396486c8f13149304fc3d34a05a21610f24fcc0d107351e6680e8fab20160aec1b581d704d21d7e3ec8349a34e08821a0c3410dd20d222e5c0cb0f310bee239824e8527051c1938fa31fee3fbc7f9836b05760a4c76e828304ca1f6c90283b313b10a4e7d18ff703463fbc15d836b1fe6051c19382931ce20bec7e183b90732203c8c68269001e478c0b5847685f73e8c0d1836b0b960bec0c38f2485f73e8c1b581a305f6172e15d81c908ee0ec41cfc7db240a0e6217dc0311f4603441cf8f69018601540d182bb06d601bc0b581530f4644142ad916f23ba04a403184cf004e10fc21a42939f463fdc7f782bb06d63fcc6e4807f028e0c9c14985cb1f861d7c460816b1e4a034417d406780aa019a057c059015d1f5615887d4914301b48ad489d80b243e244dc059227d2266021907e912f01c456745cd856617321cdc2bb073505a602c8168912b01c46e84893818a4ac2448c2b5241d175626d85d4911f16cc84e488b8e62427a444c19b243d087e036821e910f0ae48c84885a0ea01fa031c05500c5017e02a805e80cb0154032406180aa01820a9c06f02a5088602c8220810f01b4043426780e2099a131c07104c5)) (q (ReplayFast.packedGroup 6 0x75c3c08eb10c5e0c9c4eb90fd0ede22143d3462f8012075c213878105462214317478181860ac40388283005e1e02442c13f1d6118be0048aab0186016c0eb82b100e20ec43ea8b9b04fe0a0c7588bcf0f4e049c3b3801901be2d5489383210442157412983510c6618bc35189ba8547109c1518a9111092b3e1b483ae952304fc78f8139156a3d62442c2a3084e00240338885162a3d6406a87e91f7e030c524c04b1b4e01d4003812702520c9c19e833713ae43f43b7805f006a3f3c1ec802b0aa2078a4d7c5490c8210f218fc153063e09a2449c5af0e75221615184270fd23efc025800903ae0ac478f87a70ece45dc131827f16ca02422aec127004a086c129867d0c6618bc3518a308547109c061800903ae01c42ae8b95027e0a8a27dc1e304350a8e061800700b20ac40388d6109f604e47918f0500961e7c0c58885039e17a430085f71e7a3cfc39d81a509a60a8c5528861012a3ccc41b84a3112522160038d6100961e7c0c580c300b6075c03883b10faa1cec13f8aa5012a3ccc25f80351e7a2214221832700c623b44eb4871a2de018a3c3c4bb1e791576003887100961e1c13f90d90122062c2ae90fd0ede1e9c4d78d6107b51576025878704fe02440c5816b012a436458a800703ae0ac411083270aba12fc39d86fb1af22d5409349af81861e9c02f80351e6515760eb82b104420c9c58a80c300b615743b4876f0fda1d8c4428f0501a200c454880f4910b049c5aa86ad098618d4129455d800e1e9c6b0855d1e091e1e06181d705622c1c13183b10fb245bc3c3487180b609323f4c0c305620a0456e4787954207240c381cf0b5a001c3d38d610e751dd63b087f0884f00240338775084e1e1c06580bd1c523bbc6f48ed90ebe3ac48d28471049d1e1e0eb87e90f0e38a23f4cbb5008a01ac21f824903ae0ac456782831de61dec3e587d3224e463443a87e704d20b941b483b106be19b432190c11de91dee0eb822117960cbc7604427884e45d473144fb83ae0ac41408ac304c60d4c52444278eea002427d80cb084e24546938e93038238e43af8e6b00961e7c0c58c0d0e75109e065806700ea0104035887104921fa413f845b21b2109c3bd4871808201ac06589af21b2061c5d947e9910e41fc3cad03f0c862f1482044fb80ce01d43ba800922ea245469381c11c721fa4735804b0f3e062c438827f012a04cc72688830946349c48a8059056201c4749855d064e275c3e990fd224e20f43f388851d321354172879509f5221616b80b7099e13bc47481a51d291576093812d01c2037c5aa855d0d5a1bdc31884c290e3075c158807104c61f543ec91a706a608823f4c1d7050220923cac5e90762073a337c32706a60d5c09382e516aa1fac31188710cdd109e08b917b031643640208e0b1c122f7c2138337039e0c845af92cd0f311dee79e81331f091dd6004877b019602f43ca8eef1c5237a405e81d705621dd476c82630fb2469c1108327179e1d7c8868eb08f2b1dec06587951cc6097c7e9479581961e5448a8d271d26221402587e904fe024404a818b11051fa60048795110a032c74981d70562098c8c687e91a4e24548cf8aa120ce073a442cd27122a22140e08e38910b1d7c7354795819600240208885030e469404981cb0f2a141c06a8bf6910b01040658067179a09fc1408095110a45ec0c58041012a01d40358aa117d6382c704873a97d714045178beb016d221613f917b031622146dc88831fcd2f36033800917f22f32606c2a3181712fc04a4b6b962a2daa5fcc1d70562098c3ec91a704420c9c8c687e9008201d4065806b05be2a841d881c9039e062c5fc8bdf17ed2fe62828beb145d2fde58a8f8497d70b5c3504be7816a0eba5efce0b1c122a3a5e6c041019601ac4d7c24f08e23cf43af8fe68ef700240eb8067135e1dec56fced70f0f0a0c412477b83ae016415880710f0e38a4141888704c619043ec91f522a6469c3bd8221064e2b7c8868e4d0342034c08f88e90a92133c21e83cf07aa005401d8e8a95bf38a44018adf1c711e1e1588bcd234a2ed41248acf05062f3c77980d5179604a489387e70f0e0b925ecc7cf0ffe0d825e6c2b1176a2f341248bdf05062f3c7798bcb224e1f9c5ec82e497cb0d6c4de4bcb83ae2f2a5efc1d700e21f545ecc3b107912f3e58a8ec0979b075c158807103920ec412487d505063bcc58a8ec105ca1fac8d38bcb844246241938643024e3bd400f8bc585ae2d325dac1d70eea20925cdc07115861f541418ed895bf00dc04149af80122b7c0248b9b1b52369c7318bb522f602540c689af15463efa4d7c2810fa226ba5dac1d704fe20925d9c0490f1a024a5d1cb151eb12e6e0eb8071172b43640c3827f0dda1f5256fc00903ae2b7c7318041104a2dd613f8b71a2f62d9604a8b198b66064256fc00915be38e43af8e6b00962b3c13f80910316349c48a8aa295bf2b7c13f8b6516312dae6bd8d790e752d965508041012a45ec85386a3145d2d6e3cc802503c6158c094442784920104035917b0316025403a8b1b16622d540938129074a109c05b4b55804a037c190821a9663101c35690a70c6d2c6e6bd8d7911063e1258cc04122f12c561978b0d93ae434c4e54adf80122b3e0eb8824909f063439d47d7909e2232211c3b1074d00260048fc3018e108c7388acf018e) (q (ReplayFast.packedGroup 6 0x248058ff31f562c547ba806703ae0ae46f58ded008223043cf813b1e5a05ac0c58327067a0cdc068832113ae1f2c3f6918d06e6098c7ef827f16b50056004900b1fe63eac58a8f7500ce075c03782b9050e3b943cc8561034a40943cd832713ae1f2c87e91450fda46341348145029a00548f98f2c802b016401b801501ee02141f68921203d1e6602180451e5a3f7c0b88ac48ac301bc15c805900d6158419389d721fa23a43cc8129003e203e5f5880e8f331e64407c45b20451e662698565204915860eb806f05720164093910d003e03347968171006e2b147ef8249204e2f348c4889d0f962fac8a287ed0eaa408c04280f708ca0fb480f42878012402c7f98fab162a3dd403381d700de0ae402c8deb1bda0104460879f1e5a05ac0c580d102760c9c19e833713ae0c843e590fd0fda4634131827f012a0a1c47481a5204a0dcc7ef8799004a078c2b0812886e700f4151c31901e90a1e03a8deb1bda133c5f580b720460e94420413b808237b46f5879f031623041b9806a80130024151813b050e19be73c8139027e19ba1ecc3d908350a1e1438fc7027a04dc337cf29156a3dc2143c66f017a0a1c770466fa2ea19ba3adc3b111cd19be7708fa7101e3dc43ad82b3064e0d4c093910d00323ca40358171006e10fc53388a11fb609fc124866f2029203e09986359e52070622f91a4827700241518fa703823f1c0cc83bd0c6a39e409d8ee10fd300bc0b7881282770164159806f018e06641de81f31ee204ec794880f202203e43f4480f81aa47c480984d322351fa606387e902d606ec40987bb006a1d8c80782dd0976109a3f4c091012609fc25d82dd201e1fac01a8af88c6b172c7d38fc7018e0acc1de819902de2a7a2e5d1751dc10fbe19789ca83830a8c0e080bd01863b8473c82878082172c03541c180120a8c7d3828703823b843f481a507de404a2a9c4ef17650fbe73c82b303e63dc41f7801923e10fbe73c802f00be1da43f691450ece449c15981f31ee20fbc11081d1001e074c7ed855323e63ca22a9ce79005e05c407a8083062609fc10d82530cfe18cc31a906f0aa6403c808844313d91fa673c82b303e63dc43f4801925c11fa602c82b300de39e4017805f0ece2184267912703e63dc41f782250c82156c50243ef9cf200bc02f876f0ec61da43f68327024e44340668f2902e203d418c83ef1fb5070615180091f4e0a1c0e047d58566190c36043d387a6206a0e0c2b31cf207cc7b880f91bba376c40781c10f3e1d9c3b4876f1e5205ac0c591270fda1d8c068803101ea0c4c18c8fdb07de08840e88a7a8ebf0b5c83e455d89d6159421d45018c221a8a1f7c313064e0d341a891b30ab903e60378059005a0124025804d00be3ca47ed900f0ed203440e983190fda1f043aa80f907830fbc0fe428785463e9c1e08ee1105200b402180451e523f6c0688171050e0c6404180f50f1e1dda1e0c2a31bba376c020879f00d6062c55182fa86e72a3c17d42a38012075c1518283017a2092151c2a31d9e0dcc2808c0f02820f02280cd911b260704789813f078345d472c437380120a8c76781d7078206b406383bd0ebe066c0cf8f511f6e0dcc72c91f30a011e9e8b992228a03031c1de82b31e2629cc3d3437395863e7402580710faa09fc6c9917b012a16cc3f4806b1542140428383728fd301c43ea827f22f62b0c7ce804b16c91d7e06383bd15863e7402581d700e21f5413f875f1cb21fa466e8f128fd300c4587475f83ae031c03883bd0faa09fc1598cdb22f50f061518ecf1f2e36446c981c11e261d7c7ce804b1b22364c3cf818b15450a8e00482a30fd20f0409b813d1d822ad475843c183ae031c1de8b9b03322f3c6698e2907823ac40278c9302d6327a669cbcf03ae031c1de8b9b033206b40228c9302d6327c3c147e985460024033917519a605040cc80c703ae01c43f483bd0faa09fc66ec3bd0092031c159809119b705ac54f4cd98aaa2b7e27584348fd31fa40cc80c703ae01c402c83bd02761f54791827f00960ef403a8091012a05ac86d881315be00d425d8f3299a7334c09b813d1c9a2ad471c4cd3818e0ef45618e6b0096066458a8e4d192605ac0b68e39193f0354093810b064e0c4c5eccbd913ad324e1de80c705662a7a619cc330ed92b161428ac498b70bdc1b74c338f7230ca626c41b0d5a41ea004cfa300123fba620c4df086930ce90c81ba984700b401a901f0976025413f88870c82418a610c031033201bc06282b900b2017c3b38beb10c1306e0c684bd012530460148418981f0a8c7cb4c0d8df21cea5fcc2b30c8642541114beb899e13545efc0b705ae40a25e6c643178a40a25e5c8612519202e40586dc954302440c6809500ea2f2c55084c297970fec2028407176a0444012821a976b03f4100802a97670b5c3694b9584fe220c04a4b07809220a256fc4cf1e7a135493f8f4288470c9c21145538d46184430f821a884f09fc04a42a38012075c21380c30546154c56f4aa7a34e2a9a548c36907551e060eb912722ee18c611082690c5f0c9c1b483a68aa70a8c213800900ce18bc0eb87810aa604e455a8ec08aa7075c3c08d470186001c3f48ed9009e2f3c88680d5067a0cdc193812913ae43f43b7805f244600d421f8ee907b2154c2a286f70c62106a442c563211518be15184270012) (ReplayFast.packedGroup 6 0x9660048fa304b239c41338edd04ca0a8c05c880d1f86066461987bc901b002412c82671dba09947d18e7107860a8c16480b9005e1ef43b4914509e6020a3dec0b9005e017a151c16b02de14c47e1426584b239c41338edd01723fbc7d18ff708ee3e8c7f782591ce2099c76e80b9005e002402f816f1f8605c47928ff703460dac15d80b900aa01bc3b3815122ee2034430826904ca003c13f815b0b0e0a8c178847b87622764193910d02910a8e165900709aa136c800905f2005099e004807504b239c47d18dcb1fde37241518fc30182099c23b8ff7059211ec019803500623f5c7fe8f25150a1d76552884e88f703040cc805500de017c3b6916f0f7206f405b84cf1be60af480382890ebe1d74800447788ee1d9c02f8003000a0e6a23bc36b057605448bb8829001e09a2133c0c102d605b45428f251fae01240ea80330122017c13f876715ba45dc15782bb04ce3fdc1b491308547002412c8e711fde3e8c3de84771fee0b241e188971fae00cc151809f018a400423d81870d763c9244bc3c305921e8e14e82f08547017c3b487ed0392061c79280d1054511de7388477030e3c940688031073620a40ea87a31fae45bc025829d00be019404a80c5200212ec1238ffd088a4012416c2c921e120a61b581a302a51ef600482591fde3e8c0b584771fee14c61e181c888ef39c45428fd70066372c6e482bb06d611dc3ec916f00be019406290010a623c942b5d0d90092306c45b453188ee1f643e1803303aa034418c8293112e07f413f83eb012201347fe433d860e0e0a194c2bb050f0dac1da853084b300247f7828706523f0c76e80bb1f4605bc1228fd70496075401c8285158a401404182590eee3c943e1804303f60cf4035432980123e8c14383291f85108e16492c884b30754068803d06320dcc3c5879302a21f1c3f0825903f10ca60208fef1b963724122806b1fae092c0ea90050ad63c94194809f019240042328c1b1ffa00fc3128b95028f0754131814703f50ca6020806b048a3f5c7f783291fee075412590050ad63c940cc8dcb1b92108c15e9007105205ac0c68075008201ac416843f0592372c6e480b70ebe138c80190010bda06f43de883d09ee128c04a88b785421cea414c041048a45ec04982a10f93224c36fc10d022a036484b4423808201ac1228fd71fde0ca47fb8075105a075412590050ad63c94164819900de1b7c8bd816b08463da406a8799824e04a43b9c337212e430a211c19900de015c069886117720c7c3d9908d06d206ec21189ca8dbf075413f8263231a22dc8ee456b81a205b401e831906e61e4c3e3833d03f90ca615d836b076a0ca476e816f017614c60cc87c8865301041da836b05760664122806b1fae075400a82691e4a1f6c3dc920513b20c9c0a480d502560ca406486de865306ec0b5856b02190a1e0048fef065214c43b98edc806f00dc143477387860b2412281c91fae05ac0ea8039050a1dcc04f80bf04c640043ec84650f863ff412581fb0c4a40123b9c28500720754041877322ee2a44133453187860b242988fa28d7713cc1494531848a07247eb816b030e075479280d1063200f41b987930f8e07e4279c27f05e10ca67f78fa300123fdc1948edd09e609147eb44f386d60aec0ea8039050a06cc1348f250fb246943e1824b03f6401419ec62508aa3ff2194cfef1f463fdc00482451fae005479290d9030e04ee17781c8802b075415d80d1007a0e6c35d8292801300247d58015027639fc09c813f065104ee7f9813b20160ae48ba833c8277402c8ba813b1dc90ca67968ab51ee904ee7f982b90f31019e8c486c1102e1f4a00ac0091f5601bc8058ff30572016403380151cfe2c547ba813b1f92066406085311dca00bc0b7805f10261d9c3b4876d076221848a287b90f02133c04281bd0162128c2f484f30652142481145318a6201d4060819900de0ae402c88c12046308c144805f20521d9c4148860918303040cc806f057201646108beb1e5a23a406a90fd1083275c193855d8ab604aa298c0750182066403782b900b210fc9118767065221821f6c0d502550ca65f58329204504ee8058b151eea04ec1f680c50172408c7728deb1bda137c3d243ed83ae01bc15c80590aba3b94017805f0ece1da48939177228a1fb44eb8263064e0a148868fdf1e5a03440b8875101ee02141e7853109460fb480f8053082d15760eb82b900b2210432088c10aba4092460c07500de069446084cf09b62f7a460d1dd10c246343b3826300be09fc01890d91e59210615c8887231209fc87e90d90ede3cb4018805e90530ae426d8c23204a017c2ae87670c82203e8939188827704ec06280b920463b9403a8329887e0ae422c844f204e407c5e68035231223b4032413b887e2c547ba81d700de0ae402c92230ece1da489391450fda275c8c4832706620ca48868f2d01a200c43a8860d02763b940b880f7010a1e7e28b83d387da0f4a09dc075179a11748134015801200547e4900b00ce04ec05d80c91dca097c811413b9fe63eac7e482b902763b943ccc79910511e6e2ad85618252009c21a42fb864e275a09dcff30332075c03782b900ea010403582fb0492409c5e6880f11390056004900b1fe60ae400a813b067b3b9405f902308ca407c01d845b234a01ac79680451fbe0a1e14282928277)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdac1b68ee7005e017c3b38769224e45143f689d723120c9c389881502a20f4a23bc2b900e201643ec918d22de469c8ee805f244646242678035005e10fc32090611dd10efe004825900ce11dc17582b902ae17147e5884f1e620124048816b077e0ae403880590376204c3db87b3006a45bc8d388612056488c8c484cf087e1904830484f81a22b84018816d00be1d9c3b491270fda275c1a680f490831aa435145c580ea0ae40eb807100b2436479880d10062017c3b388610ea2133c1e780b70596171481a856509b640c223bc2b903ae01c402c836b08ee09a40b587d9231a2a148b791a723ba488402f92232312133c01a843f0c8241847f143d381a205c43a88155010a03dc306851b07a50bae15c81d710823de41b5847704d205ac3ec916f2442017c7b0802f05d5210615c81f285d72a14760415784fe0a7456e8fe080cf0964004815705d6396454f806705920ae40eb8841157e275a033c0ad07863e5c0cf8fb70572091412582ef1f3a3ee4427875f1f76190c0334a9f85920ae40eb8a9f0c621e0426787bf016e005c00f80751d9e1d4c01b828500722b1478981f902d60c4c0854a9f87863e5c16482b903ae01c402c824505de3e7442780b71052133c0b591dd0d7a4634767828504c5213e03a8ecf050a2292420c2c906531f2c8c684f285d7213c54f8e6303322c5472682c905d638a40b7884085d7066415c81d700e2016403a8829016e0ca41754a9f8572213c5488a9f1c522b147358d27122a2a8e1e182c9039e07242d68aa18e760a7c1784a9f87860b2403a80b7099e18c40d284eb1d292a461e18c0689e713cc1314a6b98361cea494c2c90c6201d41649110909f0ae4427833d125229ac56282451f7e066416488411f7d29ae03e82c90572075c0b5816f0f06010c06a8245193e042c7df83b1062600e414287810f7e07e2494c33d057224a45628a6a94f7184431b4a6b848a299e58a8f60925305bc5d1484f909e0cf44948ed703320b2453388419052007c16482b903ae049c19389d70f961f3c8c6884094cf05ac3c1804301aa0434686806a92530b2403a80b7125206640d284eb1fa924a61648075016e133c02082b903ae01c402c86bd1be623a48d391f513ae098c193827f012a16cc8868190909f45d45e748418f72098c0dd827f24c520a615c807100b202dc26786310762447a19ec2c907860eac19e83ac901f2d7c09447c5874e049c06f83828c630ae40eb807100b237cc47491a723ea18c23c2c3c305920ae40eb81a101a60c7c1b483a7064e2c3235ec071109d0ca613f84cf2361055e12c82b90012055c7d68e5906523e5c35e8ecf101e3d443c281d702d605cc789804301aa09140858f9d06260ed41958039050a07e41b087ff0f89203e19986bd1d9e1d4c15c81d7050a29aa35ec3291f2e067415c81d7076a0cac44f86bc86530ae4194816b05f63b3c3c2cac50ea709147ce42fb82d601040c38f1306560bec7a882451f3a275c18c87cb0f9e1fb43ff837306c203341d8812916be073a17dc32b030e3c4c0d382fa86530ae40eb82871d9e09147ce828514cd0bee067811d0f3a43f44eb42878572075c8bd827f14cd055e12c82b90012055c17d875306523a141438e6286530ae45628a7b05722b1412283291f7d1d4e03e82b903ae05ac0b787831cc63f2c021836b04d21f648a987c30b923d643c2824502163efc1898039050a07e217dc2b903ae16e43a98e8506d606cc49482691c7239343ec82fb22191d4e15c8ac514f60ae40eb836b073609a406687d9234e210440645b980fa0ae40eb816b02e20a8c742880306d609a43ed9205101d0a8e1518f3100862c547bc81c90762327a151c2b903ae0dac0d182690fb648140e4826587620cac1cc415784b20ae40eb807100b20994151839f10523a14731836b12521d4c1348e4d037a1f6c8c685e9219647740ab85870b72423c74a4829a2ea3b9c1948ed68547099412c82b903ae0a8c7428e2906d60e6c13480d10fb638e49028187101f11ec0e442a384ca096415c81d705463b9c1b5839b125209a40668ec10fb2049c17dd1a705f50a8e13282590572075c0388059001201d402082a31052061c45b8f31151e1f64131827f012a02dc12284cf064a3f846f98319034a26ec81886a909de1a82151c00904ca096415c82cb0546061c45b90351e620344122824b1fc240cc1b98643101e1e2a547c0d10f1e0dcc53dc2451fc122de15c88a983ae2812132c2590572075c038805904ca22dc1cf8a7b1d0a38a41b588a894f70ae40eb8a7b1dce28161b58a0504d129ee1cf816b0572075c0388059109f01d48bd827f109e098a539c1d70572299e1318a058fb2469c473c32b13ad2306177917a916f09940b582590572075c038805910523a14714836b034622a603a8269109f463488891dc9053096415c81d700e20164004813b1dce0dac0d18269231a477426780b7070222a209dc13b22f520360a489d685b30fbc7bc426582d6096400482a304ca38a417482ea84cb099416c88990f05099616582b903ae016416c82651ddd0b660b582d8873f068c0cc8fca85d705ac8bd80911cc601240b68e388547002415181c885b30ba48bd42a38572075c1d882eb05463b9c1b581a306560e7c13442a3a2f63a14133c32b05b109960388ee71dea0dac0d184d504c1) (ReplayFast.packedGroup 6 0x7e40df8e39100638a406880bb063e398c1b483c3074e0e7e193889f09e506fe164809d013e114c3c18349048a1c4c05d8ed9063205343c587930fda1e0440087b507620e7c0df47139dae00dc7df46458c8a02ec0648eee8c8b3b5c05f8fd28bc72f3c05d8ba288a70f0c55541f98592027c03a81f91c72114c2e2ce63019243c474945b988ae10d2279c09f0fb213ca229c2c90786225c73587810f162a440a6436d90a6162a0fcc09f03f201d41648453019243c41b6451780822dc21b6c041013e3cf4122836d1fcd114e0208f1f048a3efc1b6c03d16ea0a4a0fcc53102d61e141e182c903ae1e043c581f905d71f1419382a38652275a0fcc2eb029a3c120ecc06704b20764151836d03ae027c50241d983b2002412c8067013e07e40de809f048a092c1ed8ee71fc240cc05f8039050a051c817862508ca40aa1edc1d706d609a43ec91a7101a0efe4eb8327221907e6074818703f10a8e12c8067013e076458381bc83f30a8c0de41d984b2075c033809b013e00240ec81db03f20edc7988fcb01a2032481782451fc2075c02c803d06e61e2c893875123120f3c320905c876f075c1b5839b04d203443ed8f1f240a0ed419589d886db3b9c05d8fca86933c7c05d8eb083f309640eb800900ce027c0ec81db002607e4122831791523cc477380371fc107e60eb8041116e37e47988a8f0fb2098c13f917b012a062c1228fe1064a0c643e889ba83b73a144fc8e3883b3076407ac1d7140a03d20ecc1bd02d616e40e483b11182099c77341bd83ae2814742411383ae09fc13187d9234e275c19582931fc103d6798816d1f95019e033800904b20db40ec8fa701ea3b84017805f02261da48a2808304fe03e47e381990fd20ec40acc2c905e103e616483c305e103d608980f51e520b247d38ddd1bb601d407c8187031a3f1c0ac922100be3f6c01a83db201d05660cc806f00b21db48b787b9037a02dc2678df30582405c144875f202217b480941139f4e05ac07c8ee102de14c47e340f981ea3ca47d38ddd1bb603e4542809101263f6c13f82a103a600cc91087670ed244f43e083ef03f23dc418980d51126044a07ac3871f4e0b6c068803100be1d9c3b48151228a1fb40ed814d01ea03dc18b83491dc2020c14587df210221441b7815302b2069428a858a86933e9c018805f0ed21fb40ed814d1fb60b2414e88971f8e498c57041db8062017c3b487c102d605c477080f9150a02447ed827f03a6470a0ecc36d00ce3e9c12c8009201a0afc19583bf1fb60764123901483b3403419581a303b23ca40ed8ee1005e017c3b687ff076e1c9c1b241db857e0cac1df8fdb053a2a1486c816b1f8e0ed440981bb000a0d243db41d9857e0cac1df81a300de016416d80d10062017c3b3876902a2449c43091450fda088411284cf03b607643218645202e0b2c2298ee102e2055404180f70a2a0a2c3f286dc88a701d405b43bf83a64884476822086db019c12c80091cf23e9c1b68ee1048a092c7ed90150c6a00e40e9806f00b2034418c8171029a1e2c3c987910ea21f1c3bc83cf03fa021431186250946403c023846908310e4e17f909686db45d473c414d81a20dca0a2c2451fb5019e12c800900ce05140a683931d9e00bc16482b903ae0db21cfc74b06cd0e4e0a68d91000e0e4c1cf87672442017c7ce803500622a147d8875d1e250e7e03a82c905721e041e18f97033e02dc2758fb6872701d416483930ece488402f92231f3a00b401a829d012a3ec425d8fb5088e091c7dc4393857201c402c8392829b05340cc82c90572075c1df839f1dae00bc1b6c36d00bd0e7e1cf83bf829a06941df845300ea0b2405b889709d63fa2229c075034a066416491091fa90efe16482b903ae48841b6c767224e45dc4eb8269064e2b3a0f9c453086d05360a683bf05720b24038805906da1d9c893886113ae133c19381f3016e11de00f812683e70ae41b6876d0f722f3c0f987e902de48621b6c05f24460db401a802f1dd22f3c1e9c3d3048e3bca1e9c43f088e3bbc1ea855b18810efe0a6839f8592001c15c83c30f021d9c02f836d005e351c551436da442017c0178ed8829b0534164807505720164038836d0ece0e4e888886083e707cc7ac436da442017c911802d006a00c4164836d150a0a74123816b012a16cc1c98007073e40ec70783da873f01d4223839f01aa20a4524439f857207cc58d43939e823ccc223878686db01d41648fbf016e20a4267816b0c620bbc04842eb912e299a0a6c3c3125105160338145001209640a68fad1d9e00bc02f81578ece449c473414d9f5a05340ce8f9702ae1d9c910805f1f3a00c454281871e25055e15c81d7224e45dc4eb839304d105367d6814d1f2e0ae40eb83b50656275c3e587cf21fa46343dc876f04c606ec02f827f02d600b4048414d9f5a0ae40eb832b13ae1f2c87e918d0ede098c02f827f0062178a0a2c06704b20ae40eb807100b2002417583bf0346055c773802f00be1d9c3b4912722ee45143f689d7231209a4193871306da05140a6910d010a1d44798860d0f3e03da0abc1a3073e0ae40eb807100b20b6c03e815721b23cc4068803100be1d9c3b4912722ee1d443f689d7231209a4131860d0e260db40a280f70a2e1d843ef8373051d0efe004825900ce0bac15c81d700e201641df847704d2)) (q (ReplayFast.packedGroup 6 0x3e748c2816b158a097c76740f9848a06cc07c82c90786073c2ff819500ea0104282806a81f3097c0c640398012019c15c81d701f200e448a8e591a4e07e40e4816b030e06247148ac51cd606f41648aa0837b0ae40de41f987863a140a3c36b0b8211ea01cc0670572002412291a5049607e46c98d911f3a3ee407b8ecf00720a140a3862508aa3ec20fcc00904964694021824500ce0ae4009816b030e07340a282c90786073c0fc8ac51fce09643ae8f6084b3068431884d30bee3fa20fcc2b907860b240eb8ef306521dea0e6c2b907b5004e12591a5048a004c0e68531028907363768266828b0ae47738fe1206600e414281470c4a11548154013808609140fc80130dbe1bf407b40f98012019c0eb8059002a073472c814502d6076c16483c3039e17dc74a81a501f1051623e81c91d2a0f0c0d284d3028a3a120e6c00900ce0ae412281cd1e263e7418c803d052600dc490827f1d9e3ec4020917b031602541258325037f130c0df8fb8839b00241228067036607340c683c3079107360048067036605ac122818b064a0cf4089c0090496010412280670572075c19b80d107363f84819803d0632044c04a8921098640ac0dfc6a90d5a18945a341b3848a04ec298818d85720c5a07cc4d30c61005615c8e931f6a3cf41228fe7007a0a4c01b827f1dde005407c902e82ab0f841ef86f680cf019c738805b027e2adc792406780ce05547e180bb01923b7412f900082ab019c04f8009048a3f5c6e58dc902aa3c9407b824b1dba401405f8039050a40040a384650c4a3ff20aac067001209147eb81d51f4645d476e80bf036640047fb81538786450a033c1c100cd051603882bb06d6098207bc04300d6091486c818705420bbc36f81cd0126419c20285ab0985019e00482451fae3c9401e8fa303aa45d476e828502e2020c3bb87c32385016e004825900ce027c02d8ddb1bba03dc73c80c1018a02e47e390111dc215ac7d38ddd1bb6051417d8fda828b01d44168144829b23b4111414583a63ca48068319065608843e587cf0fda1ffc0a6877f06c103de02d80670136027404f8259001203dc7e381450192404405d8ee11bb601042298ddd14d505167e38fa700b23ca412280d102da3f6c0e9803d029a1e2c0a891270ea21f840aa851b03a60884111860d05f20cac198880b06dd03de02d806701ee3b8405f901111320964033805b01ee3b847d3809d013e00247948171031a0b241e1814501a2074c0a6878b02a2449c0a9862f0441063602d8fa701ee3b847948067013e0964004900d02e20cac0c640f780b637746ed8009008203dc86c818705420a743e4809281ef002412c806700b63e9c04f8f2901ee0b2412283c31fb6074c0e4816b029a1e2c89e912707de08847b883270f8903de806832b1e5203dc0e4816b031b09147ed81d3029a0884893878a81ef3ca40208ddd1bb623040c5873b048a0a847ed8325012a0c6435489ba80b7019c04f82590012063400380c1018a02e402d8d911f2e3ed476780f70ad63c4a07bc075105a3eb4018800703ae0cac4eb87cb21fa46343b7826300ca09fc21f80f705e2364405a87a481ef36441d88bd906320bec7ce405b80ce063405c80c10136027404f82590012016c76b80f7037e0cf477341bf83ae0dac13487d922a6469c2e483bf1d8103de75880d111523b9c1e182c90062075c02c87810ece1e2c0328bcf0a6205ac18f837301ee0da476c83a7064e275c3e5875507d20f4c774405b80ce063406280c1001201d402d8287059207e40df428780b60124033818d018a03040038259013e002416c8da7050e3f4a16cc1d721b209fc13187d922a6469c4eb8327221a052416c405b80ce0634004805b059201d406280c1067a06fe8788fd280b7019c0c680c5018209640eb809b013e016402d8fcb1e3e3f4c1b580d100620e7a02dc067031a031404d809f04b200240df833701a200c4279803103ae016402d804b009a3f848158319052609fc25d816b07d60dca25dcdf9000e025c25e888280b700c40eb805900b6091c7f08319052609fc048809502d612ec1b9902b07d71e2c3c987ed0ea21f1c3b481fd07d6019202dc4531bf2001c02d825115522a12279c1d700b20dac1cfc2690fb245bc8d3875900ca46241e7843f0c82076219bc1d7140a3cc217dca850096114c55441d989be10da0dfc1d7140a40ba0c6c067013e096400481bf1cb2063476780bf1f6a0cdc44c8f12831b06347d68d911b2601040ec81f91f2e03247da828798360e7a0ecc18d1f5a027c78981d9048a3e74789803d013e0a4c13f851683b309147ce803d05920f0c35d418d831a3b3c1228f9d050a29ca0c6c2fb03b23e5c0648fb5050e06346c88d9300860e7e229873a85f7027c78982fb1d9e0cde01b875285f73c4c0ec8f97048a3e7419583b506322f620ecc2fb050d06fe0338259001207640df84f3066e38a405d8e6307860b240eb8b151c9a0e7c8864337808617142f180d5024e091419b9097021604442d881928b8b010c1e182450392073c125816b0f0a17143aec0d5101d171604f8bcf14ce3e2405f8039050a2fdc0a384650c4a3dfa279c1bf09e601d416481f90b8913ce02484f301aa04a412281270ee601aa279c1f9174603245fb804918362dac229c2a1181507e60c38530837f0b240eb809d013e) (q (ReplayFast.packedGroup 6 0x1c4e43486268ddb01d403c80771d923e440b98f0c8d7b25cc1ca89048c5f01d403b860d8c5e183478d81711da518be3178f928d7709141e6466f8dfe1cea32bcaf90f6d191628684c88c6b01ec03b85250b3918be78781731d9518360b6816f1d5917fe026809483d707ac0f686f68bc701c415888e883e70f540f945cb81a610522e4c49b094216941dd45c580e6135c43045c1857e06ac6f9456b89da10ea298c4df0a15146e162829103be09ca022c04500d5145e3a28d048a03199c64344f38cca198464044bd8e8a323225dc47d1a1e1d2462f447d8e8a1d34630447b8c1218aa237c4a7094a3aba232c68700291156343800888a7196411b4083a122020a213c6870d85108e03c82cf016d107e061805e819f033c0698ea0882b015c96142dd85620b741c58d5284c70ac40ea828104c5103606e812a880b15541f5c4eb08750e9e27283a687d30dec4c543db854202521e9c3a1060e0df21e4c6070c510f062898534877f21bc43143bb8a4a166208ac0d702c1043e08a8019021d0ede16783ac874f0f7421b439f882a007420f439b8de618f21b9c30107050d2635f88650c4e1b5c299433d8a3e151a19bc40d0a8d0cc610883248653184434e4317838e0f1a175c5a50922165a16cc5a70547057c2cc429390a6210c29a4289820a151a132c6150c2600aa130c51f0b2d097e3e6880684b31f9414641f9a1021ea20edc6110c71073617b8374838301cc03881be82930bbc1e240f581ea05241978ff6837f182434641bd8a2a16420dbc2cf06f60eba0d9c00d0445063603984d910c1062e2d2859c82b30f54228843482a70134049414782a606840a3415382a63d340d48fae82a7069c0d181ab1ea9051e0d281a31ef5051601a80c3088a018a09dc6170d39044e2d6819681f7010404940f78596138c36740f582923de2068c0dd024d02162ee85250b2d019e06e816080b70cb408e403d81c60c040b040398a4a16842eb8596806f035c0be8160802b0ae40eb8abc80271a9c280400985020eea003c00900b6001c7f7866f00263f1c09e8634802700548088013017e172a00ac8991e5204cc7b8860120fe11bc8ba81cb0032049c094824b0e421cac0ca850f0b5e1612009c2451fb6074c02c8fa7202218d41228fdb00de034401e83191242403c8ba8ee102e212ac04287770f1e1f0c3ac83c101f5001e02d800900ce00e400980c1018a02e40038f971fa63b5c03a88b7105a3f2a003c007002a00dc76782d9027e3c4a01bc007006e0b6445b81531dcd00de19e81f904b2450a00ac0071dde0b6413240138072004c00a8e591f2e02ec0648ecf04be3ed200ac0130072028404e806700b6002400a80371132398c0de80bb036e04dc7148e4d00ea03541448423024e04a474c8e95064e15244eb87cf10b21cf42e9403785720634122846f00d601041a481b301761c4a00ac0130072019c02d8009002a00dc07b80f51cc503de322804901aa0914035879901ee032445b8fca81ef22dc81740f581923a4a01bc6450572075c0c68245008200dc16480f503b61e043df80f70192056458c842681ef3cf409e8fd281eb0b24322824b048a01d415c81d722f6230413f8781110e1efc3ca80c902b100de15c80f5076e40bc0648fca802700e400480370026364c6c88e5901ee226476780bf1f69004e01b80670012004c1e181cf0c0200e40048067006e004c1e181cf0392061c00a80d5025215bc8d28e29017e3a4a01bc067057200240898e591e2609147ce803d0632248414980371f6209fc767917b03160104192824b20fe06fc04a411380ce0024089860102760f0c0e7413b857206f4122907f00820c5a089c0670012005408983c305920ae40eb82ea8227002403382b9037a091418b800900ce06f4122813b02d6062c1928112802b00e402d8015019204dc7c24015802a05140e08e62828b005401c80670572075c004801305920f0c0e48187028a0cbc151401580b600547ac81331e3d005601c806700b6002400a80bf067a06f40a388b71ef1051e8ba81331d6105167c280bf1d81004e0de8245002646940c3824b039a051201cc14700b6098401c431f8c3e1f72130c261156a050409c8f5885f7194c32b86f684c304fc0a08f1e828f00e402d8147027e3c4c09c8ab51ea1051e004805b00ce00e4130814722860bea0a3c2b903ae0f0c0a38139156a3de217dc00900b6019c01c8261067a0c7c15c805900e2073c45b902f02723de42fb82fb22190c7e15c81d700b201c40a3902f02723de406a910d23e20bee1939031154e275a16cd0d9030e0124150829d01261b7c143c5af0dfa1cea130c33d04c1099609f8f3c84c30ae445481f884b3075c15c836b04d21f6c90281a304c907e609f8f3081f3449c4eb403980b600e407c8e63031a04dc55a8e4c831f16c439d418d9cc604f471c40f98012016c03381c1031a03e48ba818e83b7063c1778b64831b3e5c09e8f1281f3091415c80f9059206343c181b3158a3c8c09e8fbe83673ac409e8ed6831b0ae40eb805922f609fc13187d90f8605640cc86bc82b33efc8838f1e81f30ae419b80f5076e04f47e5403980ce0ae40eb8009007203e444c89151cb2349c0fc81c9039e05ac0c38e2920ce2b14735829f02b206f207cc1d701f239640c6816b02a6076a0c6c531037903e615c824501f2) (ReplayFast.packedGroup 6 0x231e2fd850c918b030402f48c18b0a160c28ec5af0a3a151a45fc6ad0d0522261998888916f074c11048b583ae2272458c2b9231122be0978914915b3a4c2548e2a866f14742d783369153074c41645cb8342172a452c16f1c6122660fa862c912f181c3134893a44e0b82443c1371c5d220e0a0813f02723bf2438c22721a6048a437c71b0e5521962d3873a87371abc10a839b212d217e38887d72175213e2898839215a42a241cc0ef078120b6159889c837304e40dc482983a60b04111481590e220e2409d085086d203e2768436901b16240ad480b83560b0c92d40d38342034c091480380ae06a447443e58a4e0f9437b47ed8572089a2b1c0e10ac604aa3f4c1a702451f862d2848901091f663ec87e1133203bc54047e181d603c450047d9936e29140768b2c8f7f007c05b475381021d4a3dcc7310e751ed628e87b38e421bda3d2c3f50f3f182431347998b5a180a3c9c525074e165a051c72d01460b5c366478f87ea0d223bfc1930322012404a4773860a040419147598d62023c154440b87fa102c015475382f61eac29c41658032059235ec04d013119d638b86750e5518be03a807905de17ce10482a4829b053403142838506247a2efcf7d06563db2141c47712160a0c3bb85df0ae217cc46f88bf00f601d400f801700ee15dc08688dd114a144c076811b0a9a3bec78287730b6a16242fe859b11c117ce2b8877708ee17cc464862f119e096c00f801700f215dc2bd810d114601ac08d8eff027e391a317c571119201ec011801f002e01e400988cd0aee15ec463810d11462314035841b02360fd4781813f1c9517ce3da85710eee11dc2f98587029601dc03a878f0102007c00b80790aee15ec08687530bfa18042fb87b30c5e1af44a3893f115a096c08d8f4a8d7b01ec03a8023002e3134262462f802e01ac03d802300f201dc34280130dda001c20d893f115a046c3d245f38f6a15c43bb807b00f201dc35e85f304b6001c3ac85770af601ec03c801308ee01d40118017083618bc2d585a10bf6257c4a088b102361f72317c6ed0c5d1dee05980b100f601e437287170ea918be23b8075003e005c086862f12be25444a088b1010203b408d8e9e8c5f11dc058807b00ee166c1d785f70c5d1d662b8807b00ee25b44b187590b42166c2ce89570b6a14443bf46bd872a15dc35e85a10ae201ec03b859b0b3a25a43c9895c8be71ed423b80b100f20ebc2f9464581da0f022f9cfed065e3dba2efc791131d0a0e3c8898f121611dc05980750046005c3da82830ef6177c322879f0e321e642b9872b0fb2142420b85f312aa24dc4b589430a2a0fc429987b9107e21442c584a70fba0cbc7ff45f392160a0c2ef864512b61e7c2b9890b05061dec2ef86450e321cac3ec87990f7e24f40d68971129a145427a83f10a66217c2f947bf81620ebc1e3479f8506259a322c07500ee16c42b68195020e22bc1a788f48bbf1dec14187b5121611dc32287590ada177c464464591a60a0c3da890b08ee007c00b8645039604343a9814b12e1177e059807712be177c3df46458f6a11dc03a8023002e1e643cf88df129e1cac3d489330c8a24fc04083f1082e1ee2322c5a50c891ee675f832f1db51dee14180b300f601d4011801700ee16d43dc87590f321e7c2cd87e111be2584464894f0b4a1ea420b8509127e24cc04083f109ea3baa3a9c07700ea1e3c3a9832f0ef63bea3dcc2830f721cac05980230cee1a0421b47b98e32257c4b085bb12d11e9603a80770fba250449785891c823d4c2218f4e85070a0c3d285b50f721f8603d80770b4e166a3eec7dd1d86129475f47dd894e12a47c047a58f4a242a3edc1990fd11f662d986448f4b15243da8477016602c41d785e50f491ed60588021046e1ed43e4c7170e551e9603c80770f661f1c1ca836b117a046c7b942838a92242c23b80b30162008403b87a50bbe0a0c38b8237075e1ee43d987c7072a1af40a588d48f8f3dec1978ff8850715240598023050615e421a47c582363d6c0a08e508f7f052c3d9cf55065e3e92141c47712161e943d9872b0f6a152405985df05061ee63dc896b0b8e25f23dcc5b712e10a0e23b807500f21ee43df832f1fe20a0c1428ff5048e3f623dfc0791ee60a0c1428f77048e3d8a3dccec5065e3b7a3dac0b1004219dc11b47b38a9202cc2ef82f900ee239445f88dd11c2052c28a85b70b1a3d5419690b28c8b01ec03a864508da119c2624645816601ec03a8023002e1ecc059807b00ea1ab432247b38a1a106c26247a58a921e7c3d287a98d021caa3d2c5490166008c21a479f816601ec03b86e70bca167a3ccc0b10c6a169c1d7879583960f1a3c9c5b50a22153445e47918e8a264a376c07b00f2004c03a8023002e1aa4376478f9d760cbc763478b911a1e1e42385328f0b211c44647838b6613223aac6d30d491bb626584c90a0e106a317c6ed0c5e0dac3aa478190d21fca3bbc07500ee1dda3bfc54d11691d5603a80770eaa18ba3bdc1731e911de62d081ca8ddb01e4376877902de05c478c47798dda01d403c8ea902da3b423bbc5ad038e064a3acc07b00ee168c3ac47739df63a7c0b78efc8ed3211c1e0454d8e2a046c076854d215a14d23aec7f710911d6628f859c8eab1d4c1998efb1e9205cc75d475380ea01dc7c78f0b02e63b1a3a8c87b100d)))) (q (q (ReplayFast.packedGroup 6 0xdd630586b70d11026e1ba849f0136057c0888194926f0c1c1d0837e926b1c7c47a4375804a009c1ba486d8096024a36dc86b10da1fdc42386db063524ce10682a68db71b6c29c4931908e14ea497c4dd093521e61ee84e509350a262d7840f0511219e43c88670f3d24a665b87451969247e65b87471951247646e88f791c623ae3a28cec91c733bc46ec7470e96343a468cceb11731d1c68548b3968622863a38b588e7b1cf43a5874d0e8a312a39ec73d0e921d3c678473d98c61d1c624458b8e7a162a44ac027003a0442448c2ef055921fe293802a90fb211c4354855868a03740b1484fa09242c41e048358cfa20ce106863e901b0bbc10682ac900f16dc42747e58d6e321a3efc6b719611ed607880ef13451eb6015830f0f4314a437b41bd8a2a06f485885328e83032c5e547378b8e1f12376cc370e9232da34ac60b0e221a3e17b87848d1b220443c868c8b831a3c3a785c08d1f31843a38c468ce330fc3a38c3a8b2316445a28749162d17fe1fa90a08be346a462c45ef8bde1d3c67545ef988a1d1c62e42178822085c31e45d59a161d1468445cd96b21d2458e45c199de1d2462345918e9e1d1c58f458f83ca0b3413e454d96b21d145ab4511841e2ed2280c0d516a9138605e88a08963032c17244af80b2170224ec4e10bc911fe06185cc88e7069440644538dfa1ed2194c6610a010a8e16480b68543144c2a6405b834e016a14dc2bb11290a660638890851b06ac2ea42718b4e0a8212cc5a311b9087e268847e839b16ac37641c185aa114a05cc0b9043d05e6037872d0e5e01cc8b1417786020df2052c6a70651026e24f809480db23dc037807300da01c404d86ab0d4e23ac4bf81f5051a1f7c84081cd123a05e40528ee11d9e1a3c1bd8ef503823b9a052c17901361a9c4bf88f704b201b403980710d5623ac0fa828d0fc620cc25883f312760fdc4ac87df2102073448e88510d0a128c03781771f4e3f6c052804b0b6a02642c7815f12dd05de0bc809b0d4e25fc47b806d00e601c435588eb03ea0a343ef9081039a2474037868f04e205dc7f58f9d06f63f840e0c73f132105e604d86a712fe23dc12c806d00e601c435588eb03ea0a343f1883309620fcc49d83f712b212bc3ef88510d0a01bc34a81791d9207042da85950b1e25ba0e0c06d00e215d477185eb10fd05e604d86950d4e25fc47b825900da01cc03886ab11d607d414687e3106612c41f9893b07ee25643ef9081039a2474428868500de02942da858f12de16547cd81e102ef012c10d40a580e601b412c807111d60a343f18833095e1f7c84081cd123a1ebc42884a300de15d443f80a5116625bc2f5858e814b01bc036807111a202640bb804b0bda3f7204dc8f704b2128c037807300da01c43388987053605e47788ee11d9e026c47586b30fca201c0e6891d06f63b9c3a08990813701b403880731dc2096404d8001014a09fc3578299052a25fc76c8ee503820b8443e87eb106645bc258862507e63bcc49d806308e638a20bcc29b11ee19c44c3825909461ce441a88eb0d661f943d68807039a24740bc88d1054622cc84c417980de01b40bb817901e206b40748959093a137430189790bde17c477b449d893a126c28f83d70a8d0a8e272849d093600a41f182a304f5127e00d801d06eb09dc05a849a853723dc3388375130e0a6c12c84a30e7201bc03985ff012e025402488eb0d661f944038855039a2474150896f0b2206f4288854712b10a860af859a8537096439c87370e66026c00080a500e601b4038827f0d5e1e84150829b12fe3f6c80581c110fa0b8441987eb096245bc1f9862500c624ec80a84731cf10dd647b8671130e0964251806f00e220d404b80950036007424f849b016a09dc45988eb0d6624743f282f7100e0dd2459c73910ef057c2cc86f5070520d64c388b304b107360378071039919c64c3867111ed20be27782d1016d19c612c88b3094623ac33886b28fcb01cc03680710f9a20c443d828d09621a340f883e70c0a182c31d8673130519c6039806d00e2238c4c688b9105e20d443b87e50d1a0a34302860b03e2260c338863b121713ac2aa81589173238c4c685b500e601b425884af121625641f8893b0cf615cc45c8965109e21bc484490b8af215dc49d84f512f1238e3a28990916701cc03686af12fe070443e883309620fdc1f98959127615d42bc89790e96263243fc25900e601b403889770d561a9c471897503ea0a343f1883309620fcc43f897b06ba22ca482c1c70f3123760af88dc90ff21fc4ba893507ee15e44a9487f8af615dc49c83f71261096612c86ad129509664bf806d00e224144a586a9130e23ac0e081f504b221fa482c6b1129523d6183834291db0c041bf469b89d20b4434d86ce8fdb075c3f648e787ee11ea383c7110e0e1c3468348e5945227ec1fb8a0689e7320c2798c7e810700bc04148e1a1a6048246fc1d3057e088246ec51f0b31186e30d802a91ab0f54620447f87a2129423f48d387060eba467c64b101d23160f289c88ef30afc195889a810702e4041805e87f30504462403f807e110431283f8883f1aa430e848f0d3906060c0877902c500c6018841e8d9b077411b46cb8d9602d436641fd83a608840fe87c10f9511ae0268090808f011c235806a919b16bc2a348c98a2a14ca2fdc5fb0e75) (ReplayFast.packedGroup 6 0x214e185834290a3169c2cb484f872a1f1a403c5ad0e750e8e1d180b68faf27843a48a368f1715dc2a6477582fa0eda3a5c70b19911cde62f835914691c561ea84388e1f094c022824e8e13198c681467b8a2a144c65c467187420f1a30dc1bf212d186657b81f516ad17763eb88c88b2308f41a3458b920a0db628180b6861f1c7437b82718c32186a136c3ff0a8d06fe100820f0055026e04d88f7013623720dec86705b106160de8ce68137061404d8ce7030a026c0dec74719f906160c285c1128617bc338826c830b19c42e08943030a1d2c0de88e3168106f604d85c1030a1d2c0df878b0ce2250c2c881bd04e20db41878b9686db11e440381f50b162ba2187c34f13e909c65d2834f13fd06fe46885c1030a1d2c33889430c1206fc2c8891f1166289428a80ef19de2b9c5de81f50e1e0bd43ba831a837f16cc2e0815f0c6a1f8405b83a307020b141e241858ce217044a181bf030a1e2c5a188d1123e3354304851504e2325465e8bbd08f20db2138c609197e2ba45df8c970e2a07d417a8af111cd06160c281bf8ce217044a181bf04db22cc512834f177906fe33881bf19aa17842e0894306021774512830f212e0c840be83cd19de091465e8737177906fe0af81bf0de21bd4384888b07062564462826d091213ac13846718ce215b42e086710bde250c4278747116622e46688bd3146e339430487150b6e146417a867a909f1e2c28f81be8ce317044a186710e961d1c4598bd3069e28da3b0c3f707ea31aa338c5c1128619c43a388b31172334465b8bd305ea182438a85130ec220fc41c8a368ce317044a183010bba0c3c84b83210286057c074817d079a178412287470ce23392403c3f711ce201c435436d8b8e0db2403c84711911f5e43e847a830b026c0c245ef860217ba3c5c6f90136169c35987b88f0b1e1429c41bd8c122c945958b45160a0fdc28a870f0f160bcc0de436d86da0bd438a88808f8b2084435474b8e320c042ee909706421cac0be90dc861f10340958025061e256233dc7d7215119c666885b71b1e214c42183c117521f1450546338cbe1f222f7c1070641105e2dd85bf19710dd62dd85bf14190b66304868a837f057c0c582d9091217920dec47907ee23240de8845028621ec0df8382830b0c0437c8731212e0c84359888b030a1cea149c3f71192096643e862c8137247412c891f06ea105c0af8143013624fc45988d119aa2894338851501de0a4a1bac417013609643198374882f17bc49f82590cfa263420b45ef8b82250c04d893f04b215cc33d85ef0286057c1ba88b311a2247c512867110a6210c41c834f175519c666a897b19290dd60af8143127e0c04190872b01d21c5c468891f19aa145429a8845107e21ec4288375130d17be33d89908bbb0c044db459197622cec1a78a18895b06440c980490221026e12c891f0bba24fc04d891d0b2217bc3a38ca519ca22e42568c8c8bdf250c2b987471142334451b8ce5100e2f4a2c8c74f0e8e16442f7894d186a11e42568c2f0ae619c442780ef13c5177612c891f0e961d1c68785dd06021d1c49f82590c66268c190857301d232946688ce5117211e442745dd8602057c4db409b84b2026c48e815f12ea169c37d873113b21c6429285dd0dee1674187899293b3169c0af82590bca139c2ce86e70e5619ec2be49c98a4e081a4e0c2110c7526ee29386f6936f222c84b46338e620c0484b8321111618cc0c2866e93471cac38c857c9327126c00e811112f926464ba872b0dd2222c4ac83830c7607942348250809b25f40268194882f25d44ac888b003600a420b863a931b1ba439543b787060edc1bf437599aa3254674847906e9261e64b897b19ad25fe273849a92cf0fc4850409b82be169c04d859a9063077c4b345338c1e18ea256c51507e213d423c8533095a20c4422497d812a06524bdc51520a525e6109863e92ef19fc31b49758de618544ac497389ce17924b8c30d06f909b60f7826d016d1c2603b802112b11c1638187090e0a2f224b7c129068125b603b807907010c36186830f005525ae03b80750329259e162827691d7084c31d48e394460d3c5dd42598b62259c28f825902be167427385e50ada238c4b3851f0b62057c2ce825909ce17942b688ea92d30f5c24d496792ce25a4471896712d223ae3a388ea92d315b42f04967a13224fc46885c112d2238c2b685790a1e33bc6728ca519a2323423c85b712cd25a649f87470e8a33546768c9508f2250c5de856d197a28942e3811b025a3e1a4b3c4f52079259638f82310c1e19cc32e49638cba25862768434927f1bec356881a90ef19dc3e4409b8b4e21dc49f809a91eb0f4c1d088f492bf33dc3338c8892bb0124048495b8306151a4acc38306fe0b3c13b49578c2a080c31c49558e3a1bda4a9c04f0a8d254637c8731060e1c6c37b47878a260fd43d2878710d5253e11b824c929b335c3a78c42926b0fdc1fa8c6890371cc482b4689846224d22c5c74715b62ab4571851505ea1c3c304881b110221ec429858b0d11252e07689c0837f095c0df48a991523a9a4a3c0f10db611ea4a1c30707a60e8438d88c5068524c6498886a92831c6c1a146478c161adc323493f8b4a12240af88770b321bd4211837e927b0c1c49dc71f068d23d646288f492730fd429d48778b4e21da24fc1430b31)) (q (ReplayFast.packedGroup 6 0x3ad42ca8ea089f30f7427284990942128c34284f90faa216c41d45639d661904159814d0c6634d469992dd09aa134c75c8eb509fe3a8c3af8ead11123a7c2b2856312450536000800d029913fe275864b1d6e18cc27f80b68bf301cc26892dc8ac7109421586330ca619042b1832716de449c3b38063005a04a4070897a89ff196475382b30c820b443648ea900e2075c458889d0fa620f427f906f1d6613442c98eb089ff13ac21f842b0bca17a42fc8eb309a213fc75884a310f12dae0d38e9f16d3159458f45638256158c06f82fa96cf0ce4093482583ae0b0423082491d4a0a0411189d70c820c9c1d38eb10d0e2094759905d004e049a587c5490aca3ad428684db0e8606ac5c04aaba12e42e4027810c95073c8479382811e55293e5b58c1d07122f22523cbc318a20e2460c49f993f22df41ca8be093f30e3c1c68b6693c72dac1c7838d16d1274e2ac85510ded2096065882491ef252c47b89e28d9b1b3412a494b9296274a468c8d113f1282e3da8a0a8acf159c37b49f588de3cd2254c9f51e7a12a475949f5895612947584815818a20544e2c4a5161d270e16092dc884f0af421347c795561f1a4cdc99b150603bc523494b938627123dac7b51296293a4b5c0e302c123c61c789f491572ea460283891871221e6048baf071230fa441c883110e38cc0998e428f23041c3c847658eca0c6a453c23104a51e462d8896a8c671e44319480d8d5e20321adc35b114e0d6c1af88f086b70d6c1ae88aa97ab02c41d78bd48c67263c0598023003e005c0108633102615cc21e4bdb888e111479a462f86e618bc14148a5914a38ca312cea50c4a3aba3aac0b3016201ec03c875497b3151420d4bd592da05241414bcf8bea41b21b9c07900ee0dca5e6c029004e0c4231bc6ad0c6d2f2e013852b02c2062a244c4890bb2165a009c07900f6004a548c6fb15212bc62f6819f038502e684880b8951308c43414a4d8cc228b2513caf10c4d239e54480ef14990dd61ba88e7144d1fbe06587ee977f16bc582418f8dfa063a2c9c55512450f8e1f1859309412eee06c802a976b1bf41a389d908a604a25d8c01b18212a0610686af0c7129ae535802a89df13bc5404bab834206640d28f5a974b06840cc8e4297471ce40c94b9b8dfa1cbc2d1873a972f16842d681628083010404a4b95809602525c2d0a10a2642ba5bfc39505f20dba5bac4ef250118fe356863e96e316c42a349778d4e25da5b7c2bf04492dae62b8be3072a2dfa5b2c98b04ee2884052821a88f3096c5f6847917dd2d8e168827c96bf137c21d41738462093a0b8c3f30c4d05b60b9817102da3b520b9cecd02e63e525a1c23f16851386788816f1e3900be01784e096bb008c20c4b5b8e8a28da5aac7451535195e0f58272838b195c0e248d7a22e235a4b4c4dd12d12d0600c8b40968f009c00c86a90d4e10625a2c2f906e1221e09e81ad1106221a5a1c33907951fbe15b87ee85bb075414082dc95873aac7528ac31d512d06013841896770ac41724b2d9fda1a1c7fd4b2b8d562202592c68123152c7e06e81289637010c0884b1989ca0f7421e466b8c8620a43e988750cd52c5e8c5824c962b12440c54177874605dc94f83c49127030c4498062961f134427c4b0d842226364c69096960f041c85c4b058e5a1aa46064af984220e4a574c4970b2d2b8e43b867d10de412c1274a178196134c873485780a6285a2c6c8570b192b8606584f895bb015492c4adb8ca207ca01fc4a5007d2b3e19789d6958b01e416680b683db09e413981ed0d39076e353867f03b52afe355867f0c22083431c4abd8186018a55bc68110dd2ad63b68060955b144c2a54aab865a0cac7b54aa781260ab2258c2b70961085e3588216906b1abc41a4aa388b214c2533c5a114cd08163578204898f035409440af84ba02ba262c4c70e721312550c32b11bd2a7e3e7876d00be001411145cb80de172a548c6af0f712a3e10490968f5718dc4ab840a8a6b145407685350f5642f2540c2cb016d23ae18583090c1e109420588eb130d29ce03b807b0b3929ae4c389a291f322ec496835911f118562d3861481070a1404147078de61b941a246358b4e18d2381c7030e0d044e0e3811293870e344e14a0d8bb2180a30ac085016d081630a82050c7125fe02881108c6b18d44bf802a93f3283463149bb8e4226ea10cc21913f1299e2eb83ba94af47444884a498a42151a3d0c71d0f41285e03d8a168f6714943d94a1994321cea522c2c504e5277e5b9835713bd288e0ef827a94430c041904a1998a6064a50bc3d70055283e05a8272940b0b3c13e49c982520d1a3a5c6fb140a1bec4d189c88e0f1c1c3a5497392e61672506cc2907122f52502c2ff0f6527fe52b834092ff169c296815d13fe25fc2ce49ff8b4e21442cc849b02ba42124fcc207132227e24bdc71f130e1bda468c8d112f527e607e832093eb0e345ae49dd87aa26424ecc347136f038437b49a38e421e824c9c0fd0055264618183050055261e184830b005525ee5f48395170925d60838324929b1c84294830b0ded24fe1c6838f16c522e61c688b891ef0e244ee437586ea28642e38a0e91cf28842db8a1691c71c8c37b48dd97b60e545bb48d1871e0e345b748b997fe171c60048538e36214a440c5ad1819036606c80db0ded219e355872d0e75) (q (ReplayFast.packedGroup 6 0x14261208eb682af3aa40ab8eac808f13b416580b70c66011a1d5c6331d6d07f616591c683ab0ec406283c31d46067c88e81d4818f33640fe8eb70756092c75583dd1d6201cc75984d1007e3a8c0638ae11152270a0feccd907ba0f5475783ab1d66131425481fc875717d482c40c9866623845b740c5818a03241d544f989b6135c75c8eb107ba233a258d2731d45126e160865288c3115c1d34399888e0e62061c0c701860eae751803f1c3d0e662698adc871700cc752434b8b52151a16fc4db09aa136475a8eb31d62115c2c942bf89b608fc75582b7018e0ef45388802856b18cc05b8423055e0b4c1648ea91d4e3aac03881d7178a088c061882d0fa6126c40b84470faa3acc34384f91d610a6e16084cf09d6137c27286c51d6a3acc7588447018a17e42e184fc84c700945b3421f89da10f210ec633055e43c20fdc2b1057a3aac75c84e325590756062814115e1034e019864d09e213b40f980d31d5e1a1422188b50ece45dc40c82631d521a6c75884a909a20f4424040d385aa1b52068c4611d6d011e1258eb680170cb40e982bf04421f3c8d3908d1be6002c08e403f81a600fc11f8eaa807f011c069803f1242087475681d5076603420eaceb7056a3abc26784eb09be139475a8eb31d62131425481ab088201cc4a4874081a3034c11d8ea5043a3ab415a80471d6e18cc05b8ac5045a3aa4068828103aa3a8416f838b053500fe74f80d3043a3ab411f8eab065a00fa069c0471d6e3a9c10f892108be2aec03580451d5200740168ea50c4a075c40789610c82156c4588e9f0f961f040fd82811d560cbc069421f92423ae475780471d6e3a9c32187571d4a189410f8829087e11043e98eb310ea137c30086690a121c94460421f9d4a1894335404792b211840238eb9119e00740354047808e3ab41258eab0656087c01f8e9e843f11841248ea5008e3ab455091a70fd6092c75583b309623acc26f87cf10b22c3c2b0421d84863adc31982d3016e137c75984e51d62248422f8eaf098a11bc0fec44118d5011e23080470439034e08b8921048a092c7578eb70a6618940698ead05920f0c8a18eb3047e110422f8b8b127a0eaa069c921048a092c75b86251d5e045c1c3845f01a601ac2a4801d047e248c82d8341098a12a45cc40d3848a3a94069879d047e43f446f8ea6824310fc222843707aa3aba01fc1a7056a0ecc01f8e1f018604e4538915e807f069c22f8ba9124201140358eb51d5e3a9400b801d007e204410f403f88be454c8d3881d01a6237c2a48ea71246416c1218eb11d663adc1e8803e81a7069c02b80d302421fa47508137027203340058003001e3a8c70f8ba91242117c75a80451d4a07f4408834b0f86469c46f8ea7048608fc75b8eab0c4a0ad40fd82811d522b1426784df11d2032c75941fd8272387c035801d003601147528077034e045c1c38d351a66087c755823f04963a9c1a08eb7057e18940fe831306b20e741cc874306d23ae48628311101e258429282fa843f0b6c15a83b3073a1d0c75c84ed101e233c05b822f049d08762118ea904923a941258eab0572074c10e859504421f2c8c682630d0a1f3c42c8c091d721a1c75883a7124619dc6008921124642642c38549074e190443c855b0a3a3a7c6028ea10d923ad40d485850bd2173a023c95909ca137c27584cf08c2302475c89690582092475281d3043a016475880731d6a3acc16d80cb008e3abc237859504421f2c3e991a724f220f46f9821f0b7a41e2604c2d7119e13b401180b6978b18cc3218bc51d7116561938ea7065e3a7c093801922f1033e1668ea900e20b1c75582d51d72015c15780b5019613543c491dd102e441436086c50d0e1d0c7588eb50bce161c2ca8ea1019e0dac0ad4a659d7213540658641055e02d42a4842b14ca3a7c02b81a7044e3a9c1668ea90bc6216c362874317fd089e0d38057066621c46f98297234e003c1134871801600344384a6588622992603c07103ae20b2602c22721a6034a600ceb909b62ffe2aa8eb497ef3a7c19c8eac936f037c4db4bef83aa0ae41114beb824e3a7a5f4c2d300ee2d325f1c13902412f86269906897bf115c7594bc989aa3aca5e1c32706723a7c09b89ca8f4f1e9c0e14baf80e20aec6f944ff8d9e08f43428ac289df028405684d109a613547588eb51d7201ec58c84ef09fe3aaa5d4c5f708be10142aa88770b052b860cd819915c12e066f98b69833e066c0cc8eb515c33a7c5b48ea09387092475248a9880a190432888a892f70acc4ac496984963aaa4acc2431d4d22d6062806285c30a04170483b87662cea3a6c0711169137603880731d523ac426e8422896712cc4b446c98b2a426224dc09d0c8622c43e988170d921a1c24d8eb08d9318cc3ea84d509b63acc75a86c903ae3aa416792c88d93190c15982230fa6469c43a87eb0cda1d3417242798c860acc1bb807100de00347548ea117f2088c1bd82cf04fe1f4c13c88170d0a1b021bbc2b300b2227447490e503a2075c42d827f1d521b041f4898b0d0a0ddc4ac46538c8605344e1449b815a126c27cc4e50c860acc2118ea903ae22c45fc87d3224e0a0440b87671d4a1b04342887909663abc0a28de91c3d126e32180ad05663acc27283dd09f2194c75684231d5222c43e9883d102e2b8436084a30d0a126a329c1ab0346) (ReplayFast.packedGroup 6 0x423407381350961039e0618641014a3a7c0308d351a662a7c753813b0cb2038c75c8ea109b6172a070c0d11d66009c0028435003e03840fe8c0081a3009c002843517fe03140138005086e190421a85290a92029474f8061019a34d469981a909a60a5c03788711d423a9c071813a800b0474846876d08be387c0028ea702a23aac228845d01a23aba055c0a5004a34d469984d509a63ae475a81c101560c2c36483e301cd054600f8d351a66038416390f10a3a0544759400588be387c08e908d0eda1e7487e843f00c205640028eab01420382002c43f00c200140314159957a00160028220823b10fc0528e9f004e34d469981591d5a047404e80ad0352066c0d08eb51d463a8401f80e301ca387c0da8ea70aaa10f40f382fb1d663ae422c82b51d6d079e0308027087a190411287d3107a13f42f485e4836b0b4c3df411d814a3a7c066811d08be04e470f4159887e029474f8061019a009c0d387e9023a152421e864108be387c09a815908ae3a8c7578eb309de00d406281991d4e2b7411889088333053444d40e1814a3a7c02b8061019a009c3df82c705920b147538ead1d52069c03880e11be603147598457086a10dc2a486410fd2434c3f6415189a23ae4758865901561b3a092c0a5065a3a7a070d153234e048c4d787ec81bf13ac2728eb50b123ac2068c1451d6d029603080cd004e34d469980dd01be0384750806f014a06640688eb905960b5c16882d51d563ab47548ea701860dac02c8125043a3ad40f38eb108e6135c87f412581a2049475c40d1814a034475582c5058e3aa475381b50f96054432088b082a302940688eab058e3a9c02c819901ba3a840378061036a05448ee80c51d660b2475682c51d520dac06f8385016a009c21e84370abe116475a8eb70e86190c60e41b581ba3a8405280d11d560b2475682c51d520dac1638ea703ae066405a8061019a009c8c6910504d2056c34286870b0e128475840d181a23a9c05280b5004e08bc2ad843c81a3030c0cc80a5016a0374750806f00c2009c0da8eb509b607a470f821f0c82190c0688436843f030c3a68ea9059e1de475641e983320374750806f00c2029405a81e9087e1e6a0f4d2dd15ba126c32080351d6e07cc75741b585be01640618199014a0374750806f01c2037c030802711d21d8c87e81b51d5a07a470f803f05323a8a0f4c19901ba3a840378061014a02d40138565087a10d4320843f25b906d606180b5059e09e47548eb7104a06d20ccc0a5016a037475080e101be009c00f80ad034a06640d18eb51d463ab43af803f1d7206d670f8d351a660ad42b28eb7211210f2052c01f014a02da092cd331a6a037c07082fa814b049475381e904c63aa40eb84cf00b20374750806f01c2018427584e509da3ad42cf8eb11d7206942c4868711d21e2444e80a521fa06d432189d7043e3adc198867d167a0d4466f41e9818a07a2131c0dd1d4209ac0d2826284d7139406e8ea100de018426781251d4e01645dc90cb09da03340128eb1014a09f41b4847304c5029675884cf00de018402c8789036a1a14052821f0b12098e2758eb4843f133c0138019090a120c1e884a31d5e114420c41e7843e079c2b3421d8aca087a0fdc0c5016e07a626f8eb282a3037c06e84db09b23ad4758855f1631049606e8ea102a20ce475680df01c234d4699833f0dee04940138655043e2c6421e8eb91d6213ac75a859f0b124b7a0a8c0e101be009469a8d33046e04ee32a865b0ded02ae01380250382196434b830b03d1018600f82af00c21654758406183f602ac04f80cd02760c9c18581511d5a0ce40308e9f043a3ae415e82b71d523aac28d8ea5047e387c09c8033155e047210ec0270cb2087c2948be901cd0546185815103f6009c69a8d3305860aec75c8ea90cb21a640f4c9a3043d01861b4813b064e07ec05580cd06723a7c0308e1f007e3a8c09b811d0f2e44140f484ed09d63ae475a82bd08e63aa41bd8ea083d30abc3df4061827607ec19c830b004e007c0308eb303d2137c754837b17be039c294843480c302ac09d81fb06723a7c19380cd02720474846876d144211d4157801f00c22d3475c406182a207ec00c80250d6a0af415b80a51d523aac135806104360e2a09dc47502a207ec15780270032007c0128d351a6608dc0e086170276194432d8eb9014a1a9435486ab1d6e0adc1398eab061a43c411c823f0dee3acc7528e1f209a111c0198815083a3aba0a8c1fb055e033400f82631d720b0c15e82b71d5a3aa4755858f118a0dec1b482911d423a94120823f1d6e02dc70f821d00663acc22388b50ece13ac272815105733ad42398eb084c713b40fd82af242d07ee00f82af016e3a9c16084ed1d7107a60fd82b91d4d079e27486970b9107460e88d351a66079c0f489d283a300a421e8b19043e10e42758eb11d7201cc0e88ea708ba079475482bd03ba3a9475a80c51d6e117c70f8033073206a40d58e9f04c63ab20e8c07309d63ad421f80c503a20164160845d1d6e0a6c70f803f1d46067c5f0429b8c860b0411187d3107a205c14d42a388b23102010c02517d61904010822b1d4d008615180210ac201c40398ea91d620b142cac4e5016d158616084d5018a074444e42a3804206a40d38eb51d5a13ac151451d89aa136475991571d6101860628061088e))))) (q (q (q (ReplayFast.packedGroup 6 0x18cc0058e1f00de027675382c721e20474759406f808e3ae4319800b00b24a7c05b8ea9000622c489387670016387c090800b1c3e018c01a8eaf07aa114421b4059858218cc0058e1f016a016487884eb09ca3acc75a8eb1088e17e414d81a50356075c7508ead1d520dec28d81d31d49016600580d0808f18cc2e8403f80560f541ee8eaf1d6211044e2400b80163adc319803f1d4601bc7558245047e3a947538047013e02740628eb303fa3ae432188290f9e481426f90f108b60b242868ead06560ed41ce87430bea3ad2023c06f1d5608fc75380590582011a02cc06f1d560164023c0471d7101660058eb70c6601bc75580af016e133c11f8ea700b20914752803f1d46190c41491a7170201cc2728eb0815f01bc755823f1d4e002c75b803f1d460abc16582c9058a3ae47568ea90c86067416f874c80df002c75b8633007e3a8c061806f1d66137c22d80b7055e02bc75c81a104763a9c02c8643077a05a4063915d1d6a1fac3b184db234e06cc47441a180163adc0578eb90c6601bc75984df016e0abc06182db007e3a8c75281a11d4e2b14169822f07963aa415283bd02d201c4140800911b2439435c8ac08343002c75b82af018600fc751864303a6088c5fc91a705021fac7548299059e3ab2057c00b1d6e18cc0378eb309be02dc06182db007e3a8c00082d505a20b5c7538ea91d5a0ee40d08ea515860b7405781c1864e06d61998bea834301bc6f48eb280df00fc751806f1d4e0ef40ac8e9f033604dc061803f1d4606840e187b70f76454c3b18b3b05320b9c8ae8ea91d5a09fc75c81e520a20fa45e18ea0834300fc75185ed03423ad2037c00100de029e9708e9e80df00fc751819b05660164061806f08be0bf426884d31d62164c75a406f80e63ac40378ea100e23aa4053803f1d46066c15980c308be248c1d385490c8221c41138327036e3ab20d0c45f018d002e01f8ea302b23a7c0058eb3018a092c12182491d563a9c752897b077a0cbc53488b6801725a432f80111d7211c40ac8e9f007e3a8c09b8bcf1d6a136c1248ea50336015c061897b04863a9c19788b70016469c75684dd1be505a601f8b691d45056600092e082a33aac06184ed09ca3ae4758815103ba079475284551d5105462728eb100e613ac75a84ed1d72133c0618001046e04940918e1f007e3a8c15f83bd1d3e1fbc5a1892a8247111c0914125835206ac5fb412380aa01cc15b84cf0e822b74237802d07aa421208ec0f71d6a031469a8d3304723a94019811d09ca3ac41208eb7088e018c40a87671d5e44f41ea8451087215242ad85510ab23a7c85f81a9046e0c9c5f1411da55a09041d540f7921603dc2aa8eaf163200d440a8eb081ef10fc2238eb70ca21012073c4f10566030c02a86410bf2053475888610ac6135475b864b1d710396308863c8193192c0f988cf0d9e1a0c1f086a70c79004675b846d01ca004475b40a180a60f54015401189c614342858eab018617d43008eb51d4602840cf83bd01ce3a9c02c80110c82032416b82d11d5a3aa4195889f175d032636780c9016d039e75580c305aa193456284fe8023030c60380111d51039675b864b1d6e138c07b846d0a1614340fe80c9802607342bb86828007387c0618eab058e3a9c1658eb90c860b1475488b10f9e216490282c91d5a000c02dc0010252049c2a48565064e3ad43a1880b051a05a41b485870155000e74f80c31d560b1c75382cb1d72190c1628ea91162449c3b387cf211a0b2475680c51d66027409c80c900b615240018065087e111446a8eae81a3387c0608ea301863aac0628eb301a20bb48a140d1818a3acc31990f08157431475040a5958a3aa43b787630ece208c02a8633016e4ab416a82d31d563ae475680c309b206348ae8391084d028622c84f880c3133c2fa8396800b0b5416b8ea711123ab2000c005000204947564001814a3a7c02b80a11a6634d400080ab1d4e034475081a100c201bc07288e910b6477488286591d7208bc32d86550c82001419380cd004e006400f8025075e0da418687ad027614b40ad86c101be1a1484c85e70571039600080ab1d4e08bc00f81fa81a3038c072813a8157029474f832f0009028600280a51d3e02841968eac8143028470f84cf004e007c05b82d718023ae482d8bc88143029474f81390156028405684cf000219040528e9f00c203340139223087e10d42a4811f211a2a7c753865905be3ae2055c4cf000a029474f80e71d66134475880ab01a1039e01384cf019a02b40528e9f0ece44f408f85490b71038675684231d51000601380e1086e2f7c01380e1087a2ffc062802701c210dc0528e9f0352134c000845f1c3d000601380e1086e10fc21e8549014a3a7c03080cd01ce047c20a908d00022ad2073c0a502723a7a070c005064e029474f8025016a08dc068c32f1d4d00160528e9f00ae01840668027000a133c27584e509be3ad47588eb3035201cc0628789052e20f42a480d1087210fc22889c51d5d034600284eb1d6a029474f84cf0352137c75980c5019a01842728eb100e60a5c02b8789107a23a442d90fd09da3ae400c8641085201ac70f80d11d6e19441128ea681a3111c27e85bf0d89001600c800501a201ac70f40d181c23aac0688eb3004e001421a85290a9210dc0528e9f019a155475a81a90246) (ReplayFast.packedGroup 6 0x108c05b8ead05a23ae402c864114ca053421f892280b301cc75884e500123a9c0f989830c863ada007c05b1d5201e40088eb3000601640078437084602dc21a8ead05a22992007c059234e001400180091d4e030c27684e51d723ac4039800f0872190403083771d59003e0058e1f00aa000c061800500123a9c15984e51d6201cc8ee910509d63ad42e287e705ca0ec405a805b1d52152402f8ead075a332c193836906f60884750800f01be056a02fc00300123a9c15980c30016387c02a800509ca3ac4039878910ba13ac75a85c50fce13b475c82e507621d0c14c85d31d4617a40e7405b80223acc002800300123a9c159800b1c3e030c02a807103ae1d342f18df30c8247d442d916f007e3abc1ea8059074e203c21b8eb11d7202d434387ef04d21b0c1d8838d0c623ab202cc00b1c3e0044759916f007e1144757403f806a110c45a4011800a000c0048ea70566002c70f80c300aa137c01f80110c6602dc1688ea900e201646f9874d22de19040a290631d5d016601f84df002218cc05b82d71d5a06ac0d18eb516d63a8201fc4df0016387c00180091d4e030c22b805900b6108c75480630c82418c7578035007e209c8b791a700be00844eb403f88ae137c0318641086e0f3c01f8eb11d72016402d84231d521a1c00291690901018e01f8eb11d72137c22b805900b6108c754868700123a9c0eb800500060acc00088b10f96463493c826906d2142c25184830b0e053c0554059807e3ac403984df000a000c0048ea70566030c02c874d00c2038202cc00300123a9c15980c3007e3ac4039800b1c3e01540028eb9031a1f9c22b864120c62d7c75780350ab643ac74f813500b23a8a030c0050006002475382b3018600040e0889a80b73ab40d5819d1d6a41bc751403f88c2190422b800900063ae401f8ead000a3a9c15980c312461524113809c807f0f7426f80050016387c00180091d4e030c21182b51d523adc22c82a3074e1904603855b0b263a7c0d48eb4800b056474f84cf0006002c70f82df1d7200fc75a84d309ae3acc758845722ae0014258403f92161554757803f00c23aca01fc00b1c3e00d4056800300123a9c2688443116a3ac43b380e716310086193800102322faa004c0091d6600841698ead059a3aa415780b50006002c70f803f15b63abc01a844300dd00fe01f80210006002475982cd1d52030c0058e1f1d6e111c02d822f1d4a0e9c050403f80420b5475c800300123acc26a82cd1d5201c41698ead055e02c4061800b1c3e000421f805b1d4a077422e8eb7007e3ad407b8641085608d40958e9f034e033a01fc00b1c3e015400081ab073221840168837007d0026010800300120b3475482d31d5a002c70f80c308b2113c75b8eaf028a1dbc3b1883a80b700cc031876f0ec6016a004c021059a3aa416a8eb90006030c0058e1f013e3adc0528ea50012016c34286870fd63ac48b784b3028a3aba052c021013e3adc050822f074d02860ee80030016387c01082af016a02c40008eb1014a05140508eae813f00841668ea905a63ab416a8eb9000619441d38eb101860b6c343823d07662b0a037c0c30016387c11e80631d4a1dbc1d9828105c500860108eb309be02dc01186331d6e194422c81d880b30adc8cd91428043000c16d80591d6e18cc05b81510016387c75b80030186000432c84eb09ca10cc75c8eb51d6208c4115812b0042048a02dc2b105c10166001800b1c3e000432880f71d6a134c02c8eb903a20adc11b8327024a11741d38eb100e6458405340598006002c70f823d01a63a92010c1a91d3d000e02c8eb31d5600840018eb7048e09047528ea700b61d9c8938bef10523aa475c84ed253d016e0058e1f018a00049108139014d0166755802100063adc0058e1f0022137c22c8eb9253e143475482bd04823a9c0eb824704463a9489380330ece0fe43008ea2804301640018eb70c82008475984df08ae2a8c8318b5f0a1a0e9c2658571117d00860058e1f00063adc1238ea5006600847538641018a016c27584e509da3ad47588eb9058211740378eaf07aa10e42ad8e9f035206e204ec55b1d3d01be221881480b7002c70f80031d6e091c752803300423a9c32081f31d5e110c45a8767224e2a8475682c908ba011a02cc0031d6e091c75280211d4e1904192805b05da0bbc02c8eb300de07cc02380b71d5e19fc03d84a9098a236c4a281f511e501be062800b1c3e015426784eb09ca13b475a8eb11d7201cc16081d51d5a12bc8d38aa080b7000c0108ea700de02d402c8eb3018a002c70f84eb09da3ad475c82c100b605640dc8e9e80df01bc75987390016387c0018eb7048e3a9401980211d4e19040f9929f1d5e0aac22182f1116a0b240ab406f80063adc22c88c680b7067c75185fd039d011e02380b680b3190475b84df21e21164023c023086d008628480038016387c31980030c82027400186330c86174475c4003808e3ae4319800b1c3e008475382c100b24a7c05b8ea900060b2403888b11d5a1f3c8d3920510b201bc02d8e9f034e0ccc16f819880df002c70f84451d5e242c16f84af1d69008603780471d7218cc95684cf058e18cc00090f1085e10cc2148eb3013e00b484282330041027e0058e1f058e18cc8788eb3088e031445a876f0ee221cc41e866d09fa1c942f4858280df)) (q (ReplayFast.packedGroup 6 0x1fa154c6fb0e5a18444a6420790da0aa20adc2070c26056a22dc99913ee02044d544598c42253222bc87d0c55115600c809483db07b43504451868e113e17f812901aa0c8220fc109083d10ae58f8190884f0c1c1d08855126d0d7e1af89e106ba2c721afc35f17c9107e080802a882b10a405b440f8bb2165c11d890509261254497440b87421a22187c21f139103c628980f10ec9048e5108301212e080410783d10dfe1cc4073840b061e048c30b810107f1102e0738954880f149c187417786e605da1fcc301212e083c4458a2107c7035c08643d186022a3a1dec1e90b76171c63943bb85de2c5c44843978b560e5a15cc4bd191503de15c8b73057203dc5eb42b985720e244788b9084e3249c0b180dd04e10ee612d868c86ab0d544ef8c2c826704e40998e3c876b04d409c8145828a22b425284ab1c5106568628194876743140c943ab80d609421ced0d104a10c8e5448254824b0494191439987ee27921cbc6b10cdd0e463b4888c87171ac460643858b662c12155c2ef04120e12047c6b1011e0aaa1c2c2c3234a09521bdc0990d7a012c072400d8d52124400686a10c2e154a1bbc19b15d200aa1b7c5a50d521ee21b5c10313250d561aa89f106a62e3a1aac35506be271a1b4c9b7025105160a28e2686b7394c0a08f5c86a304e409b8e66868b0f0c1a0433f8d5216ac33741d387ea181c0e9433d8d4e1cea19cc5a306790cce2eb87928657023c35882ac8653041c5b8830d8dea0c8217ec5130e22181c1fa8a2685f724c431642e78c0e02aa172cfa1065e3d32171c1b320710b864af8d08810f134425384f70efa021a0d4d04d0a8d066e296852b005504d63ee81351d8212ac7c240638d62018a08bc11703362eac0d48f988023184400842df974a395c0cd8e4085bb06a450b42d7827204cc71a42d59e0204fc72442d180f220ba151c37912d50a66151829914dd0b3e2dd85b718e90b360218bba858b125416242cb813a267c07889bc85430a8466742c58b4217642cd412786420c1409340318eda00c2161c209064906ce0d98d0e81570fdc49880aa8583132423584c28023083400841718cc6181c0b842bf8a3216dc42f42bd8c3e07ba15dc1cd0a710ae64788bf2856b005c5ae42b18f6a282c54580eb166d0abe0a585150b1a2d12151ca5105330a6453a839514a501ce03989fd01e226d214dc29b11ce03b40758b34853728244d080f1137d01be0378a3485330e341c48a62852f15c42e0428d92d642ac0b042818cfa2a0213cc2410b1e0a92138cb410a8d09b629d875d033909ae2ab8067077509a64fc8a4684c71bcc37486ef0dea07ac2c78b630cb909860b0859c83ab14642e3854a82b305640ea40af861602ba121c48d1795077637081dc83a31ac40e840df8e5a037a11fc5af04d908ee2d08488846b18444bb42338e5a2caa115c5a304c1034e0c380d2844f05f406e42258d4e29ea111c67d1619088639684ed0e5e4264940807e843f0c2c4ec421d803214020fec72f0f6507ee1ad88f883e70f5452441e998e231e42df8c7683cf1a7455c86a283cb013c85b40bd817a2aca0eec6e50de61bac06841d98b561ab428384070985075e3e2904683ab026c358881a83a707342ff40ad8cfe02b20e8c4070cfe20ca0a6c67f0299073e856854e839b1c4c42241c387ee144c076875283831abc1778932837303c40ba41b58c521e040ce41b39a061adc68441ab8c2a125405b41a78d461a7416886d2834701445ec41a1979a05520cec2f70635066633e886e831b09340b4c2d3046d056e17f874a82b31aa440d40e58d4e03920abc76118de0fcc64741518e4a24720a7c57312390536203863e828b3a342538e8a826b1f747bf413182aa10d2092c01b004a0432091c10301fa09c2090c05107b1047633b886e8233266c08c80ed01e226e208cca0301d62cba07bc389072a30ba073c0db10fd0386345875106dd037e3558c0c81bb035c0b140d38092024a068c1550871033e49f8b78818f1aac1784005800a031c333866519e5031e3848cfa818b19e412a40c3805209cc13d82d1083d02be1d0893701ba0d12056c7ab12ae0994205897881570fdc31340a7881e2332052c393009e42e2050c2090725027e013801d0215027604e80ed01de292a04eca8701d62cca039c07114fe03ac594407181da03bc521406f953203ac5ab40638a0e1332030c0611e0e04fc7274061826604e471d405f8b6e334202dccd5082e339202cc0591eb604e47324059828204dc72840559f1a3a6c0988f46807f185c3088682806b21bc4a0802184820f12008c6af0c79003e12d8b7e801b1244420400b805641341ff8b708013252c47b838f072a2752002c4f30652322a001c6cb0da613a435140018002001400184eb1d6a06a40534003800a002475380030016387c0ac8e9f034e06a40cd8ead1d6a3a8c2118ea9001a00843ad847e801b0024753800502b23a7c0d38ead08463aa40068767224e2b3a006c00d00223acc0058e1f0006030c01f92231d5e10fc912400d800a156c74f81a917fd00160088eb3000a000c0048ea70566002c70f80c30002016c754800f1d5e00d4221803f15ba1d9c039800d224e3ac411084e5064e108c0da8eac801f016c754807900223acc002800300123a9c159800b1c3e030c02a83d5001e37cc0398eb109ca) (q (ReplayFast.packedGroup 6 0x248c02f88af0cdd05de10080bf063a08e411783cd078a234c1d7844f044d02fe13b827b016a05da043c03b01ba18041e683c7059218bc878403b8b7a049406e85a9061a0ba42dc85bf042215dc2d485e90dfe248c26286b30f7219bc5cd8a231186244c48b88fd121e2454170803b088202fc23c80868b7f037430083cd04720b3c5af45bd824a037410885a90aee0c3418e810102121bfc3418201048e04c22ddca15143e171c51c45b9950a479a2cdc683047a0b3a06ec0dd0b051186491805e8263248c230813085d30ba409240dd81ba0492284c509191113d637485430641107e4c8841e877b13d44fd430d861a151a0efc5a90e75049637f83bd0e5a04940ef9097064a1ba4379804308e1145617783cc89a30e8c4c5927f0d49049628a83bd0b36077c1c9812509a209540c680e50d05077e1de820f041214542cd8923087210ec2b581dd004e02d4352810d03be0f122dbc6ab112114561de82ef0a2a049484b8925064a1bcc52286df003a16522cdc8770b01165649189610d4914562c08247041e21dc39586e90a2914e65c48c6d17da213c6368c670b8e31921f7c22f016e2f9c1e2418d90ee06321b3c9230c961a9216fc86f10ee15620ddc56b0d4905163428923087615ac1b386a5099e1fec3fc87fd0ffe0fa493c913d0f6e1db42a88539028a0fbc16f80bb090206ec0b78e588007000c34f405180a2106a2c9c6590ad50a4e4f589e713ca0a4c4f4458d9fa23ecc77687db1d210d6e84b83030319030606087a6865b2cb419685df0d0e3d921a8c35106b515ce5088a1b0b8e28ca2b3c9cd076a2e721f1d0b9014a0f8c49b4565804e00740864451885e02da1e8c5fb06da1aca1dec3d10b010a461488830859f0bfc38f84508263193c0aa9085026107a61de81e9059e31f228ac5150641156612981690789145e73b82851cd10f4643b85170afa0f441fc85590c020f1c1e6824705da0e4c1d745598ab246942ac8729044621dc2b08563803a10e20c6c18d0789158637f810d0dbe0c1406d8621048e1bdc2afca57078915662ac857d07a2088c37f8321064a1bbc123820f079a02442fe873b0d66248c262455990ee1c522a9c05100a60c922a8c7bd0aa2110c2238eec8aa33be42228eea87df388471283ef1c45152e74b8e7b0d0e3a7229cce431cba0fbc72b405f80be1aca299d04520361a1c821452d999e338c2e38d0e8a53011403581090649136e8d28324896b1514053c3ff014d0e6e356828681bb15dc25a862f01ba12d4294879481bb0ba4111873106022494510888b041e080408085430a8a037426d8c0d0d660e6c246805f8122131202dc05f00b514a68fd852183960f3228eca370e8e289220fc41f064114662fe866e8a2f1cac37490970642083c28ac10d004e10e2286c0ed0a170fd449887a48a131f94646441789ea328a02dccbd19de171c02d405f882e017c02d450197ce179227fd0970642013c83944dd97ce143212cc3f504b217fa0d1c1a3004e043225ac86f0e360bfc1c9823d08a10e6e25a849d045508561cd821509a3134419243d185de0b0c1e8820909ba1b7a229d0b905fe1c6c27b886f01aa16420aec265130e114a08ac15d005500f601e811485971cbc43240a7814e0c8210cc3290f22100c10c409d8596027450344fd858e08da27cc5b11521029e37a80a682470dcc09141d58e1a075219fc72d067d08fe290823e83bf077c5b240c989da032227bc2ff1555071606081c489e719e447544e992da25c210cc2190955134602886de89970fb409583050641113e18090c90dfe13a2174c2c302120f4417784d109960ba42c7844e89df19cc29942638d5a18e20a8c15107a20544104872504c619e423e82c305de1374268820905860bbc26e867905d21b7c4c2858489bb0124021827904990ba617782c3041225d408484cb012609e2047c08f06560ba413e44d184121e342c784cb841201ac126426382a2082437f847d0586425c17784cb04c617cc06983cc849f0ba4127449b87ea0fcc4f9444f8412126c2f9415182a219cc57c860f138211f419890c90c5e01444ee434387ea0fcc5fa415189c61c7c17f823106860d1c23e8393074a08742278aab02a216b43bb84d1038e47c41b68602889f0bfc38f8231068e137422744d389a62e9a274c7b902ee08ec35944e38e8a28dc1ab8bd289bb1c942b4891c801f2b9c6758bbd19de003c60a44db883e06fc19240a78606107c053899089b31bd429185210c35135e177825489ab071c2d6811301ae064a265c6b10995134e6598cb715aa003c60144d18b5a071c4c283b905de009c00e86b3012a19bc86381928097012c14ec29d012913365268a2889971bfc10482ef07a22a3c13182a68993145c3308cfc89870bd45b644bda16a0f0465d44b3803607fc55344b193c6293a257c6cd04a502f601d80bc85470a8c08ac11506410ee6255820f04020ee2255d097064a040c4c843b986d6264419041258606049217cc2f90771081e10382a6894f1ac414344a59096153a250c4030606107a24dd18b04a912260a1807d032511be392846f0a99121617b80f084c31684130448387e2326a23fc749189d11ce117870e88e30364086404b8096013c0cb446f86ba2d6a236c25b02963ea2109c2ef1309080e1098203005511ae2e38b8488031004535446194ae) (ReplayFast.packedGroup 6 0xf143798be7001e2ecc4f783dd0aaa0184268850900aa17ac63d400f878a1bcc5f383dd09a2061448f878f07ea207c316844b10c621ac8408847001d04860c6858480a700ec2b6891c808f021c02380530076091c08bc585014f1c64395400f801e134c29d813f0e8e28da050c4831959014e025803b0b62041c19485ef0642154c053841907ae0bb4182829d0c2a0652027ccab07e23262023c04b0076021c4ba84ab0b0a21dc176842d008d012e02586ef212e04bc86a804b809602840258af900960e4c01d872105fe06ec0278053068e42e42dc83c507420a8c53383cd0ae21bfc11e8231000a15a427b812108b20cfc30084990572045c08fcb5b1469045e06483b50272326c0ab8e9080a700ec17f856909fd013e02581bb007615a439082ff072613fc11c83468097014c10480530376021c027804b06420c14181803b0ae208440df84310275012e0dd804f010e014c01d857104220804025813a809f021c027803b06420bb40298305037e033621680b6809f014c02781bb042204d40d181bb010e014c09283c3026a091c1768211009e0c745428239007615c42a483b1062613fc08680cd01ae051c09183a3000a176c15c90f101920d4408b811f0f3a4234400876d06c215441978e72828f021c02991fb024b091c17681bb0422013c5428239007615c41d8910d016e176c2b4810d004e033406b841b11da051c28d82b90a9243c4219800502d2032409c811f13661542029c03b024a0bbc02941258c5e0c94025835a80a7014c09241358ad200ea092c2ed064a25744929097060629140dd862f0de600ec2b883c7221a00dc53380b7086643c41d3842d024a203c11b86a5026a00ec0dd85710ba904be03f891514ae08e409741e990ee2472025c6ff03d2013c18e82010096192432a825283d30954328824c837700ec0dd839305fe1c8448e856d10de13fc2c841bb923a06ec01d87190e56091c29041bb807615b449283250dbe00740938877086d05a673d8e731cb6099c7434145a12e0944181823682771a0c2ac412797ce1e52092c55313b90406886812681bb28a41fa8a0681930324729404b8f42101c015403f895227d4799403b8076037401f804b0afa04044c285b3062e0b243bb81c706da180c12387c90809040618b898500a70e4c029404b8f2212d4194403f8076037401f804b04460402025c9850b5a071c192804b0225040601d80dd007e26140808393048e21ba080c03b020603f406e803f062e26142d68777038e1bfc080829d0326286414f86b3063e04943e481b702110496123898482030c5c4c28053924a47ea01fc03b01ba15f458385b1020e0ca40298975043217bc1908b4117621bbc01f866f154a065411582470a020f1206ec03b0dfe160c0e387770b5a261418b8581020e0ca458381970aa647f440384b507b5029e3c88107014d03267c584431f0500ee0928529007500fe2a9807b07ae107a01dc03f01ba00ec0648393212e095412886f506060bb409d8236819300fc01d8125041e080406481450ab2094c08080230871040685c810105fe1cb437f84d9063e1bdc19d83c4828b00fc06482530076037409288a708e618bc26c813b9246185c39686ff0276196c2c983010cae1a92064c2ed04720804107803f01ba032401d872d024a1bfc0a2862f09b2107c30e84510212291418088e2828b42e41678101028a146c09482ff068e1b940844145926e0e84098cb1f0681037610484d6819300fc01d812506261c944c685770e561f244378bbf00a60324155820f04021b943bd84cb061a0b7c20f810104720f3c04c83b107d6072c1bb83c701ba07a402c89ee81bb143c0a2805b00b100fe01d81250262037401f872d0b0615142a0833f0cde0c9485c82c314420cc415a8b470402091c42b83c517ce13420a8c3bd144904c601d812501ba00fc09880e50d06425c1818325072618bc492872d0a8619bc3558151049a29141b3415184820fba098c0dd0422166c34181250402083c317841f004e091c37f85830b520c3418e813081bb00ec092887701ba0e4c84b8925064a1bcc1818543031a037c5228109924606ea06ec125048e0f342bb81ca819313d439540538e561ba42a283208077049417480dd0b5200ec1c99097064a021c3778303021219bc20f805307fe128435940539246014a02fc493016d014e0a881690076093417680dd024a16a484b86ef0cde094417483250212024437a857707260c0c492827b09961dcc0b0826100be032433983eb075e131409a856700a61f1c1ab8572826b131411784c5026a0a0c07a832f06590a0e2628ba1076a27420a8c03b01ba049484b86f50aee24941c984cb0ee618042fa892316be09840a88176845f1d1451b83b5194905a609280dd0076425c2d486ef0cde0c9408486f3124a0e4c1748169045e0f1416983ae845f090431d846082d3037401d90970dde0ba41818393010e1bfc30083cd078e0b1c0b484ef07a105de51a852d00b104d609a8a7d17fa2b4c648825b02963d2a029ca31076a328201dc12500760ba406e805302ed089e11882ce82ef16a42a290b90642021c3778991096a19bc20186b2810f0dcc141403b85d2037409285a9061a04242bb85bd010e084401d800511861184337403b824a03742d4830d021200ec10880870b7a14fc174817704a6)))) (q (q (ReplayFast.packedGroup 6 0x1702053c43b141e0422043c6f30096264202fc0851825000e1398002808b011400786ff00be0cc416190b9064a0c84510862f041e1bbc374856f01ce264402387a9099602440538425017e0fec1218507098a11d42438087070e033406c8122817f011c359873b0b4217f41e383cd070e09144418b5b0245029e02f82c3008a0c9410790b914420c840238091001e1ba43d48331040218bc073856f0996264418286f30dea0cfc21280a7092e0982053c167014e02fc1c38123024a1aec44140bf81820f1a053c0a717ce02fc1e340a7810e262c5d986a507ae029c05fc1ad0241029e1d883cd048e0914441813a810f2d4c1e2405f808a003c0628201014e021c18b877706d60e9402f4087814e04fc27b801f008a031418e84ff025e0e9405b80db017e08ec2d5800f0a0a2adc1088145026a08242dc81f101d215bc1138087022e13141f38126822f13dc00f800f074a14142738603018306b465a8a351532338c29a8c24810f1c9c3a28929097a21f404340bf808a03140538145026a084410486b3063a04fc27f812f001e15bc11386cb017e0f3413a8518817f0314108813f008a029c18e84ff025e003c2b782270402051409a86cb09ee059400f83a50a0a02dc06d80d7041202fc2dc8ab70bd210fc1d88247048a0f0c27584e50b3e045c51781770e4e04842a58533033e03020a2c0e707c504fe0738044826b03141088209008a0cfc00780a7156e0c7410085750ade13dc27f801f01ae04bc1d2898b016e0b1409a83cd035a048457b8a35194632d454c8cfb0386333a090c12116b504d611c83470dca13b427286a4825f0f1411c8340814f03141008045001e18bc053831706d6011c21083a2824b15bc2fb85fd024a166409141258ade17dc2fe859901b314b406c41218e8a309c54d8ce50a6a32da053c0a708be003a06cccb517a20a8454c40a7818a083c02282010c5e039c08680d7041216e418e84ff0422003c05383f906fe0e0c19f826f074614140b280d90af6139421485590786045c51a80c504220114100862f01ce0c7427f82090b72029c1fc833f001e083c08680d7070609bc282816501b215ec1bf83a309ca10a42ac83c3022e13341d88134822f0d441da8c9c81b3011406280e70412029c1fc820f021a035c18e800f07061cc437f8679048e1a041e681170d2615bc39180d8822f17f43dc40a7808a031410080e70422003c09083c5041e043406b831d0412262c46982d304a61a0433c865f01d215bc3918561067e029c02280c5041e08040738121078a043406b831d0412262c1e688d305a6094c108800f0cf21a042b787230ac20cfc37f80db0b72295c37b85fd0cde1a44300811709fe08ba090c0c5048e08e4176820f008a18bc073810d01b6035c1088209001e04bc092813f0b32048209fc56f004e17f41e38be7087904962fb91fb078d0486007856f0af61c8c2dc810d01ae009c18e84ff01d21bfc09083c30c0202dc2718125083a0cfc31086cb0366246c06c412589ca131414187c70b760ed464e8124824315bc2bd83b1078e180c1c3850708c604fc0908122827f048409dc4cd026b23942c6412182420d42097c00f0c5e0bb420a41278baa32d467185dd19f5039e2ba800e818b011400786ff212e0e4c49286ef0dd21bcc2ba804708e201a40738393001e03141ad412589c6029a091c9a10b76287c4e88a09055e276a090c72702ed039e1c98045124a2f5400786ff212e1bcc2ba86e90dde011c238806905da02dc22e84290289033638285d512521d1486791210cf62f4c0908c26808f0c5c8fd8984808b003c02380450641011e007804700a72adc48e404b891e2102023c05301ce041c0238201019a012c007857f0d02117c2ac41218c120be208bc46908ce094a081c9730b31039e0258520819b003c33a891c810b125404240a7994633ec68182e7196902961fb8cb4810f34141e48cfc8097011c007804b0c5e1444176805f884202da02ac05f0c29012e02382450c5e0844104804b037e087406d80d700a6021c47683c307461394275859f00a9021e029804b001e247433a81270879015602d80590a39014e0a7800e8097011c1078027021a003c2bc891c808f425c00780458dd21ea448e403b808a136a007c00f008a136c007c03b0dfe012c0078393014a011c0e387770b5a261418b83a500a61ccc50c829d016e0db42ed890480a70c5c1d289850eee42e407e82ff07261bfc403815b053e0ee44dd80b70c3a176c1e88904808f003c0258b070726014c2c2804710dd014e007803b00962c1c17f83930dfe014c01180b30b0a21bc390823d110a0d1a029c00f05fe00ec390804b0dfe05541dc40078902001a007c04b001e261418b82c900761ddc06683b8801f00ec025800f0dde0c840838585014e425c023c2470abd003e317800f00960ee410482ef005225d4090400f801e088c025800f04321612007c047010e012c01d800f0642425c07e81070206014c04d831f0b0a040c37f8719079a1bdc0be81e101cd014e025800f0642041c01d81170096003c1908103020e03f484b8047010e00ec37f80530e320f341e283d90312061c26e8c0d0a22149c1f286f7098a187435940538dfe1a0c20383b8801f00ec02981170cbe014c1818301008e021c025803b077204840f8831d0b0a21dc1e2810109ba) (q (ReplayFast.packedGroup 6 0x2b2456b81d315dd06965768cc7190e2d3c0fa8258831b168c0c641a39e2a272c784419f99da105c645419b8cf2229a0c6c51f020505de3a28176831716b420785d90a4a24142828580831308c449d418784b22fcc2428a7682fb1adc0de4179931207ca021c39d04a20eac021834a80ab06ac02a8634820b08b4127408981120412093c1f103fe082c093862c82ef22f41ae88fa81971ac411883bb04921c7c012840b0c820bbc19386fd0b0604840ef8149222e09d48ed817911ae245c4888907140a2dd406592db238a226c0d289188263061c0be8937026100960128309045227220bac6a90d3a0b44420416f8fc22d4a0b6c4351882059a027c6a9009d05a62d984c112b5059e275890482cb147c09240e781ce04020b1c02702c5058617b84c282bb00245ac415b93ee28041f889ea8073126c01c41518aea051a0a7c67902e5051e17781490742051c191824c828f0bbc07d806b0b6e0a9400d8a0480e71cb403940558046015209fd1170519015e02b82dc826b002427d4131847a09e2095c79f112e3402093c3e7035104963bb85ad081e02da090c6fd0e5a1aac0ef41178bb21254115407380260394154810680e314ec464807100e6265a086c51f067200dc0814109816e040428289050bb2039a083c41308060572082c5b1003204140ca40e7a18a11540734101838e16b43bf40fd8ce605ca07bc00908dd03d61d08a04810f0c1c1d083d3118a021a073c1c70b5a13541d940db8b420cca06cc2ef04e9033e087809d000102e605c87bc818b2fec60a904717e1026604c801902c1030e0408ca2817f2adc2be4045833612340c58851030612743c14009817e011400482ff21720e4c07e8125052e1c6c395823d13910306386870b198102fe0938009017e114c09240bf87260022001c229045a000a052c0a51945029e627874f19cd02460b684e10001023e0a889ee810f04c41bf407b8d52031202ec1b102e9013e3f08491034d00f61d6837c80770774084403993ce0e644f54009817e00f400440338ae210ea004c009006628840618301008a02fc3ba85ad027e04d2019c0bf0012011423e8033077200e42bd890d125a0d4c45d4039801200cc1dc80b3018610da019c045017e036406180bf0012029c2b880330a5601ec1f58850806702fc05385710446009c01c80450752030c00485ad025600cc16183250642065437782f30dd2462c39585771102197c11e86b3009e12e41f590c50076273c17280f50f8e162450e403b85ae0b52019c0bf014e15c41118039008a0ea406180090b5a03a4083803b00662a3c84b81f1010e232c44086b316be01ec1ea83eb098a061c3014033817e00240538571007600a40618039008a0c74019808f018202d421d404f812209a425880cf05fa03da019c0bf014e1ba439580090dde220418e82f30b5a15c401d810701d2009c095822300720114061813502421acc5af81870bee09fc13c824d052a1f5c1cf86cb008a0ea40b5807b076a14e40738123009e00cc09c8f5e809f0e7c73a8e851d061a1c49a804e806700cc02e81391ef23dbc75e84651ecd029e06180390d96011423e83a9017e23440d980db04220c9423e88d107520d5451a80a71f9a469430083d501cd029e09b81011ef900e606180bf001200e484b83210402083c07e81250af6204c01c80bf024a15ec84b857104022a3c061861d014d021e048826901ee0fd408b40398072002406186f3060602fc09282330af6029a01cc00901861bcc3aa83b9003a1bd405f85ad0072021c00480bf0ae2030c181872d0b5a1bfc2b7810d067a1a0a043c31d04120c1404390c512f9043601d80748187011408640398b5a29cc0618038827f02fc022813b8ae212ea097c0b50759048e65b87df1965023e104808e824309a404884b1019e181c2898711072101ee03d80c387ba0ee2025c61d0186012a08bc269012212c406785130c0e115c29b40cf910e033c1ca893f17b9043643b84ba81cf3a248168443206d036e341800505c503662bd84ba812322ac46e838d071e2d8203ac25509fa0942004c009017e00f62bd8124803f168424f40178992343a004c03b00120c040228a21124a083c05f81250aee043406b83b68013002401180b3002e007c02283a9039201d40868ab1017d002609380450012072416180e9151e1bbc10a8045075202fc092857110ee0fb41cb813a8013002402281c88013011405f800906420c1409285710256220c3eb4009817e04942b883ed008a0ea408b86ff017e049409f85ab028a21dc2b883ed024e01141d4812f0bea039c11183ed008a002414c82690242036402c87290122006400e861b02461bd406d803d0b31048e28685f081b722ac45c88dc81231bfc36f810d01220c7406d862102461bda0a2c72d0fa104fe09280bf10ee15c41f6822301d2011409383a9027704ec1d48116827704ec073c0e70fad04ee13484b101b204ec303862702e20fd41a18b93071230c209dc86b108e24e4376413596be04be2028602824f02fc2bb8125808a12ea03ac47700ea01dc44180090c1a228a091c3a91196235c48088fd02de0a62090c00901b20d4208bc0f713de039e0738141026e3922073cf570272397a043c3011322030c04340d98962198c13440cd886e203c1d380b503d90316396828681830bc44a740bf808a) (ReplayFast.packedGroup 6 0x15c4012886f0cbe2adc43b86f90c46003401d8247148a00841cf8037012e000402680451e420fdc593404d83ea0a1459383f71e4d00ee0048877156e15c4437865f0aee00d4006810f0c4600c41cf803b008a2c9c1fb82fa808b011436b86d90ec901160da80ab17f500ee43b886f0cbe00dc01a871b004a00240f881f5164e0fdc541898b078900de56880ab0c0e2bb2018c6f9004316ac0a2400d95aa2ccc0fa8c03036a181c6584007923a008408e8037001a001c1d880f7064e21dc55b886f017e0524365865f074a00bc01d8009008a00c40ff820b00a900ee48f81570a762114434879f112e33fa010c91d006e003408e80070c461be443b8ab710de008435982cb00750086003800d023a00dc04d8877156e21bc2d9802101d202fc37c83b1001203dc31183271166247c18c80ef01e60d943ff876d009a05bc12082470496240c22c90c5095a156c0e1404d801222cc2d9886f0cbe21dc3658ab70df2026c31183c5074a0d8c13a89b1016e11643f08195164a01341fa850917e227b4032825b1cf9013644c886b108e232450e40218cbe00240104037823a001c006803703d224740048ab710de250c32f809d004322cc48f80210a762114434812b0f3e22643a38ae4805f052406c86b1181a223c28a4021805e0fd4304860719090036010811d001a01342d38084809b04740068007123a1cb41d880f7064e1be443b8ab710de0e1432f803b0d56145455485b703e200c448f815705f500ee32f83b1001203dc193803b0063197c2878623073e0024459891f008a0c640ab80ef0692091c1b2808f0526207c3ff844d00624082022c50f0c460e7c459891f0632055c077808f1fc900ee459891f02ae14ec42288691132225c576400d923a047401a800c806f072c28a400d8c46008401b88770a4a1c8437c81bf001a001c55b839f10de00240878157013a143c79a808f03963c7401d813702822a4c7818e3700ce2c94048400d8df214942d2836f162a0bac02780df04d61c1c1f4800c806f24740038021023a2adc0e586710a2a00dc311839f0012043c88a8157012e0244549803b0e8e0ac201dc50f1e3a3cd42f6808f1e6e04dc2ab8f02806f19c43548ab710ee012c066402f9166247c1fa8bf1036a07d45634021800e02fc2bf4007823a002431186fd123a21dc55b886f0e3615b432f80250076040c010838701ea001c01785a30a3e06340a1813f05961acc17783cd021a00dc0bf83e7054a0314093402f800e047448e856d0076040c38d886f0c46011401783cd05de0904359804d068e1bbc0c7402f823a247443b8ab7000e00842b685e100761b2c02287150b6205ac38d802501ea040c43786fd076203dc3118327078609d40f0818f0d6609fc044806b0352034c098805b00b200bc7478e811c5a3a6c15b80bc805f04e47b58ec51eee0acc01740598a1e03e2022c03b023a247443781cb008a092c1e640458ada040c88a86230e3621bc55b88770dfa0ec400480f7064e0f3412380450016068a022c129098e188409e400b813e10e2003c11d123a15b401d81030e36009443b86fd0c4616bc003851f008a04fc0c640078b5e128c08e891d0e3615b4012803b004203d41d2810310de2adc43b83b1001203dc19381e3011602dc14484cf00d603441e682ef0482091c00580ff098e431484283cf090e016c2f0805906ca1fec3fc9279227a001c0ef860903a50346144806b0d96009407a86fd0c460f0c13a875903c204d40e1833501a1078e48e88770ada2adc00481d783ae10e209ed1150bc2068c1b48901123223fc09e837483471784441836506ea22cc3fc913d03460c640ef4021923a04742b6802083c304a431083688077247408e803b006b0c1c1d0803483a7074c45941df9f823e7c736876b1ec5074e0fa8315134a26a44d382bf135900ee0e9891d0e3604742b68ab710ee148401282ef148a00ea07cc365011e1fe480c80f92011074e48e871b023a15b40128ab710ee16c406f8021131600ea062c86310d6420441088b3035e0312010c86f0042074a0ebc09f047d01a633c84250e3e0094118800900d24134015821b01aa094423485468357220c51a40a996ae18640da404d8b6202a409484c70a4601345b84085810a2d4c0d541d390a625ba0e4c571020626141778b5301ce140c0b341158e5e261418b82ef05da0f441e18a0d16a5040e1d08149010d022e291853d0a7e022a005c56d0e3608fc005898710a60d1c1e1842a808b147c144804502060ffc08a408b8352022c0ca41698d52122c28182c0824b15c443781c7130a19c4176824101ce05a409241758d52261485382ed16a60db424581751209062e4c282ed03162d4a090c121038e19c403d816483870d1412641bf8e5a0c2411481e303d60af20b2c98505da059407341ab878a0e940d541bd93de284c5038a2f037628b20b4c71b0df21bc437a830e808b0ce428f85a3051203fc015848d008a08ac2ce8169093a131208ec4bb052e12ec38d8009037a17042bd872b023a197c3eb81bf0c0e17341ac80ef185630f41fa8513057506fe3eb8c5506b22d3a0dec4bb0b8215dc37641bb8e22198c3d283bf0c8d06261f981d702e101a633c82310e3e006403484091392094437a895281ab0c2c06a818883631cdc5ab41a78c4600142a682b9034e07d412c8cce834f))) (q (ReplayFast.packedGroup 6 0xbbc0e08ae30b0a20340e082ef041a1c84039803504fa03d408384270796034c19c402b841a0bbc0e881c115c61abc1dd8229045a1614406808d041a0bbc1958721066e01cc01a810a8017000c01580370af6002c10686af157e19fc0568205150204143728035097500de01580030016066402185ad006e12ea021c0030016010c0cc84bb008b1abc17781c1101a05242598153002203d2021c02b0016000c2d5803703320d7c0d840378d5e083437d81c10776463c39d400b801600ac001800500420bbc002814907420f342bb88770bfa037c67e80c100be2d2201ac1c1015e09f2010c02119f500ae01a802b03321cf201ac02b000a029a015c05300060bbc017820d03822b8c2c1400388de000a010cb4906ba28a2006c3eb163210e41ef85968007000c006819909750036001800b800a11fc0214003809e002c006856f0df600842b88721009a15a414d810f000600ac1838037008a109a015ca9901b600d4000837b013206cc3658ce300563c5a01ac0c315ed000e010804d0ad2043c2b8829b0df616ac35687b901b6000c0d986cb222a3c5c6718a990057052c61240038b561bec35687b90042184415481690006012c0158203061207bc21189fe801b013c006800a804315c40e389850ce215a41768b530316176c2c580e6801b15c4006400b809e002c01a867f0aea015402c85ad130a2cc401082ed0211015637d805480b32adc14d810f00b2016c57d8a9d194e020404b800080b7016455b870300c600dc6678a3516ae340c65a8c2500b63422031cab70536043c1bd800115ee030c54c40599632076201ac00b156e00360028cfa801700340cc8581001a013402781990b5200840058121062e05940d980a30735002e005800c80431bec3dc86a7010d002e01080970332013457b8a9900de328c040800b0001008602681d6801b00145a48059000a00d467d804f000a21dc5758cfd00c6008400640638fb203046408cc3145232b454a80a11936144c41c8753107e04dc252403580b2013c01a8175001a160201ac00500b2013c67d800510ee00d40188063198a32bc54b8c19145633d467c85130d2a1912031c0c100bf330c5148cad19e6305c67b805b9072144c305868e80b3013c002857719f5015e11a81db05520ff410140558e3e13cc118860f12ca0884187404f80762472015c04b0056080c20880e4809b25942768b530462183c38f86fb0ce62594110821f09da03f410183d5044a4a041e240458c2207f2021cb4b14560d64628403b800a06640c2402f800a0612012c6db0c59005e1fa81cc800b03dc002898f000a02cc0118877156e10da006c6f90b5a00ba003c5150bfa037a002c11d000e002407b800d000a071c4c283170ce2145416d83870b5a071c2a68af7184a07d417b8017033a03a4089819100fa050c147825f06e1005e3f987f10f9a42041478489035d0016006811d000e03dc00b800900de2a640a483a1184a00242a68515035a0e1c177803b0baa00144948025033a251c3fa83e707ea1ebc15c817b00fa018c052402585de05241c38515035a00242a683a1184a2a6401d80051252043c2ea86090c4607c40fb80430d620a9c012858f0ade0eea021c5d50012153417b82ef04fe051c21f814f03661b2c0708f2f04ae097444982a501f638fa002c5d50c1205241d08c250012153431185a9008607c40ff820b033a06d482687f310d211ec1f385470aea042c06a8004808715a40a482ef008605cc0a780cb028d010e0d980a3094e054201dc6ab007606740f882ad054e01f412b817b03f2316a01dc7f10fea42043d78c5b02f6095c03e8acc804b0ab4153807d04ae316c402880910861ebc0bd83c11519005e006811d001203dc00b803700de009201bc8f50e42021a012c54d15ee07d42ea8c25033a096c3f987f110f6420416c8c5b0e7e343a00bc00d001203dc0378009023a001c006854d01ee2bdc0128929002e1c7c118840b0c2e00dc33c865d0d8e117c5a9819a806f07d415c83f504da309200bc9290012153407b8af703ea00ec00b83a107a624dc338825702860f140d682db05161f8c3d781b91531005e494854d15ee07d43118037002e3094681819d05ee181c38587f70dba144c2b78cce8077002407b8623000a069c01b872107a624dc1378671084e02bc0c0805e804b00242a68af703ea1cb431185a90ad200ec38f82310c2e01a45da86f505e60c6c3f98869004a197c021817912c50096396871f0462185c5da86f50dfa087c2b480250c4616a4034840b001218b41f3834b013e0794166824d148a165201dc5750b5200243118005006e0f4c49b826f00f6304c08b8270806f3094681860701510036003811d0c461be400685ad004200be08a81c88043071c28a872d070a0492006c71b000e15c4012811d0aee2adc43b86f907620024311800d04fe0bbc0a485150bfa17dc30088670d9603d401780d9040e0784036810f013a188c1cf86cb0042048c28483f51e563cdc79a8f03056e015a010c623073e055c79d400d800e04742bb8009013a15dc437865f0ae22adc43b80090042040c006803b001a00dc022804d030e31d42858ccc809b06f40d28607036a29b460f850d17e101160fa803b96a2142c5904037806e2b2c57a878715b100de0de8a3b158e14345794021806a15dc004810f0e36) (q (ReplayFast.packedGroup 6 0x11a000c01700b2180c39a85e9004215c40008009087e007c33b8438803f000c00f40218e5200ba000c571087e000421c8677002f01643cc85770012043c02440018ae2016430185ab0e6a1e642bb856507be0f8402689510602000402480270aba159444186770aca007421f843b025e024c1e680210a2a091c02589b08003009c1ef83e112a2157418080590f3215dc2b2801d004600a42b8843f1246180c2d085ab0e72016c05a842f0126005c5cb805504ee095c13f80490cbe220c0008835009d0006000803f017222944ca404f82320ac43ec804f02fa2672024c09d0091016e2b8843f0bd210ec33b802e80b317a4017843f0cee1012025c9bd00560274000845b093607d4790404980962f6c0248e3a8097012c71e40578af6007456f401f803e0682029c01f100d013600f8154808f007c39d403d803e1bda01dc01f0f72011a007c01f100e071c007403587ea00aa019c009001900c60018009167e28741a78bb6803f1bfc00686f9023d005e49181e70c2e0772007c4c11746065c06b8034801b00341a788a1002e00341a78033116600c4006834f006600bc33e8b49001a0d3c01988b30aee003c0178681005615c45998b39007a2c9a00bc00d069e00cc4598577005e003c340802b0cfa15c45a88b4902ba2ccc0dd8b38801f00bc006834f006619dc5a7400d803e015c33b800d00062f1a006c057003e1a0402b800d001e00ac2bb8571003e000c33e8bc1003e197c0018607175a2e9c00b8644801f015c01d800f0df2000c026815900a5013600f86810cfa000c5e0802b00062ef40268b9e801f003c1ac80031706000c53080570aee007c3408571000626140e3824b025a220c44a816c8077015c007800d0076000c5e9403b803e1a04015867d0ae20d6400180590c0e05845d68577174e03bc1fa803a80b3000c5be804714b9014e0298a6280af000c007835d17a1003e001800e80ab13a40b1838080a71d1c52d404f8fb210fc1f983f5007229e40758b2280871cb4021401181c60042026c6630311012e7a284431e7100f62ff887d02e100ee38685130f0900ce004854c805f007c017834f000a2892017c005001222ca00fc005001b00340018bbc801f0024584400d80061d1c5e94005800600144e780050066267c006800f000a27ea007c00f0e561b8c2d5838b001e1cac37285770ae20014004801f05ea26c45038a1301e207c40fa82631451007e00289bc801f03dc0028a34801b001408f800f003e1cac38087170aee15ec2b880050056284c0178a1d0b420032017ca0701ba11ac51b401f8e561b94140400f800a26c407b8005146a00cc2518097010200cc0048577019d001600184e30012001400785710a99003e0028571069e007a002c00901ee0014007834f16ad007e0018bd0801f000c07b8bd1000b007c01980030af615dc3e4800f021e00ec0178a5514be296451e80ef000900be00187c900762f1c001857b003e1f2400780330aee043c01d802b007a00160018715000a2d7c21d84390ad602d4014812d046e01840178139026601262208e36807b03b40758afe807715ec015834f003e15ec0078b390aee007c2bd800f069e2ccc289811b006615dc00f87c90af6003c3958701069e1b942a7884d0d7e19144b38a410b5600344b38a41148601c485a85ff07ce18dc3ec401f806612ec2bb872b0dce1c04004803d000601241ac8a3d15fe2c040768645107e212442587b1155a01742da801f007501260018afd16f22ddc5298b871072144c41f884910961ec455681d50a9e16d45bd81370b4216640a181b8807b0d3c1a98a3f16222c4c28986450236073a01dcb011616171c5814033807600f401984ba807b26143bb8b530077137c05a85ad000601242bd803b0e560c5c37186e90e2e012c01e8c0d20960134035801b0e1e0a540638276809b000c024872b0e2e00ec18b80b50dd2012c01e904b0b5a1b8c606804d018e0a44128404b80960136024872b0e2e15c42bd80b5000a000c257404b80921cac05a803b062e16b40048717000615c42bb857b087200140068029004e225403a87a3032901260b384ba8077000c2b8857b0aee04bc395803b07d62412009d18b002500ce395857b0aee00ec0194037806e273a022c04901ae060c085404390ee052436580d880771c5c38e8580806f26f41a689e0806b15144bf402f819200bc72286431ca900be22384451f0100ae4f7802b00060d3c5c6402b80122c82010c67d0e55004e0cb819301ae2c6a008c3790621002e5aa8a98800b158c03540038012002c0018005033207ea005c00b000600144b28013016602c4368400b8012000c03b8937000a01e40e081990022013c5338777002605dc03c80770015004600180b3004610f2002c003000a2602001c0090005002e0d986cb15ee2a6461285d508da338a001c00b005615c40018011042612ea008c011001604ec0154011801600ac2b88003000a00840088044805703dc0154011841a053435783bb101a02340e086fb0e4208a41168011006a09f4132830703fa109a008c6fb0e5a18440088217080100ae001800b005e00ac01d873c805700ac357820d0e42015c33f80ad040a041401a402b80560bbc10681c115c61abc287819f077608a411680370b0a01cc27c827c806f1abc10683bb045a08a4406918b122e) (ReplayFast.packedGroup 4 0x48021006614740048001001a047a000c009001a26f42bb80050cfa197c2bd800b000228a45038035004900060008009001a26f42bb80050cfa15ec43b800b0006001c02180170d960e7c514801f11de3cea001ca2903ea26c2000c0050cfa002400680030af615dc1d885e9021e2254028816b0b5a071c1098013130a0c5c01d82470482000401186b3036e035c0228685022200b4007801f02b5003e0078e271cee3984737851701760052007c1c51f8a3ef40418ed48017002c004809d01d2044c2d681c7005e180c0088053001e12fc2b78530802312dc03f80031055003e00180e9022616b40e3802f0c06084c02984bf012a007400c801b172a010400484f10322002c206831700222614007888305da21dc2bd83af00ea009c32f867d0e5200a401e86051452007c313886b104200aa017c1c700060f1c00480e9001620ac029802f023e15340778928805f002410981130af615c400080570129002e2bb80e90aea002c2bb85690b52044c0e3918b03222c7c007400b823e00bc0758577001500be004878a8057112401540298b0e14ba013c15f0061008600180208047084c0804021801a00da00fc6230071003e07b81aa800300ac39c87330aee071c3bb800f062e2614009800105920db200bc6b10b56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39245 : (runProg 6 (evenMask 217) (s39245,get4 s39245 0) p39245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h56 h64 h72 h76 h79 h84 h92 h94 h99 h108 h120 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s39245 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3586,Z7618,(R u1 Z4 1)⟩,⟨(R u84 Z892 84),(R Z4862 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1744,Z5543,Z1744,Z1744⟩,⟨(R u108 Z2498 108),Z6596,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨Z267,Z3818,Z267,Z267⟩,⟨Z1077,Z5015,Z1077,Z1077⟩,⟨Z1894,(R (R Z5695 u56 56) u120 120),Z1894,Z1894⟩,⟨(R u84 Z2712 84),Z6836,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z476,Z4319,Z476,Z476⟩,⟨(R u121 Z1268 121),Z5318,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2057,(R Z5865 u127 127),Z2057,Z2057⟩,⟨Z3018,Z7044,Z3018,Z3018⟩⟩,⟨⟨Z682,(R (R Z4684 u56 56) u120 120),Z682,Z682⟩,⟨(R Z1497 u94 94),Z5439,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6232,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3384,Z7267,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3658,Z7707,(R u65 Z29 65)⟩,⟨(R Z938 u20 20),(R (R Z4882 u76 76) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 Z1792 99),Z5582,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2556,Z6714,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z306 7),Z3881,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1118,Z5200,Z1118,Z1118⟩,⟨Z1923,Z5748,Z1923,Z1923⟩,⟨Z2769,Z6885,Z2769,Z2769⟩⟩,⟨⟨Z518,(R Z4420 u127 127),Z518,Z518⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5360 u56 56) u120 120),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u121 Z2117 121),Z5988,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3060 121),Z7087,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4749 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1580,Z5462,Z1580,Z1580⟩,⟨(R u126 Z2377 126),Z6304,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3443,Z7323,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,Z7836,(R u65 Z62 65)⟩,⟨(R u84 Z1003 84),Z4941,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1830,Z5625,Z1830,Z1830⟩,⟨Z2613,Z6748,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z339 7),Z4068,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),Z5242,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1969,Z5802,Z1969,Z1969⟩,⟨(R Z2848 u56 56),Z6911,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u28 Z563 28),Z4524,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1388 u92 92),Z5399,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u108 Z2173 108),Z6056,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u64 Z3221 64),Z7161,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z782,(R (R Z4798 u76 76) u127 127),Z782,Z782⟩,⟨(R u64 Z1626 64),(R (R Z5496 u56 56) u120 120),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2409,Z6400,Z2409,Z2409⟩,⟨Z3489,Z7408,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z163,Z3763,Z163,Z163⟩,⟨Z1044,(R (R Z4963 u56 56) u120 120),Z1044,Z1044⟩,⟨(R u99 Z1854 99),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2668,Z6785,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z428 65),Z4224,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5290,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u71 Z2012 71),(R Z5834 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2951 121),Z6976,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z646 u79 79),Z4596,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u28 (R Z1415 u20 20) 28),Z5421,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2228,Z6146,Z2228,Z2228⟩,⟨Z3325,Z7209,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5515,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6484,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3531,Z7533,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3595,Z7624,(R u1 Z10 1)⟩,⟨(R u84 Z901 84),(R Z4866 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1753,(R Z5558 u127 127),Z1753,Z1753⟩,⟨(R u57 Z2512 57),Z6654,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z290,Z3825,Z290,Z290⟩,⟨(R Z1097 u30 30),Z5019,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1899,(R (R Z5702 u56 56) u120 120),Z1899,Z1899⟩,⟨(R (R Z2740 u54 54) u61 61),Z6855,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z486,(R (R Z4359 u56 56) u120 120),Z486,Z486⟩,⟨(R u121 Z1276 121),(R (R Z5324 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2078 u72 72),(R (R Z5869 u56 56) u120 120),(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u57 Z3022 57),Z7050,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z691,(R Z4719 u127 127),Z691,Z691⟩,⟨Z1554,Z5443,Z1554,Z1554⟩,⟨Z2310,Z6248,Z2310,Z2310⟩,⟨Z3390,Z7281,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3666,Z7722,(R u65 Z33 65)⟩,⟨(R u84 Z945 84),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u99 Z1797 99),(R Z5586 u127 127),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6725,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z311 7),(R Z3996 u76 76),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1126 u94 94),Z5208,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1931,(R (R Z5771 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u126 Z2806 126),Z6889,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z4456,(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R u28 Z1343 28),Z5374,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u121 Z2125 121),Z6008,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u108 Z3105 108),Z7112,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4777 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5472 u127 127),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u126 Z2386 126),Z6328,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3451,Z7342,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1012 84),Z4948,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z1839 u35 35) u44 44),Z5636,(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨(R u99 Z2642 99),Z6755,(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨(R u7 Z343 7),Z4088,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),Z5256,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1974,Z5809,Z1974,Z1974⟩,⟨Z2864,Z6920,Z2864,Z2864⟩⟩,⟨⟨Z606,(R (R Z4541 u56 56) u120 120),Z606,Z606⟩,⟨(R Z1392 u92 92),(R (R Z5405 u56 56) u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2189,Z6080,Z2189,Z2189⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7173,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R Z4802 u76 76),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5502 u127 127),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2415,Z6426,Z2415,Z2415⟩,⟨Z3498,Z7438,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3780,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1049,Z4971,Z1049,Z1049⟩,⟨(R u108 Z1859 108),Z5659,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2688 u20 20) u56 56),Z6798,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩⟩,⟨⟨Z440,Z4240,Z440,Z440⟩,⟨(R u84 Z1209 84),(R Z5297 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2019 71),(R (R Z5844 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z7010,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4620 u127 127),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1447,Z5426,Z1447,Z1447⟩,⟨(R u108 Z2269 108),Z6168,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3352,Z7221,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z853 65),(R Z4841 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1714,Z5519,Z1714,Z1714⟩,⟨Z2454,Z6504,Z2454,Z2454⟩,⟨Z3546,Z7554,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3609,Z7673,(R u1 Z16 1)⟩,⟨(R u84 Z905 84),(R Z4872 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1757,Z5564,Z1757,Z1757⟩,⟨(R u121 Z2538 121),Z6668,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R Z294 u72 72),Z3839,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1103,(R Z5035 u127 127),Z1103,Z1103⟩,⟨Z1905,Z5730,Z1905,Z1905⟩,⟨Z2751,Z6861,Z2751,Z2751⟩⟩,⟨⟨(R Z490 u76 76),Z4377,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1282,Z5342,Z1282,Z1282⟩,⟨Z2083,Z5956,Z2083,Z2083⟩,⟨(R u57 Z3032 57),Z7060,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4727 u56 56) u120 120) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1563,(R Z5453 u127 127),Z1563,Z1563⟩,⟨(R (R Z2320 u46 46) u61 61),Z6270,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3417,Z7295,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,Z7784,(R u1 Z37 1)⟩,⟨(R u84 Z952 84),(R Z4899 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u99 Z1805 99),Z5598,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2596,Z6732,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z325 71),(R Z4020 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),(R (R Z5219 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5780 u56 56) u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2818 126),Z6895,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z548,Z4475,Z548,Z548⟩,⟨(R u28 Z1350 28),Z5378,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2136,Z6028,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7139,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z770,(R (R (R Z4781 u56 56) u76 76) u120 120),Z770,Z770⟩,⟨Z1606,Z5481,Z1606,Z1606⟩,⟨(R u126 Z2393 126),Z6352,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3458,Z7371,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4952,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u108 (R u99 Z1846 99) 108),(R Z5642 u127 127),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨(R u99 Z2649 99),Z6761,(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4111 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R (R Z5265 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1981 7),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6934,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z618,Z4560,Z618,Z618⟩,⟨(R u28 Z1398 28),(R (R Z5412 u56 56) u120 120),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u108 (R u99 Z2217 99) 108),Z6104,(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,⟨Z3317,Z7182,Z3317,Z3317⟩⟩,⟨⟨Z811,(R Z4811 u76 76),Z811,Z811⟩,⟨(R u1 Z1666 1),(R (R Z5506 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2425,Z6444,Z2425,Z2425⟩,⟨Z3505,Z7466,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3795,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1067,Z4983,Z1067,Z1067⟩,⟨Z1863,Z5672,Z1863,Z1863⟩,⟨Z2694,Z6812,Z2694,Z2694⟩⟩,⟨⟨Z459,Z4264,Z459,Z459⟩,⟨(R (R Z1232 u72 72) u120 120),(R Z5306 u127 127),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨Z2030,(R Z5852 u127 127),Z2030,Z2030⟩,⟨(R u121 Z2961 121),Z7024,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z657,(R (R Z4640 u56 56) u120 120),Z657,Z657⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5430 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2274 108),Z6184,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3359,Z7232,Z3359,Z3359⟩⟩,⟨⟨Z864,(R Z4847 u76 76),Z864,Z864⟩,⟨Z1723,(R (R Z5529 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u64 Z2474 64),Z6524,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3563,Z7575,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,Z7679,(R u65 Z21 65)⟩,⟨Z910,(R Z4876 u76 76),Z910,Z910⟩,⟨Z1761,(R Z5576 u127 127),Z1761,Z1761⟩,⟨(R u121 Z2547 121),Z6704,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z298,Z3861,Z298,Z298⟩,⟨Z1109,(R (R Z5054 u56 56) u120 120),Z1109,Z1109⟩,⟨Z1919,Z5739,Z1919,Z1919⟩,⟨Z2758,Z6873,Z2758,Z2758⟩⟩,⟨⟨Z499,Z4405,Z499,Z499⟩,⟨(R u28 Z1302 28),Z5346,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u57 Z2095 57),Z5972,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),Z7070,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4745 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1574,Z5458,Z1574,Z1574⟩,⟨Z2344,Z6288,Z2344,Z2344⟩,⟨Z3425,Z7304,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,Z7796,(R u1 Z41 1)⟩,⟨(R u84 Z997 84),(R (R Z4903 u76 76) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5616 u127 127),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2608,Z6742,Z2608,Z2608⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4039 u56 56) u76 76) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z5227,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1960,(R (R Z5793 u56 56) u120 120),Z1960,Z1960⟩,⟨Z2837,Z6900,Z2837,Z2837⟩⟩,⟨⟨(R u28 Z554 28),Z4491,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1384,(R (R Z5387 u56 56) u120 120),Z1384,Z1384⟩,⟨(R (R Z2161 u46 46) u58 58),Z6040,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z7150,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z777,(R Z4794 u76 76),Z777,Z777⟩,⟨Z1614,(R Z5487 u127 127),Z1614,Z1614⟩,⟨Z2403,Z6378,Z2403,Z2403⟩,⟨Z3472,Z7386,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3754,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1025,Z4956,Z1025,Z1025⟩,⟨(R u99 Z1850 99),(R (R Z5647 u56 56) u120 120),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u99 Z2658 99),Z6773,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u65 Z421 65),Z4201,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1177,(R Z5284 u127 127),Z1177,Z1177⟩,⟨(R u7 Z1993 7),Z5828,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),Z6953,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z624,(R (R Z4579 u56 56) u120 120),Z624,Z624⟩,⟨(R u28 Z1406 28),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u108 (R u99 Z2223 99) 108),Z6120,(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,⟨Z3321,Z7196,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4823 u56 56) u76 76) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1694 65),Z5510,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2429,Z6464,Z2429,Z2429⟩,⟨Z3521,Z7498,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3805,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1073,Z5002,Z1073,Z1073⟩,⟨Z1879,(R Z5686 u127 127),Z1879,Z1879⟩,⟨(R u84 Z2702 84),Z6823,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z464,Z4308,Z464,Z464⟩,⟨(R u57 Z1248 57),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2053 u56 56),(R Z5859 u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7029,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4663 u56 56) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1485,Z5434,Z1485,Z1485⟩,⟨(R u108 Z2282 108),Z6210,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3376,Z7259,Z3376,Z3376⟩⟩,⟨⟨(R Z885 u20 20),(R Z4855 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1735,Z5535,Z1735,Z1735⟩,⟨Z2489,Z6578,Z2489,Z2489⟩,⟨Z3581,Z7602,Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,Z7620,(R u1 Z5 1)⟩,⟨(R u84 Z894 84),(R Z4863 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1746,(R (R Z5548 u56 56) u120 120),Z1746,Z1746⟩,⟨(R Z2504 u128 128),Z6600,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z268,Z3821,Z268,Z268⟩,⟨Z1079,Z5016,Z1079,Z1079⟩,⟨Z1895,Z5696,Z1895,Z1895⟩,⟨(R Z2713 u120 120),Z6848,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z483,Z4328,Z483,Z483⟩,⟨(R u121 Z1270 121),Z5319,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2058,(R (R Z5866 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u57 Z3019 57),Z7045,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z683,(R (R Z4699 u56 56) u120 120),Z683,Z683⟩,⟨(R Z1498 u94 94),(R (R Z5440 u56 56) u120 120),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u108 (R Z2293 u76 76) 108),Z6236,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3385,Z7270,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,Z7718,(R u65 Z30 65)⟩,⟨(R Z940 u20 20),(R Z4885 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u99 Z1793 99),(R Z5583 u127 127),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2560,Z6715,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z308 7),(R Z3976 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1121,Z5203,Z1121,Z1121⟩,⟨Z1924,(R (R Z5750 u56 56) u120 120),Z1924,Z1924⟩,⟨Z2770,Z6886,Z2770,Z2770⟩⟩,⟨⟨Z519,Z4437,Z519,Z519⟩,⟨(R Z1339 u94 94),Z5363,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u121 Z2119 121),Z5996,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3069 u127 127),Z7089,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4750 u76 76) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1581,(R Z5463 u127 127),Z1581,Z1581⟩,⟨(R u126 Z2380 126),Z6308,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3445,Z7326,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,Z7840,(R u65 Z63 65)⟩,⟨(R u84 Z1006 84),Z4944,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1831,(R Z5631 u127 127),Z1831,Z1831⟩,⟨Z2620,Z6749,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z340 7),Z4069,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),Z5243,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1971,(R (R Z5804 u56 56) u120 120),Z1971,Z1971⟩,⟨(R Z2849 u56 56),Z6912,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z599,Z4528,Z599,Z599⟩,⟨(R Z1389 u92 92),(R (R Z5400 u56 56) u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u108 Z2175 108),Z6060,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3231,Z7162,Z3231,Z3231⟩⟩,⟨⟨Z783,(R Z4799 u76 76),Z783,Z783⟩,⟨Z1640,(R Z5498 u127 127),Z1640,Z1640⟩,⟨Z2411,Z6404,Z2411,Z2411⟩,⟨Z3491,Z7417,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3775,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1046,(R Z4965 u127 127),Z1046,Z1046⟩,⟨(R u108 Z1855 108),(R Z5652 u127 127),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2669,Z6787,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z430 65),Z4227,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1206 u56 56),Z5292,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2013 71),(R (R Z5835 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2954 121),Z6979,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z647 u79 79),Z4608,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u28 (R Z1416 u20 20) 28),Z5422,(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨(R u99 Z2230 99),Z6148,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3326,Z7212,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4837 u76 76) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),Z5516,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6488,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3533,Z7540,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,Z7637,(R u1 Z12 1)⟩,⟨(R u84 Z902 84),(R (R Z4867 u76 76) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1754,Z5559,Z1754,Z1754⟩,⟨(R u57 Z2518 57),Z6656,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z291,Z3830,Z291,Z291⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5020 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1900,(R (R Z5705 u56 56) u120 120),Z1900,Z1900⟩,⟨(R (R Z2741 u54 54) u61 61),Z6857,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4360 u56 56) u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1277 121),(R Z5326 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2079 u72 72) u120 120),(R (R (R Z5870 u56 56) u120 120) u127 127),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u57 Z3029 57),Z7055,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z693,(R Z4720 u127 127),Z693,Z693⟩,⟨Z1556,Z5448,Z1556,Z1556⟩,⟨(R (R Z2316 u46 46) u61 61),Z6252,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3412,Z7285,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3668,Z7770,(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z947 84),(R (R Z4893 u76 76) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u99 Z1799 99),(R (R Z5595 u56 56) u120 120),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6726,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4000 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1127 u94 94),Z5209,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1937,Z5775,Z1937,Z1937⟩,⟨(R u126 Z2807 126),Z6890,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4457 u56 56) u120 120),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u28 Z1346 28),Z5375,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u121 Z2126 121),Z6012,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7120,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4778 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1603 u79 79) u127 127),Z5474,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u126 Z2388 126),Z6332,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3454,Z7347,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1015 84),(R (R Z4949 u56 56) u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z1842 u35 35) u44 44),(R Z5637 u127 127),(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,⟨(R u99 Z2645 99),Z6756,(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨(R u7 Z344 7),Z4092,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),(R Z5257 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1975,(R (R Z5811 u56 56) u120 120),Z1975,Z1975⟩,⟨(R (R Z2872 u120 120) u127 127),Z6923,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z609,(R (R Z4543 u56 56) u120 120),Z609,Z609⟩,⟨Z1393,(R Z5407 u127 127),Z1393,Z1393⟩,⟨(R (R Z2210 u35 35) u44 44),Z6084,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7176,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R Z4805 u76 76),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R (R Z1657 u92 92) u128 128),(R (R Z5503 u56 56) u120 120),(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩,⟨Z2417,Z6428,Z2417,Z2417⟩,⟨Z3500,Z7455,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z3782,(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1058,Z4975,Z1058,Z1058⟩,⟨Z1860,(R (R Z5660 u56 56) u120 120),Z1860,Z1860⟩,⟨(R (R Z2689 u20 20) u56 56),Z6800,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z452,(R (R Z4243 u56 56) u120 120),Z452,Z452⟩,⟨Z1210,(R (R Z5300 u56 56) u120 120),Z1210,Z1210⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5847 u56 56) u120 120),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2958 121),Z7011,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z652,Z4624,Z652,Z652⟩,⟨Z1461,Z5427,Z1461,Z1461⟩,⟨(R u108 Z2270 108),Z6172,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3353,Z7224,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z854 65),(R Z4843 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1715,(R Z5520 u127 127),Z1715,Z1715⟩,⟨(R u64 Z2462 64),Z6510,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3547,Z7556,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3610,Z7675,(R u1 Z17 1)⟩,⟨(R u84 Z906 84),(R (R (R Z4873 u56 56) u76 76) u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1758,(R Z5565 u127 127),Z1758,Z1758⟩,⟨(R u121 Z2541 121),Z6672,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z295 u72 72),Z3840,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1105,(R (R Z5039 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1908,(R Z5731 u127 127),Z1908,Z1908⟩,⟨Z2752,Z6869,Z2752,Z2752⟩⟩,⟨⟨Z491,Z4380,Z491,Z491⟩,⟨Z1288,Z5343,Z1288,Z1288⟩,⟨(R u57 Z2086 57),Z5960,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),Z7062,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4728 u56 56) u120 120) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1565,Z5454,Z1565,Z1565⟩,⟨Z2332,Z6272,Z2332,Z2332⟩,⟨Z3418,Z7298,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,Z7785,(R u1 Z38 1)⟩,⟨Z958,(R (R Z4900 u76 76) u127 127),Z958,Z958⟩,⟨(R u99 Z1808 99),Z5601,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2599,Z6733,Z2599,Z2599⟩⟩,⟨⟨(R u71 Z326 71),(R Z4023 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R Z5221 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1951,(R (R Z5783 u56 56) u120 120),Z1951,Z1951⟩,⟨(R Z2821 u120 120),Z6896,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u28 Z549 28),Z4480,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1358,(R (R Z5379 u56 56) u120 120),Z1358,Z1358⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6030,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3197 126),Z7146,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z774,(R (R Z4783 u76 76) u127 127),Z774,Z774⟩,⟨(R u28 Z1611 28),Z5483,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u126 Z2394 126),Z6356,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3469,Z7375,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3737,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1021 84) u92 92),Z4953,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u99 Z1847 99),Z5643,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u99 Z2651 99),Z6762,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4112 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),Z5266,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1986 7),Z5819,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6937,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z620,Z4563,Z620,Z620⟩,⟨(R u28 Z1400 28),Z5413,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u108 Z2219 108),Z6108,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3318,Z7183,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4812 u76 76) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1680 u35 35),(R (R (R Z5507 u56 56) u120 120) u127 127),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨Z2426,Z6448,Z2426,Z2426⟩,⟨Z3506,Z7474,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3799,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,Z4987,Z1070,Z1070⟩,⟨(R u108 Z1864 108),Z5673,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u84 Z2696 84),Z6816,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z460,Z4272,Z460,Z460⟩,⟨Z1235,(R (R Z5307 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2032,(R (R Z5854 u56 56) u120 120),Z2032,Z2032⟩,⟨(R u121 Z2962 121),Z7025,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z663,(R Z4648 u127 127),Z663,Z663⟩,⟨(R (R Z1471 u30 30) u61 61),Z5431,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 Z2276 108),Z6188,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3372,Z7235,Z3372,Z3372⟩⟩,⟨⟨Z873,(R Z4849 u76 76),Z873,Z873⟩,⟨Z1724,(R Z5531 u127 127),Z1724,Z1724⟩,⟨(R (R Z2476 u44 44) u46 46),Z6528,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3568,Z7582,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3627,Z7685,(R u65 Z22 65)⟩,⟨Z915,(R Z4879 u76 76),Z915,Z915⟩,⟨Z1762,(R (R Z5578 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u121 Z2548 121),Z6708,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3866,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1112,(R (R (R Z5055 u56 56) u120 120) u127 127),Z1112,Z1112⟩,⟨Z1920,(R (R Z5740 u56 56) u120 120),Z1920,Z1920⟩,⟨Z2761,Z6882,Z2761,Z2761⟩⟩,⟨⟨Z503,Z4408,Z503,Z503⟩,⟨(R (R Z1313 u30 30) u58 58),Z5348,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2100 57),Z5976,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3048 121),Z7073,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4746 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1577,Z5459,Z1577,Z1577⟩,⟨Z2345,Z6292,Z2345,Z2345⟩,⟨Z3427,Z7308,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3694,Z7806,(R u1 Z42 1)⟩,⟨(R u84 Z999 84),(R (R Z4934 u56 56) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5618,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2610,Z6743,Z2610,Z2610⟩⟩,⟨⟨(R u7 Z336 7),(R Z4044 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),Z5231,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1963,(R Z5795 u127 127),Z1963,Z1963⟩,⟨Z2839,Z6901,Z2839,Z2839⟩⟩,⟨⟨Z557,(R (R Z4503 u56 56) u120 120),Z557,Z557⟩,⟨Z1385,Z5390,Z1385,Z1385⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6044,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7151,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z779,(R Z4795 u76 76),Z779,Z779⟩,⟨(R u64 Z1615 64),Z5490,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2404,Z6380,Z2404,Z2404⟩,⟨Z3473,Z7387,Z3473,Z3473⟩⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨Z1032,Z4959,Z1032,Z1032⟩,⟨(R u99 Z1851 99),Z5648,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u99 Z2659 99),Z6777,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u65 Z422 65),Z4212,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,Z5285,Z1182,Z1182⟩,⟨(R u7 Z1997 7),(R (R Z5829 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),Z6963,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z625,(R (R Z4580 u56 56) u120 120),Z625,Z625⟩,⟨(R u28 Z1407 28),Z5418,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u108 (R u99 Z2224 99) 108),Z6124,(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,⟨Z3322,Z7199,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z827 1),(R Z4824 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1695 65),Z5511,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2432,Z6470,Z2432,Z2432⟩,⟨Z3522,Z7506,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3806,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1074,Z5008,Z1074,Z1074⟩,⟨Z1885,(R (R Z5690 u56 56) u120 120),Z1885,Z1885⟩,⟨Z2706,Z6827,Z2706,Z2706⟩⟩,⟨⟨Z465,(R Z4312 u127 127),Z465,Z465⟩,⟨(R u57 Z1253 57),(R Z5312 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2054 u56 56),(R (R Z5860 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7037,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4667,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1487,Z5435,Z1487,Z1487⟩,⟨(R u108 Z2285 108),Z6212,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3378,Z7262,Z3378,Z3378⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z4856 u56 56) u76 76) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1739,(R (R Z5539 u56 56) u120 120),Z1739,Z1739⟩,⟨(R u108 Z2491 108),Z6580,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3582,Z7604,Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,Z7621,(R u1 Z6 1)⟩,⟨Z897,(R Z4864 u76 76),Z897,Z897⟩,⟨Z1749,(R Z5550 u127 127),Z1749,Z1749⟩,⟨Z2507,Z6608,Z2507,Z2507⟩⟩,⟨⟨Z269,Z3823,Z269,Z269⟩,⟨Z1082,Z5017,Z1082,Z1082⟩,⟨Z1897,Z5698,Z1897,Z1897⟩,⟨Z2719,Z6850,Z2719,Z2719⟩⟩,⟨⟨Z484,Z4340,Z484,Z484⟩,⟨(R u121 Z1271 121),Z5320,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2061,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2061,Z2061⟩,⟨(R u57 Z3020 57),Z7047,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z685,(R (R Z4709 u56 56) u120 120),Z685,Z685⟩,⟨Z1499,Z5441,Z1499,Z1499⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6240,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3386,Z7278,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,Z7720,(R u65 Z31 65)⟩,⟨(R Z942 u20 20),(R (R (R Z4886 u56 56) u76 76) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 Z1794 99),(R (R Z5584 u56 56) u120 120),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2576,Z6718,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z309 7),(R Z3984 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1123 u94 94),Z5204,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1925,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1925,Z1925⟩,⟨Z2771,Z6887,Z2771,Z2771⟩⟩,⟨⟨Z535,Z4453,Z535,Z535⟩,⟨(R (R Z1340 u92 92) u94 94),Z5366,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u121 Z2121 121),Z6000,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3071,Z7101,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z720 7),(R Z4775 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1584,Z5466,Z1584,Z1584⟩,⟨(R u126 Z2382 126),Z6316,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3446,Z7329,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3712,Z7852,(R u65 Z64 65)⟩,⟨(R u84 Z1008 84),Z4946,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1834,Z5634,Z1834,Z1834⟩,⟨Z2622,Z6751,Z2622,Z2622⟩⟩,⟨⟨(R u7 Z341 7),Z4076,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),(R Z5246 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1972,(R Z5806 u127 127),Z1972,Z1972⟩,⟨(R Z2850 u56 56),Z6914,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z602,Z4532,Z602,Z602⟩,⟨(R Z1390 u92 92),(R Z5402 u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u108 Z2177 108),Z6068,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7165,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z784,(R Z4800 u76 76),Z784,Z784⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5499,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2412,Z6408,Z2412,Z2412⟩,⟨Z3493,Z7426,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3776,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1047,Z4966,Z1047,Z1047⟩,⟨Z1857,Z5654,Z1857,Z1857⟩,⟨Z2674,Z6790,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z431 65),Z4228,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5294,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2955 121),Z6986,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z649 u79 79),(R (R Z4611 u56 56) u120 120),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u28 (R Z1419 u20 20) 28),Z5423,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨(R u99 Z2233 99),Z6152,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3337,Z7215,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z849 65),(R Z4838 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),Z5517,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6492,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3534,Z7541,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3606,Z7654,(R u1 Z13 1)⟩,⟨(R u84 Z903 84),(R Z4868 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1755,Z5562,Z1755,Z1755⟩,⟨(R u57 Z2521 57),Z6664,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z292,Z3833,Z292,Z292⟩,⟨(R (R Z1101 u30 30) u54 54),Z5027,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1902,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1902,Z1902⟩,⟨(R (R Z2744 u54 54) u61 61),Z6858,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z488 u76 76),Z4364,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1279 121),Z5332,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2081 u72 72) u120 120),(R Z5871 u127 127),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u57 Z3030 57),Z7056,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z696,(R (R Z4723 u56 56) u120 120),Z696,Z696⟩,⟨Z1557,(R (R Z5451 u56 56) u120 120),Z1557,Z1557⟩,⟨(R (R Z2318 u46 46) u61 61),Z6260,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3413,Z7291,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3670,Z7775,Z35⟩,⟨(R u84 Z948 84),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u99 Z1802 99),Z5596,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6728,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4008 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1128 u94 94),Z5215,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5776 u56 56) u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),Z6892,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z4464,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R u28 Z1347 28),Z5376,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u121 Z2128 121),Z6020,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7122,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z758,(R Z4779 u76 76),Z758,Z758⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5478 u56 56) u120 120),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u126 Z2390 126),Z6340,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3455,Z7364,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4950,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1844 u44 44),Z5639,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2646,Z6758,Z2646,Z2646⟩⟩,⟨⟨Z387,Z4100,Z387,Z387⟩,⟨(R u71 Z1167 71),Z5261,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1976,(R Z5813 u127 127),Z1976,Z1976⟩,⟨(R (R Z2873 u120 120) u127 127),Z6924,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z611,(R (R Z4544 u56 56) u120 120),Z611,Z611⟩,⟨(R u28 Z1395 28),Z5408,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R Z2212 u44 44),Z6092,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7179,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z4809 u76 76),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5504,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2418,Z6432,Z2418,Z2418⟩,⟨Z3501,Z7460,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3783,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1060,(R (R Z4976 u56 56) u120 120),Z1060,Z1060⟩,⟨(R u108 Z1861 108),(R Z5662 u127 127),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6803,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z453,(R Z4249 u127 127),Z453,Z453⟩,⟨(R u84 Z1213 84),(R (R Z5304 u56 56) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z5850 u56 56) u120 120),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2959 121),Z7014,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z653,Z4636,Z653,Z653⟩,⟨Z1464,(R (R Z5428 u56 56) u120 120),Z1464,Z1464⟩,⟨(R u108 Z2271 108),Z6176,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3355,Z7226,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z856 65),(R Z4845 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1717,Z5521,Z1717,Z1717⟩,⟨Z2463,Z6512,Z2463,Z2463⟩,⟨Z3548,Z7569,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3611,Z7676,(R u1 Z18 1)⟩,⟨Z908,(R Z4874 u76 76),Z908,Z908⟩,⟨Z1759,(R (R Z5569 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u121 Z2542 121),Z6680,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z296 u72 72),Z3841,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1106,(R (R Z5044 u56 56) u120 120),Z1106,Z1106⟩,⟨Z1911,(R (R Z5735 u56 56) u120 120),Z1911,Z1911⟩,⟨Z2755,Z6871,Z2755,Z2755⟩⟩,⟨⟨(R Z492 u76 76),Z4389,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 Z1290 28),Z5344,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u57 Z2089 57),Z5964,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),Z7065,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4740 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1566,Z5456,Z1566,Z1566⟩,⟨Z2336,Z6276,Z2336,Z2336⟩,⟨Z3422,Z7299,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3679,Z7786,(R u1 Z39 1)⟩,⟨Z961,(R (R (R Z4901 u56 56) u76 76) u120 120),Z961,Z961⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5607 u127 127),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2602,Z6739,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z332 71),(R Z4036 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),Z5222,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1953,(R (R Z5786 u56 56) u120 120),Z1953,Z1953⟩,⟨Z2825,Z6898,Z2825,Z2825⟩⟩,⟨⟨Z551,Z4487,Z551,Z551⟩,⟨Z1378,Z5380,Z1378,Z1378⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6032,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3198 126),Z7147,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z775,(R Z4791 u76 76),Z775,Z775⟩,⟨(R u28 Z1612 28),Z5484,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2401,Z6360,Z2401,Z2401⟩,⟨Z3470,Z7383,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3738,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4954,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u99 Z1848 99),(R (R Z5644 u56 56) u120 120),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u99 Z2655 99),Z6763,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4120 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),(R (R Z5274 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1987 7),(R (R Z5820 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2877 u127 127),Z6938,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z621,Z4564,Z621,Z621⟩,⟨(R u28 Z1401 28),(R Z5414 u127 127),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u108 (R u99 Z2220 99) 108),Z6112,(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,⟨Z3319,Z7185,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z817 1),(R Z4813 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5508 u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2427,Z6452,Z2427,Z2427⟩,⟨Z3517,Z7476,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3800,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1071,(R Z4990 u127 127),Z1071,Z1071⟩,⟨Z1871,(R Z5679 u127 127),Z1871,Z1871⟩,⟨Z2700,Z6820,Z2700,Z2700⟩⟩,⟨⟨Z461,Z4280,Z461,Z461⟩,⟨(R u57 Z1239 57),(R Z5309 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2041,(R Z5856 u127 127),Z2041,Z2041⟩,⟨(R u121 Z2963 121),Z7026,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4651,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5432,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2279 108),Z6192,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3373,Z7242,Z3373,Z3373⟩⟩,⟨⟨Z882,(R Z4852 u76 76),Z882,Z882⟩,⟨Z1726,Z5532,Z1726,Z1726⟩,⟨(R u108 Z2485 108),Z6532,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3569,Z7585,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,Z7699,(R u65 Z23 65)⟩,⟨Z917,(R (R (R Z4880 u56 56) u76 76) u120 120),Z917,Z917⟩,⟨Z1763,(R Z5580 u127 127),Z1763,Z1763⟩,⟨(R u121 Z2550 121),Z6712,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3868,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,(R Z5056 u127 127),Z1114,Z1114⟩,⟨Z1921,(R (R Z5744 u56 56) u120 120),Z1921,Z1921⟩,⟨Z2766,Z6883,Z2766,Z2766⟩⟩,⟨⟨Z514,(R (R Z4411 u56 56) u120 120),Z514,Z514⟩,⟨Z1322,(R (R Z5349 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u121 Z2112 121),Z5980,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3058 121),Z7074,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4747 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1578,Z5460,Z1578,Z1578⟩,⟨Z2346,Z6296,Z2346,Z2346⟩,⟨Z3428,Z7314,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3696,Z7834,(R u1 Z43 1)⟩,⟨(R u84 Z1000 84),Z4937,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z5622 u56 56) u120 120),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2611,Z6746,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4048 u76 76) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R Z5234 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1965,(R (R Z5799 u56 56) u120 120),Z1965,Z1965⟩,⟨Z2840,Z6908,Z2840,Z2840⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4504 u56 56) u120 120),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1386,Z5393,Z1386,Z1386⟩,⟨(R u108 Z2164 108),Z6048,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u64 Z3219 64),Z7158,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z780,(R (R (R Z4796 u56 56) u76 76) u120 120),Z780,Z780⟩,⟨(R u28 Z1623 28),(R (R Z5491 u56 56) u120 120),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2405,Z6384,Z2405,Z2405⟩,⟨Z3475,Z7403,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z159,Z3757,Z159,Z159⟩,⟨Z1038,Z4960,Z1038,Z1038⟩,⟨(R u108 (R u99 Z1852 99) 108),(R Z5649 u127 127),(R u108 (R u99 Z1852 99) 108),(R u108 (R u99 Z1852 99) 108)⟩,⟨Z2661,Z6780,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z424 65),Z4216,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1203 u20 20),Z5288,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2007 71),(R (R Z5832 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6965,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z632,(R Z4588 u127 127),Z632,Z632⟩,⟨(R u28 Z1410 28),Z5419,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u108 Z2225 108),Z6128,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3323,Z7200,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4825 u76 76) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5512,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2438,Z6472,Z2438,Z2438⟩,⟨Z3524,Z7509,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z247,Z3808,Z247,Z247⟩,⟨Z1075,Z5010,Z1075,Z1075⟩,⟨Z1888,(R Z5692 u127 127),Z1888,Z1888⟩,⟨(R u84 Z2707 84),Z6828,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z472,Z4313,Z472,Z472⟩,⟨(R u57 Z1254 57),Z5314,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2055 u56 56),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7038,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z679,(R Z4672 u127 127),Z679,Z679⟩,⟨(R Z1495 u94 94),Z5437,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6216,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3380,Z7264,Z3380,Z3380⟩⟩,⟨⟨(R Z888 u20 20),(R Z4860 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1741,Z5540,Z1741,Z1741⟩,⟨(R u108 Z2493 108),Z6584,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3583,Z7606,Z3583,Z3583⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3594,Z7622,(R u1 Z7 1)⟩,⟨Z899,(R (R (R Z4865 u56 56) u76 76) u120 120),Z899,Z899⟩,⟨Z1750,Z5551,Z1750,Z1750⟩,⟨(R u57 Z2509 57),Z6628,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z270,Z3824,Z270,Z270⟩,⟨Z1088,(R (R Z5018 u56 56) u120 120),Z1088,Z1088⟩,⟨Z1898,(R (R Z5699 u56 56) u120 120),Z1898,Z1898⟩,⟨Z2735,Z6854,Z2735,Z2735⟩⟩,⟨⟨Z485,Z4356,Z485,Z485⟩,⟨(R u121 Z1274 121),Z5323,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2067,(R Z5868 u127 127),Z2067,Z2067⟩,⟨(R u57 Z3021 57),Z7048,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z689,(R (R Z4711 u56 56) u120 120),Z689,Z689⟩,⟨Z1553,(R Z5442 u127 127),Z1553,Z1553⟩,⟨Z2295,Z6244,Z2295,Z2295⟩,⟨Z3388,Z7280,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,Z7721,(R u65 Z32 65)⟩,⟨Z943,(R (R Z4888 u76 76) u127 127),Z943,Z943⟩,⟨(R u99 Z1796 99),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6723,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z310 7),(R Z3988 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1124 u94 94),(R Z5207 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1928,(R Z5752 u127 127),Z1928,Z1928⟩,⟨(R u126 Z2803 126),Z6888,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z4455,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1341,(R (R Z5370 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u121 Z2123 121),Z6006,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u28 Z3089 28) 64),Z7110,(R u64 (R u28 Z3089 28) 64),(R u64 (R u28 Z3089 28) 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4776 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1600 u79 79),(R (R Z5470 u56 56) u120 120),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u126 Z2384 126),Z6326,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3447,Z7337,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3713,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1009 84),Z4947,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1837,(R (R Z5635 u56 56) u120 120),Z1837,Z1837⟩,⟨(R Z2634 u35 35),Z6752,(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨(R u7 Z342 7),Z4084,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R (R Z5255 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1973,(R (R Z5808 u56 56) u120 120),Z1973,Z1973⟩,⟨Z2863,Z6919,Z2863,Z2863⟩⟩,⟨⟨Z603,Z4540,Z603,Z603⟩,⟨(R Z1391 u92 92),Z5404,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2187,Z6078,Z2187,Z2187⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7171,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z800,(R Z4801 u76 76),Z800,Z800⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5500 u56 56) u120 120),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2413,Z6416,Z2413,Z2413⟩,⟨Z3495,Z7428,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3778,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1048,Z4968,Z1048,Z1048⟩,⟨(R u108 Z1858 108),Z5655,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2680,Z6791,Z2680,Z2680⟩⟩,⟨⟨Z436,Z4236,Z436,Z436⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5295 u56 56) u120 120),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u71 Z2018 71),(R (R Z5840 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),Z7003,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z650,(R (R Z4612 u56 56) u120 120),Z650,Z650⟩,⟨(R u28 (R Z1420 u20 20) 28),Z5425,(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨(R u99 Z2235 99),Z6160,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3351,Z7218,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z851 65),(R Z4839 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,(R (R Z5518 u56 56) u120 120),Z1712,Z1712⟩,⟨(R (R Z2453 u79 79) u127 127),Z6500,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3545,Z7552,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3608,Z7661,(R u1 Z15 1)⟩,⟨(R u84 Z904 84),(R Z4869 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1756,(R (R Z5563 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u121 Z2535 121),Z6666,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z293,Z3837,Z293,Z293⟩,⟨(R (R Z1102 u30 30) u54 54),Z5032,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1903,(R (R Z5714 u56 56) u120 120),Z1903,Z1903⟩,⟨Z2749,Z6860,Z2749,Z2749⟩⟩,⟨⟨(R Z489 u76 76),Z4369,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 Z1280 121),Z5336,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R (R Z5872 u56 56) u120 120) u127 127),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u57 Z3031 57),Z7059,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4724 u56 56) u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1560,Z5452,Z1560,Z1560⟩,⟨(R (R Z2319 u46 46) u61 61),Z6264,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3415,Z7294,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3671,Z7782,(R u1 Z36 1)⟩,⟨(R u84 Z950 84),(R (R (R Z4898 u56 56) u76 76) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u99 Z1803 99),(R Z5597 u127 127),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2590,Z6731,Z2590,Z2590⟩⟩,⟨⟨(R u7 Z317 7),(R Z4016 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,Z5218,Z1129,Z1129⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5778 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2816 126),Z6893,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z547,Z4472,Z547,Z547⟩,⟨(R u28 Z1349 28),Z5377,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2131,Z6024,Z2131,Z2131⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7127,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z765,(R Z4780 u76 76),Z765,Z765⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5480 u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u126 Z2391 126),Z6348,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3456,Z7367,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z4951 u127 127),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u99 Z1845 99),(R (R Z5640 u56 56) u120 120),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u99 Z2647 99),Z6759,(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨(R u1 Z389 1),Z4108,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),Z5264,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1977,(R (R Z5814 u56 56) u120 120),Z1977,Z1977⟩,⟨(R Z2874 u120 120),Z6926,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z615,Z4556,Z615,Z615⟩,⟨(R u28 Z1397 28),(R (R Z5409 u56 56) u120 120),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R Z2213 u35 35) u44 44),Z6100,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7180,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z4810 u56 56) u76 76) u120 120),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨Z1659,(R Z5505 u127 127),Z1659,Z1659⟩,⟨Z2423,Z6440,Z2423,Z2423⟩,⟨Z3503,Z7462,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3784,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1064,(R Z4978 u127 127),Z1064,Z1064⟩,⟨(R u108 Z1862 108),(R (R Z5669 u56 56) u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2692 u20 20) u56 56),Z6810,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z456,(R Z4252 u127 127),Z456,Z456⟩,⟨(R u84 Z1219 84),Z5305,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2023 71),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2960 121),Z7022,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z654,(R (R Z4639 u56 56) u120 120),Z654,Z654⟩,⟨(R (R Z1469 u30 30) u61 61),Z5429,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2273 108),Z6180,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3357,Z7229,Z3357,Z3357⟩⟩,⟨⟨Z859,(R (R (R Z4846 u56 56) u76 76) u120 120),Z859,Z859⟩,⟨Z1720,Z5524,Z1720,Z1720⟩,⟨(R u64 Z2464 64),Z6516,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3550,Z7572,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,Z7677,(R u65 Z20 65)⟩,⟨Z909,(R (R Z4875 u76 76) u127 127),Z909,Z909⟩,⟨Z1760,(R (R Z5574 u56 56) u120 120),Z1760,Z1760⟩,⟨(R u121 Z2544 121),Z6688,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z297 u72 72),Z3854,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1108,(R Z5046 u127 127),Z1108,Z1108⟩,⟨Z1914,(R Z5737 u127 127),Z1914,Z1914⟩,⟨Z2757,Z6872,Z2757,Z2757⟩⟩,⟨⟨Z493,Z4392,Z493,Z493⟩,⟨(R u28 Z1291 28),Z5345,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u57 Z2091 57),Z5968,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3046 121),Z7067,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4743 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1569,Z5457,Z1569,Z1569⟩,⟨Z2342,Z6284,Z2342,Z2342⟩,⟨Z3424,Z7301,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,Z7790,(R u1 Z40 1)⟩,⟨(R Z969 u67 67),(R (R (R (R Z4902 u56 56) u76 76) u120 120) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5614 u56 56) u120 120),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2607,Z6740,Z2607,Z2607⟩⟩,⟨⟨(R (R (R u71 (R Z333 u67 67) 71) u72 72) u79 79),(R (R (R Z4037 u56 56) u76 76) u120 120),(R (R (R u71 (R Z333 u67 67) 71) u72 72) u79 79),(R (R (R u71 (R Z333 u67 67) 71) u72 72) u79 79)⟩,⟨(R u7 Z1139 7),Z5224,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1954,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1954,Z1954⟩,⟨Z2836,Z6899,Z2836,Z2836⟩⟩,⟨⟨(R u28 Z552 28),Z4488,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1379,(R Z5381 u127 127),Z1379,Z1379⟩,⟨(R (R Z2160 u44 44) u58 58),Z6036,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3204 126),Z7149,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z776,(R Z4793 u76 76),Z776,Z776⟩,⟨(R u64 (R u28 Z1613 28) 64),(R (R Z5485 u56 56) u120 120),(R u64 (R u28 Z1613 28) 64),(R u64 (R u28 Z1613 28) 64)⟩,⟨Z2402,Z6368,Z2402,Z2402⟩,⟨Z3471,Z7385,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3739,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z4955,Z1023,Z1023⟩,⟨(R u108 (R u99 Z1849 99) 108),(R Z5646 u127 127),(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨(R u99 Z2656 99),Z6764,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u65 Z418 65),Z4197,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),Z5283,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1992 7),(R Z5822 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),Z6940,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z623,Z4576,Z623,Z623⟩,⟨(R u28 Z1404 28),(R (R Z5415 u56 56) u120 120),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u108 Z2222 108),Z6116,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3320,Z7193,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z823 1),(R Z4818 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),Z5509,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2428,Z6460,Z2428,Z2428⟩,⟨Z3519,Z7495,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3801,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1072,(R Z5001 u127 127),Z1072,Z1072⟩,⟨Z1876,Z5680,Z1876,Z1876⟩,⟨(R u84 Z2701 84),Z6821,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z462,(R (R Z4303 u56 56) u120 120),Z462,Z462⟩,⟨(R u57 Z1242 57),(R (R Z5310 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2052,(R (R Z5857 u56 56) u120 120),Z2052,Z2052⟩,⟨(R u121 Z2964 121),Z7028,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4659,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1484,Z5433,Z1484,Z1484⟩,⟨(R u108 Z2280 108),Z6200,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3375,Z7245,Z3375,Z3375⟩⟩,⟨⟨Z884,(R Z4853 u76 76),Z884,Z884⟩,⟨Z1729,Z5534,Z1729,Z1729⟩,⟨(R u108 Z2487 108),Z6572,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3570,Z7599,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3653,Z7706,(R u65 Z28 65)⟩,⟨Z932,(R Z4881 u76 76),Z932,Z932⟩,⟨Z1764,(R (R Z5581 u56 56) u120 120),Z1764,Z1764⟩,⟨(R u121 Z2551 121),Z6713,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3875,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1115,Z5193,Z1115,Z1115⟩,⟨Z1922,(R Z5746 u127 127),Z1922,Z1922⟩,⟨Z2767,Z6884,Z2767,Z2767⟩⟩,⟨⟨Z515,(R (R Z4412 u56 56) u120 120),Z515,Z515⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5351 u127 127),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u121 Z2115 121),Z5984,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),Z7076,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1579,(R (R Z5461 u56 56) u120 120),Z1579,Z1579⟩,⟨Z2347,Z6300,Z2347,Z2347⟩,⟨Z3441,Z7317,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,Z7835,(R u1 Z45 1)⟩,⟨(R u84 Z1002 84),Z4939,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1818,(R Z5624 u127 127),Z1818,Z1818⟩,⟨Z2612,Z6747,Z2612,Z2612⟩⟩,⟨⟨(R u7 Z338 7),Z4056,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),Z5239,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1966,(R Z5801 u127 127),Z1966,Z1966⟩,⟨Z2842,Z6909,Z2842,Z2842⟩⟩,⟨⟨(R u28 Z560 28),Z4520,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1387,(R (R Z5394 u56 56) u120 120),Z1387,Z1387⟩,⟨(R u108 Z2166 108),Z6052,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u64 Z3220 64),Z7160,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z781,(R Z4797 u76 76),Z781,Z781⟩,⟨(R u64 (R u28 Z1625 28) 64),(R Z5493 u127 127),(R u64 (R u28 Z1625 28) 64),(R u64 (R u28 Z1625 28) 64)⟩,⟨Z2407,Z6392,Z2407,Z2407⟩,⟨Z3488,Z7405,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3759,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1041,Z4961,Z1041,Z1041⟩,⟨(R u108 (R u99 Z1853 99) 108),(R (R Z5650 u56 56) u120 120),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨Z2666,Z6784,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z427 65),Z4220,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1204 u20 20) u56 56),(R (R Z5289 u56 56) u120 120),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5833,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2950 121),Z6968,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z635,Z4592,Z635,Z635⟩,⟨(R u28 Z1413 28),Z5420,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u99 Z2226 99),Z6136,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3324,Z7206,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z843 65),(R Z4826 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5513,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2449 u79 79),Z6476,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3527,Z7516,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z259,Z3809,Z259,Z259⟩,⟨Z1076,Z5013,Z1076,Z1076⟩,⟨Z1893,Z5693,Z1893,Z1893⟩,⟨(R u84 Z2708 84),Z6833,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨Z473,Z4316,Z473,Z473⟩,⟨(R u121 Z1265 121),Z5317,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2056 u56 56),(R (R Z5863 u56 56) u120 120),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7041,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z680,(R (R Z4683 u56 56) u120 120),Z680,Z680⟩,⟨(R Z1496 u94 94),Z5438,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6224,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3382,Z7266,Z3382,Z3382⟩⟩,⟨⟨(R u84 Z891 84),(R Z4861 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1743,Z5542,Z1743,Z1743⟩,⟨Z2495,Z6592,Z2495,Z2495⟩,⟨Z3585,Z7607,Z3585,Z3585⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39245 ok39245)
