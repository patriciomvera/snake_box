import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s27060 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85771236081692) (lf 90117) (lf 90117)) (node (lf 1315106069256880132) (lf 1144037462198173792) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8412670170696942895236) (lf 1053965466160939104) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 58830516477995)) (node (node (lf 1155211) (lf 1144016569262653498) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 9371954894725486215220) (lf 3154468903) (lf 3154468903)) (node (lf 42336231399437) (lf 909828288926007304) (lf 42336231399437) (lf 42336231399437)) (lf 15168323762)) (node (node (lf 12013707411) (lf 6862999529118679597084) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680279) (lf 864793391090106426) (lf 34638307680279) (lf 34638307680279)) (node (lf 14295916691) (lf 7305631310497920057364) (lf 14295916691) (lf 14295916691)) (lf 3277089)) (node (node (lf 1279039888305586188) (lf 1053928082765594652) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 140200551833759) (lf 8633995070778330677320) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114603743) (lf 7453250307880231714852) (lf 17114603743) (lf 17114603743)) (lf 3277145))) (node (node (node (lf 1597575) (lf 131952939163760) (lf 1597575) (lf 1597575)) (node (lf 12282355879) (lf 819754096281436212) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453701) (lf 5682227753418909384712) (lf 44535120453701) (lf 44535120453701)) (lf 62129856929839)) (node (node (lf 253969) (lf 1008916277022687304) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 8412553067204515938358) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 5534689831825006821388) (lf 6375989323) (lf 6375989323)) (lf 1720444884026638398)) (node (node (lf 117110136348821) (lf 8264961085922410414108) (lf 117110136348821) (lf 117110136348821)) (node (lf 855784546461073558) (lf 9371900854828492554298) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14967005383) (lf 1071957876316946452) (lf 14967005383) (lf 14967005383)) (lf 3211569)) (node (node (lf 6375596055) (lf 918834391085056054) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389089) (lf 9371927884122838220872) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025113761) (lf 7453376409769309945894) (lf 123710025113761) (lf 123710025113761)) (lf 3457381))) (node (node (node (lf 4630683653) (lf 1026919680415924276) (lf 4630683653) (lf 4630683653)) (node (lf 101166882275492) (lf 8855301945472603127860) (lf 101166882275492) (lf 101166882275492)) (node (lf 5436416009) (lf 675614717875765256) (lf 5436416009) (lf 5436416009)) (lf 16040943791)) (node (node (lf 1302663) (lf 1080980468130512980) (lf 1302663) (lf 1302663)) (node (lf 132503030833297) (lf 8855337975369133785142) (lf 132503030833297) (lf 132503030833297)) (node (lf 44535523156041) (lf 7453160222693544607756) (lf 44535523156041) (lf 44535523156041)) (lf 3178761)) (node (node (lf 188437) (lf 8412580074508629049372) (lf 188437) (lf 188437)) (node (lf 855786745484361882) (lf 8043681241621995257920) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 794697) (lf 7010483408616565243930) (lf 794697) (lf 794697)) (lf 3522875)) (node (node (lf 35736342732817) (lf 105564659974208) (lf 35736342732817) (lf 35736342732817)) (node (lf 14161633475) (lf 8855392030659290234956) (lf 14161633475) (lf 14161633475)) (node (lf 15772442787) (lf 909828291610361904) (lf 15772442787) (lf 15772442787)) (lf 3457393))) (node (node (node (lf 581639) (lf 1080963975456096310) (lf 581639) (lf 581639)) (node (lf 8633859947400709554314) (lf 8043735278220454035508) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99739700883462732043010058) (lf 720650714149552136) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16175186128)) (node (node (lf 5436219409) (lf 1080992562489983082) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 9371927874227233570870) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353741) (lf 936849886958714892) (lf 132506252353741) (lf 132506252353741)) (lf 3326223)) (node (node (lf 120407194837147) (lf 8043735265026314502172) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956079) (lf 981890279936835648) (lf 69823350956079) (lf 69823350956079)) (node (lf 120410617757850) (lf 7453250305681208459296) (lf 120410617757850) (lf 120410617757850)) (lf 3260743)) (node (node (lf 2617548835) (lf 1080976072298594380) (lf 2617548835) (lf 2617548835)) (node (lf 125907571876035) (lf 8855464092651374805076) (lf 125907571876035) (lf 125907571876035)) (node (lf 15235342503) (lf 1071961172301643838) (lf 15235342503) (lf 15235342503)) (lf 3473789)))) (node (node (node (node (lf 155659) (lf 105564660129856) (lf 155659) (lf 155659)) (node (lf 12148121765) (lf 1080992564973011050) (lf 12148121765) (lf 12148121765)) (node (lf 12027628456416746422278) (lf 8855491123045232099428) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 131407411962059)) (node (node (lf 1155085) (lf 1026926277485690944) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 9371972909123995729972) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 7231979435594699227144) (lf 112713566560397) (lf 112713566560397)) (lf 958517)) (node (node (lf 14161207443) (lf 7822230220953321111580) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 8265042167208377647162) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569923) (lf 7453232284685629177876) (lf 14698569923) (lf 14698569923)) (lf 3162407)) (node (node (lf 88521223348365) (lf 819754099771097140) (lf 88521223348365) (lf 88521223348365)) (node (lf 9371810785588751483038) (lf 8043735289215570313288) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 14967070927) (lf 828759099599880230) (lf 14967070927) (lf 14967070927)) (lf 3490139))) (node (node (node (lf 1335443) (lf 139649520590974) (lf 1335443) (lf 1335443)) (node (lf 12282355879) (lf 7822257255745224917044) (lf 12282355879) (lf 12282355879)) (node (lf 5436416071) (lf 828743704423596040) (lf 5436416071) (lf 5436416071)) (lf 13503584176538449985582)) (node (node (lf 385055) (lf 109960223457352) (lf 385055) (lf 385055)) (node (lf 1369155862660497424) (lf 7379562420672666271798) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 7449862223) (lf 6124985642184786214924) (lf 7449862223) (lf 7449862223)) (lf 17114579134)) (node (node (lf 954862087519248530) (lf 9371765730346996776988) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105565532897460) (lf 8634085135074296856634) (lf 105565532897460) (lf 105565532897460)) (node (lf 14899888326) (lf 720658410730946582) (lf 14899888326) (lf 14899888326)) (lf 3375413)) (node (node (lf 12819112095) (lf 1026920782142144566) (lf 12819112095) (lf 12819112095)) (node (lf 12953460897) (lf 1008916275747618888) (lf 12953460897) (lf 12953460897)) (node (lf 123709957996704) (lf 8781559997477323096102) (lf 123709957996704) (lf 123709957996704)) (lf 3342697))) (node (node (node (lf 11074084997) (lf 1080962875944468532) (lf 11074084997) (lf 11074084997)) (node (lf 101166882259080) (lf 7822320306140008218676) (lf 101166882259080) (lf 101166882259080)) (node (lf 110514274869385) (lf 6272586614173472079880) (lf 110514274869385) (lf 110514274869385)) (lf 17114718383)) (node (node (lf 1695903) (lf 1026940571136852058) (lf 1695903) (lf 1695903)) (node (lf 8855301943827497320592) (lf 8855355989767643299894) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 101553310987325458780586000) (lf 7305604284502109274124) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3326217)) (node (node (lf 2214764553) (lf 7527172387765978988572) (lf 2214764553) (lf 2214764553)) (node (lf 1532061) (lf 900825486644019264) (lf 1532061) (lf 1532061)) (node (lf 1794139) (lf 828753601236353050) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 87046201075363972919820304) (lf 981894681473007688) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042021443) (lf 8855446073854818779212) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731139018789) (lf 909831590682116158) (lf 57731139018789) (lf 57731139018789)) (lf 3252619))) (node (node (node (lf 1630343) (lf 954865384644313146) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 8855392017465150701620) (lf 97318390292645) (lf 97318390292645)) (node (lf 113813212455107) (lf 7010510420318724866056) (lf 113813212455107) (lf 113813212455107)) (lf 16174940336)) (node (node (lf 14026940557) (lf 139647305891960) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461703204) (lf 9371954895824997842998) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 132505178546321) (lf 5903651739295679725588) (lf 132505178546321) (lf 132505178546321)) (lf 3162395)) (node (node (lf 6862900449933387776138) (lf 8855392004271011168284) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96114251527134608588390430) (lf 9371954901322555981888) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825498701915) (lf 792721502327144480) (lf 69825498701915) (lf 69825498701915)) (lf 3244363)) (node (node (lf 11476967587) (lf 1008922876307046484) (lf 11476967587) (lf 11476967587)) (node (lf 117111747322053) (lf 9371999948313946046548) (lf 117111747322053) (lf 117111747322053)) (lf 15168225446) (lf 3383707)))) (node (node (node (node (lf 548899) (lf 116559776407636) (lf 548899) (lf 548899)) (node (lf 15369281669) (lf 6863008549512073887796) (lf 15369281669) (lf 15369281669)) (node (lf 13490512067) (lf 1080992561483350122) (lf 13490512067) (lf 13490512067)) (lf 130857656139978)) (node (node (lf 9887797112474236461066) (lf 105562445381696) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12819243183) (lf 1080962874669400116) (lf 12819243183) (lf 12819243183)) (node (lf 112713499443340) (lf 7305793433487435923464) (lf 112713499443340) (lf 112713499443340)) (lf 8121147497)) (node (node (lf 1220629) (lf 8855247889082935050268) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 900822188109135930) (lf 105015777091735) (lf 105015777091735)) (node (lf 5704818709) (lf 828759098391920660) (lf 5704818709) (lf 5704818709)) (lf 3309863)) (node (node (lf 1302559) (lf 1008905284121002036) (lf 1302559) (lf 1302559)) (node (lf 35738356162593) (lf 8855392028460266979400) (lf 35738356162593) (lf 35738356162593)) (node (lf 17114587295) (lf 891813892429758502) (lf 17114587295) (lf 17114587295)) (lf 3277151))) (node (node (node (lf 1089541) (lf 864790093830291508) (lf 1089541) (lf 1089541)) (node (lf 12416589991) (lf 8855274923874838855732) (lf 12416589991) (lf 12416589991)) (node (lf 4899528713) (lf 6272568599774962565128) (lf 4899528713) (lf 4899528713)) (lf 132507192090799)) (node (node (lf 1187979) (lf 1144024265844047944) (lf 1187979) (lf 1187979)) (node (lf 132503030849709) (lf 8412580088802280210486) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040730831) (lf 7010429357724455305228) (lf 16040730831) (lf 16040730831)) (lf 3252619)) (node (node (lf 1237015) (lf 8264979100320919928860) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629418) (lf 1026922977675739194) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122059885166742) (lf 7453277321781414592534) (lf 122059885166742) (lf 122059885166742)) (lf 3359031)) (node (node (lf 14966579355) (lf 900822191598796858) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 1026930674257133640) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 1071957877793341482) (lf 1876195) (lf 1876195)) (lf 3457387))) (node (node (node (lf 13221601413) (lf 1144013270727770164) (lf 13221601413) (lf 13221601413)) (node (lf 10994520702000933650442) (lf 8633977045384704884788) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 936859236700815496) (lf 7305604282303086018568) (lf 936859236700815496) (lf 936859236700815496)) (lf 62129856913457)) (node (node (lf 1140957193) (lf 1144034161180262490) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 8412670160794827784246) (lf 3959873587) (lf 3959873587)) (node (lf 114912858317001) (lf 7010483400919983849484) (lf 114912858317001) (lf 114912858317001)) (lf 3260685)) (node (node (lf 1269787) (lf 8412616103305648078876) (lf 1269787) (lf 1269787)) (node (lf 1482925) (lf 8043735284817523802176) (lf 1482925) (lf 1482925)) (node (lf 1558297154224275482) (lf 909828290133966874) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3473729)) (node (node (lf 123708011454621) (lf 1080973873275338824) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042086981) (lf 9372026965513663807564) (lf 55531042086981) (lf 55531042086981)) (node (lf 125909316706469) (lf 114361558171728) (lf 125909316706469) (lf 125909316706469)) (lf 3449251))) (node (node (node (lf 13490004101) (lf 1026922978950807610) (lf 13490004101) (lf 13490004101)) (node (lf 11879686285) (lf 8412697181293080428596) (lf 11879686285) (lf 11879686285)) (node (lf 129207314800843) (lf 7010528434717234380808) (lf 129207314800843) (lf 129207314800843)) (lf 974899)) (node (node (lf 11879587985) (lf 900814493943660572) (lf 11879587985) (lf 11879587985)) (node (lf 12148170917) (lf 9372026953419035902006) (lf 12148170917) (lf 12148170917)) (node (lf 8855378520966094717072) (lf 7010456383720266088468) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3293467)) (node (node (lf 1286173) (lf 8412724189696705167388) (lf 1286173) (lf 1286173)) (node (lf 106115691372703) (lf 1053947873974894656) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825364451359) (lf 7453340377673756033056) (lf 69825364451359) (lf 69825364451359)) (lf 3178833)) (node (node (lf 12013854883) (lf 1144030865128407124) (lf 12013854883) (lf 12013854883)) (node (lf 117111478853765) (lf 8412724223781565628506) (lf 117111478853765) (lf 117111478853765)) (lf 62129454227529) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 123156846174304) (lf 1204357) (lf 1204357)) (node (lf 1324083581831888902) (lf 8043600170231632674868) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 1646791) (lf 855771897982861344) (lf 1646791) (lf 1646791)) (lf 1071985919098699946)) (node (node (lf 7526974222789667537028) (lf 954873081494143048) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 7527109351664846848054) (lf 16040452267) (lf 16040452267)) (node (lf 5436465223) (lf 891787499989942280) (lf 5436465223) (lf 5436465223)) (lf 69826438225983)) (node (node (lf 46732801187861) (lf 7084369465202851627036) (lf 46732801187861) (lf 46732801187861)) (node (lf 855785096552530086) (lf 918836586618650682) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14295908500) (lf 882806691967041556) (lf 14295908500) (lf 14295908500)) (lf 3244331)) (node (node (lf 2080595991) (lf 98967590207540) (lf 2080595991) (lf 2080595991)) (node (lf 175926222913568) (lf 8412697192288196706376) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510338081) (lf 101166210678822) (lf 6510338081) (lf 6510338081)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 900818890849321012) (lf 1409392645) (lf 1409392645)) (node (lf 11879620745) (lf 7822284277342989189172) (lf 11879620745) (lf 11879620745)) (node (lf 44535120437257) (lf 7231799291609604079624) (lf 44535120437257) (lf 44535120437257)) (lf 140203907735759)) (node (node (lf 1695889) (lf 1080976070084001868) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 7822320307239519846454) (lf 11879686289) (lf 11879686289)) (node (lf 14966972615) (lf 7674512144379207122956) (lf 14966972615) (lf 14966972615)) (lf 3449251)) (node (node (lf 12282224791) (lf 7379562406379015110684) (lf 12282224791) (lf 12282224791)) (node (lf 105015911276715) (lf 9372026955618059157562) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120868937) (lf 7453340372176197894166) (lf 8120868937) (lf 8120868937)) (lf 3359035)) (node (node (lf 1318945) (lf 918839888643194944) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 9371999941716876279880) (lf 13624713411) (lf 13624713411)) (node (lf 1925347) (lf 7453376411968333201450) (lf 1925347) (lf 1925347)) (lf 3309935))) (node (node (node (lf 7231862348606289805445) (lf 900819990092513334) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129204361732267) (lf 7822338320538517733428) (lf 129204361732267) (lf 129204361732267)) (node (lf 114362699776136) (lf 828750301493461000) (lf 114362699776136) (lf 114362699776136)) (lf 1657386792662138928)) (node (node (lf 3288473609) (lf 123154362990688) (lf 3288473609) (lf 3288473609)) (node (lf 12148170899) (lf 9371900852629469298742) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353743) (lf 7453232280287582666764) (lf 132506252353743) (lf 132506252353743)) (lf 3211535)) (node (node (lf 50031738707987) (lf 7822338307344378200092) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564735) (lf 954868682172563520) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 909811794104107034) (lf 122610245001371) (lf 122610245001371)) (lf 3227973)) (node (node (lf 1008911880453079196) (lf 981896880496263244) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 97926681115941660810297348) (lf 8855446078252865290324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 125909249589412) (lf 7674737351848366751806) (lf 125909249589412) (lf 125909249589412)) (lf 3375485))) (node (node (node (lf 106507) (lf 1080966174479351866) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 8412724202890844700724) (lf 3288719403) (lf 3288719403)) (node (lf 8634058124478159274122) (lf 7453277314084833198088) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 13651122103079349665842)) (node (node (lf 1812111379) (lf 1080958479038808092) (lf 1812111379) (lf 1812111379)) (node (lf 12416622741) (lf 8043645209526441345082) (lf 12416622741) (lf 12416622741)) (node (lf 6107603027) (lf 6272613642368306118676) (lf 6107603027) (lf 6107603027)) (lf 3440925)) (node (node (lf 18143888187405) (lf 8855464061865049227292) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551866551) (lf 7822338331533634011208) (lf 140200551866551) (lf 140200551866551)) (node (lf 12913288357382577569822) (lf 8781587015776552484896) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3342673)) (node (node (lf 8338730055520019054755) (lf 119858311135322) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182341) (lf 8855491117547673960538) (lf 125908377182341) (lf 125908377182341)) (lf 1621361844068098120) (lf 900805696709787676))))) (node (node (node (node (node (lf 155653) (lf 98967590363188) (lf 155653) (lf 155653)) (node (lf 12148056227) (lf 1080989266438127716) (lf 12148056227) (lf 12148056227)) (node (lf 8412670172895966150788) (lf 1080987063925211232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1630363545429098570)) (node (node (lf 1269899) (lf 900825487650652224) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 8634103146174271488052) (lf 4228243499) (lf 4228243499)) (node (lf 44535388872717) (lf 999900281473581064) (lf 44535388872717) (lf 44535388872717)) (lf 991349)) (node (node (lf 14161191059) (lf 7084360458003596869660) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 7527172404258653405242) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794259) (lf 7453205263087864905748) (lf 1794259) (lf 1794259)) (lf 3326241)) (node (node (lf 88521223397525) (lf 1080949680529866780) (lf 88521223397525) (lf 88521223397525)) (node (lf 7084410014100092207262) (lf 8855355999663247949896) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321375) (lf 855785095276511268) (lf 15101321375) (lf 15101321375)) (lf 3359067))) (node (node (node (lf 1204363) (lf 131952938975243) (lf 1204363) (lf 1204363)) (node (lf 1433767) (lf 9371765743541136310324) (lf 1433767) (lf 1433767)) (node (lf 4899528773) (lf 7010393326728413020168) (lf 4899528773) (lf 4899528773)) (lf 69826572574767)) (node (node (lf 647185) (lf 1026930675532202056) (lf 647185) (lf 647185)) (node (lf 62126769446959) (lf 8855274924974350483510) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449731147) (lf 5682263784414951669772) (lf 7449731147) (lf 7449731147)) (lf 140203773386943)) (node (node (lf 117110136283269) (lf 8412535038512355262492) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639157) (lf 8412697184591615311930) (lf 12416639157) (lf 12416639157)) (node (lf 14967005335) (lf 828747003898052630) (lf 14967005335) (lf 14967005335)) (lf 3244337)) (node (node (lf 6375858207) (lf 954863188104085558) (lf 6375858207) (lf 6375858207)) (node (lf 106115691323553) (lf 8412724213885960978504) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101313232) (lf 7674755353052736733222) (lf 15101313232) (lf 15101313232)) (lf 3539301))) (node (node (node (lf 4630814725) (lf 1053941278180196404) (lf 4630814725) (lf 4630814725)) (node (lf 96768164659336) (lf 864790092555223092) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729796874249) (lf 5903651732698609958920) (lf 57729796874249) (lf 57729796874249)) (lf 140203773485263)) (node (node (lf 1433735) (lf 116557561659476) (lf 1433735) (lf 1433735)) (node (lf 12953460881) (lf 900819989085880374) (lf 12953460881) (lf 12953460881)) (node (lf 62127843418185) (lf 6272586616372495335436) (lf 62127843418185) (lf 62127843418185)) (lf 3211529)) (node (node (lf 2214780937) (lf 8855301932278463594524) (lf 2214780937) (lf 2214780937)) (node (lf 1581243) (lf 8265042170506912530496) (lf 1581243) (lf 1581243)) (node (lf 991329) (lf 7305631313796454940698) (lf 991329) (lf 991329)) (lf 3211583)) (node (node (lf 53330676293661) (lf 1144019870012129344) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 954875279242330188) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 7453340386469849055280) (lf 1876069) (lf 1876069)) (lf 3482023))) (node (node (node (lf 1122439) (lf 100064887242806) (lf 1122439) (lf 1122439)) (node (lf 8633913991695816810634) (lf 8265096207105371308084) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99740291179273090748661770) (lf 7010501413119470108680) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175186096)) (node (node (lf 9731940489) (lf 1080992562758418538) (lf 9731940489) (lf 9731940489)) (node (lf 12550824083) (lf 8412724203990356328502) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556881) (lf 101164465848332) (lf 123709085556881) (lf 123709085556881)) (lf 3227927)) (node (node (lf 120407194820755) (lf 8265096193911231774748) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823350956063) (lf 8412724209487914467392) (lf 69823350956063) (lf 69823350956063)) (node (lf 999919527894007962) (lf 828759099197227040) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293511)) (node (node (lf 2885984291) (lf 112161729740876) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 1026937271326900308) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040648871) (lf 936857581124190278) (lf 16040648871) (lf 16040648871)) (lf 3506557)))) (node (node (node (node (lf 286731) (lf 109962706640968) (lf 286731) (lf 286731)) (node (lf 15369347237) (lf 131952939040880) (lf 15369347237) (lf 15369347237)) (node (lf 1468213065706651654) (lf 1053967665184194660) (lf 1468213065706651654) (lf 1468213065706651654)) (lf 131407411962027)) (node (node (lf 9887580933094851559428) (lf 1053947875249963072) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7449600047) (lf 8855491096656953032756) (lf 7449600047) (lf 7449600047)) (node (lf 114912724033677) (lf 7305766411889671651336) (lf 114912724033677) (lf 114912724033677)) (lf 8523817079)) (node (node (lf 12013756563) (lf 8043591149838238384156) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 8412616119798322495546) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698569875) (lf 8781397857995132813332) (lf 14698569875) (lf 14698569875)) (lf 3211559)) (node (node (lf 10805813397) (lf 900818893063913524) (lf 10805813397) (lf 10805813397)) (node (lf 9371810785588483047582) (lf 8265096218100487585864) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114587355) (lf 7453277330577507614758) (lf 17114587355) (lf 17114587355)) (lf 3162463))) (node (node (node (lf 1597587) (lf 819754097556504628) (lf 1597587) (lf 1597587)) (node (lf 11879637157) (lf 8043618184630142189620) (lf 11879637157) (lf 11879637157)) (node (lf 57729796874311) (lf 7010429355525432049672) (lf 57729796874311) (lf 57729796874311)) (lf 16175194347)) (node (node (lf 647199) (lf 109959216431115) (lf 647199) (lf 647199)) (node (lf 11216124835161333678096) (lf 7527136373262611120182) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14027448523) (lf 6272559594774731063308) (lf 14027448523) (lf 14027448523)) (lf 3187075)) (node (node (lf 954862087049461892) (lf 7084387479601361141788) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1531963) (lf 8855446063959214129210) (lf 1531963) (lf 1531963)) (node (lf 14899888278) (lf 828753600967917590) (lf 14899888278) (lf 14899888278)) (lf 3391797)) (node (node (lf 14966595743) (lf 1080963977670688822) (lf 14966595743) (lf 14966595743)) (node (lf 106115288670369) (lf 9371954905720602493000) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101198496) (lf 7453277332776530870314) (lf 15101198496) (lf 15101198496)) (lf 3359083))) (node (node (node (lf 13221568645) (lf 98964099989511) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 8043681235024925491252) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 6493947543058389352456) (lf 114912455614601) (lf 114912455614601)) (lf 9372026984762365821102)) (node (node (lf 1695919) (lf 1080983766396960858) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 9371864823832450269238) (lf 1466419) (lf 1466419)) (node (lf 101553901283135817486237712) (lf 7453178237092054122508) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3178765)) (node (node (lf 270357) (lf 7822320292945868685340) (lf 270357) (lf 270357)) (node (lf 1581237) (lf 9371846814931498893376) (lf 1581237) (lf 1581237)) (node (lf 52232909905947) (lf 7453232287984164061210) (lf 52232909905947) (lf 52232909905947)) (lf 3375425)) (node (node (lf 123705863954589) (lf 1008916279237279816) (lf 123705863954589) (lf 123705863954589)) (node (lf 46734412161093) (lf 9371954907919625748556) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134604255219359170628) (lf 104465953521726) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3375481))) (node (node (node (lf 1122313) (lf 954865384912748602) (lf 1122313) (lf 1122313)) (node (lf 11611234469) (lf 954862085102796852) (lf 11611234469) (lf 11611234469)) (node (lf 129206509478091) (lf 7453232278088559411208) (lf 129206509478091) (lf 129206509478091)) (lf 958515)) (node (node (lf 10805715081) (lf 810742501396086812) (lf 10805715081) (lf 10805715081)) (node (lf 1387172460461703188) (lf 1026920778652483638) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 132506252353681) (lf 6125012668180596998164) (lf 132506252353681) (lf 132506252353681)) (lf 3195163)) (node (node (lf 8043492070650799079562) (lf 954848890963263516) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96114251522628260181950494) (lf 8855464081656258527296) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690034719) (lf 8781442900588476366880) (lf 53332690034719) (lf 53332690034719)) (lf 3342667)) (node (node (lf 12013838499) (lf 1026937274816561236) (lf 12013838499) (lf 12013838499)) (node (lf 125907840344261) (lf 1080980466855444564) (lf 125907840344261) (lf 125907840344261)) (lf 15973531814) (lf 3408255)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119858311290970) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 7379517383576880857140) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512067) (lf 1144046255204139120) (lf 13490512067) (lf 13490512067)) (lf 130857656139946)) (node (node (lf 112710479126669) (lf 918844280247222279) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040468655) (lf 9372026952319524274228) (lf 16040468655) (lf 16040468655)) (node (lf 114362968211596) (lf 7453376393276635529224) (lf 114362968211596) (lf 114362968211596)) (lf 1693419988264583272)) (node (node (lf 3557007381) (lf 810733702887145500) (lf 3557007381) (lf 3557007381)) (node (lf 101717107859607) (lf 9371846811632964010042) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308434414017740820) (lf 7010555462912068419604) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3326247)) (node (node (lf 2214846491) (lf 1026919682630516788) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028272) (lf 954873080219074632) (lf 175926223028272) (lf 175926223028272)) (node (lf 9371954918371161129118) (lf 909828290939273254) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3318163))) (node (node (node (lf 872488965) (lf 900818886352863239) (lf 872488965) (lf 872488965)) (node (lf 11879637129) (lf 837768494790950964) (lf 11879637129) (lf 11879637129)) (node (lf 57729259986953) (lf 6493929528659879837704) (lf 57729259986953) (lf 57729259986953)) (lf 17114734831)) (node (node (lf 1187975) (lf 1080976068271767559) (lf 1187975) (lf 1187975)) (node (lf 12953460911) (lf 8855301946572114755638) (lf 12953460911) (lf 12953460911)) (node (lf 13893198023) (lf 7231790286609372577804) (lf 13893198023) (lf 13893198023)) (lf 3260675)) (node (node (lf 3691175955) (lf 8855274910680699322396) (lf 3691175955) (lf 3691175955)) (node (lf 1414164371814629402) (lf 9371972912422530613306) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510256201) (lf 855785094336987158) (lf 6510256201) (lf 6510256201)) (lf 3408183)) (node (node (lf 12819095703) (lf 981886984891613242) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 9371972920119112007752) (lf 5033730115) (lf 5033730115)) (node (lf 15772459235) (lf 7453340383171314171946) (lf 15772459235) (lf 15772459235)) (lf 3244399))) (node (node (node (lf 11074183301) (lf 837769590141796359) (lf 11074183301) (lf 11074183301)) (node (lf 10994736874783047434250) (lf 8855337974269622157364) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 936859236700815496) (lf 7453178234893030866952) (lf 936859236700815496) (lf 936859236700815496)) (lf 62129856716849)) (node (node (lf 2214731789) (lf 1144034161448697946) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 8634031089679745056822) (lf 12282405043) (lf 12282405043)) (node (lf 123709085573325) (lf 7305631306099873546252) (lf 123709085573325) (lf 123709085573325)) (lf 3293453)) (node (node (lf 50029859676187) (lf 8855337961075482624028) (lf 50029859676187) (lf 50029859676187)) (node (lf 1482909) (lf 8265096213702441074752) (lf 1482909) (lf 1482909)) (node (lf 1558297154224209946) (lf 936849887898239002) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3522881)) (node (node (lf 123708011454609) (lf 109962706485320) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042021381) (lf 8412697198885266473044) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369781444) (lf 7305793463174249873470) (lf 15369781444) (lf 15369781444)) (lf 3539321))) (node (node (node (lf 13490069641) (lf 1053944576715079738) (lf 13490069641) (lf 13490069641)) (node (lf 11611185293) (lf 8855419039062914973748) (lf 11611185293) (lf 11611185293)) (node (lf 8043708269824413548682) (lf 7305676339897124077576) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 811091)) (node (node (lf 14027071633) (lf 954857689472204828) (lf 14027071633) (lf 14027071633)) (node (lf 12148170901) (lf 1144014369366933558) (lf 12148170901) (lf 12148170901)) (node (lf 8855446076609906966672) (lf 7305604288900155785236) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3326235)) (node (node (lf 18143888236565) (lf 8634085118581622439964) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117047) (lf 1080969471739166784) (lf 140200686117047) (lf 140200686117047)) (node (lf 12913153249393756454942) (lf 891800694129475616) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211601)) (node (node (lf 15235080355) (lf 1008926174841929818) (lf 15235080355) (lf 15235080355)) (node (lf 125907571875973) (lf 8634085152666482901082) (lf 125907571875973) (lf 125907571875973)) (lf 66527500738633) (lf 94568470110236)))) (node (node (node (node (lf 1335429) (lf 125355869429860) (lf 1335429) (lf 1335429)) (node (lf 1324087980348203014) (lf 8264961099116549947444) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1630403) (lf 909818392046288934) (lf 1630403) (lf 1630403)) (lf 1957999)) (node (node (lf 7527046280383705464964) (lf 981894679258415176) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 7822257256844736544822) (lf 12819226791) (lf 12819226791)) (node (lf 6376005711) (lf 8781541966586139164680) (lf 6376005711) (lf 6376005711)) (lf 1720444884563640414)) (node (node (lf 117108525670547) (lf 7379517370382741323804) (lf 117108525670547) (lf 117108525670547)) (node (lf 855785096552530070) (lf 8265096210403906191418) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 117112082825364) (lf 891813891221798932) (lf 117112082825364) (lf 117112082825364)) (lf 3260715)) (node (node (lf 4228112411) (lf 1144013272942362676) (lf 4228112411) (lf 4228112411)) (node (lf 12953575601) (lf 8634058121173113978952) (lf 12953575601) (lf 12953575601)) (node (lf 53332689952801) (lf 1071957877524906022) (lf 53332689952801) (lf 53332689952801)) (lf 3375461))) (node (node (node (lf 2483134469) (lf 918833289358835764) (lf 2483134469) (lf 2483134469)) (node (lf 12416491657) (lf 8043645206227906461748) (lf 12416491657) (lf 12416491657)) (node (lf 7047028805) (lf 7305586267904576503816) (lf 7047028805) (lf 7047028805)) (lf 140203907735727)) (node (node (lf 1302667) (lf 112159515148364) (lf 1302667) (lf 1302667)) (node (lf 16174686381) (lf 8265042165009354391606) (lf 16174686381) (lf 16174686381)) (node (lf 16040714439) (lf 8191020978444014092300) (lf 16040714439) (lf 16040714439)) (lf 3482023)) (node (node (lf 819742003734659206) (lf 7822284264148849655836) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911276699) (lf 1144016568390189114) (lf 105015911276699) (lf 105015911276699)) (node (lf 696393) (lf 891795196571336726) (lf 696393) (lf 696393)) (lf 3391803)) (node (node (lf 35736342749213) (lf 954868685662224448) (lf 35736342749213) (lf 35736342749213)) (node (lf 14161584323) (lf 1080973869785677896) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 7674755355251759988778) (lf 1859779) (lf 1859779)) (lf 3342703))) (node (node (node (lf 73735) (lf 954863185889493046) (lf 73735) (lf 73735)) (node (lf 129205167038635) (lf 8265060178308352278580) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 7010483398720960593928) (lf 1663051) (lf 1663051)) (lf 1657386792661942320)) (node (node (lf 5435957257) (lf 123154631426144) (lf 5435957257) (lf 5435957257)) (node (lf 12550856883) (lf 8265123229802647207990) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556937) (lf 7453250294686092181516) (lf 123709085556937) (lf 123709085556937)) (lf 3244303)) (node (node (lf 85231410240267290920763402) (lf 8265060165114212745244) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 9371900858127027437632) (lf 35738356244535) (lf 35738356244535)) (node (lf 122060489244874) (lf 828753601639006240) (lf 122060489244874) (lf 122060489244874)) (lf 3162439)) (node (node (lf 1008911880453079184) (lf 1008918478260535372) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 97926681115943860034904068) (lf 1008922872817385556) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15369535652) (lf 891817186803892286) (lf 15369535652) (lf 15369535652)) (lf 3391869))) (node (node (node (lf 221195) (lf 102262634921991) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 8634085131775761973300) (lf 3288719399) (lf 3288719399)) (node (lf 1679437) (lf 8191147077034557440008) (lf 1679437) (lf 1679437)) (lf 1859795)) (node (node (lf 1812127763) (lf 94568469954588) (lf 1812127763) (lf 1812127763)) (node (lf 12148056213) (lf 8265006138411358617658) (lf 12148056213) (lf 12148056213)) (node (lf 1745107) (lf 6493974571253223391252) (lf 1745107) (lf 1745107)) (lf 3490077)) (node (node (lf 1279039888305635348) (lf 1026906485001322524) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 140200551866543) (lf 8043699260418551283784) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101321435) (lf 1071944679627227168) (lf 15101321435) (lf 15101321435)) (lf 3424597)) (node (node (lf 1351717) (lf 1144034163663290458) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 1144034160576233562) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 13282196226605860028488) (lf 954848892238331932))))) (node (node (node (node (node (lf 286725) (lf 100067101990966) (lf 286725) (lf 286725)) (node (lf 15369281699) (lf 125355869274212) (lf 15369281699) (lf 15369281699)) (node (lf 8412670172896167501956) (lf 9372026976508780085344) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1630363545429098538)) (node (node (lf 1400971) (lf 900825487919087680) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 8855464075059188760628) (lf 7449468971) (lf 7449468971)) (node (lf 1495239061920104516) (lf 101164197412872) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 958565)) (node (node (lf 10403111059) (lf 7379508363183486566428) (lf 10403111059) (lf 10403111059)) (node (lf 65425170161687) (lf 7822320309438543102010) (lf 65425170161687) (lf 65425170161687)) (node (lf 1728707) (lf 828752501322055700) (lf 1728707) (lf 1728707)) (lf 3195173)) (node (node (lf 88521223397517) (lf 9372026939125384740892) (lf 88521223397517) (lf 88521223397517)) (node (lf 9371810785588751548590) (lf 918844283200045128) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 140202833862863) (lf 828755801064947750) (lf 140202833862863) (lf 140202833862863)) (lf 3391835))) (node (node (node (lf 1335435) (lf 131952939196528) (lf 1335435) (lf 1335435)) (node (lf 1499303) (lf 7379535397975390371892) (lf 1499303) (lf 1499303)) (node (lf 57729259987013) (lf 7453115184498247565320) (lf 57729259987013) (lf 57729259987013)) (lf 13503521126143666798638)) (node (node (lf 385035) (lf 1080973871060746312) (lf 385035) (lf 385035)) (node (lf 62126769446929) (lf 837769594302578742) (lf 62126769446929) (lf 62126769446929)) (node (lf 6375989319) (lf 5903624713299868942348) (lf 6375989319) (lf 6375989319)) (lf 17114710238)) (node (node (lf 810733704834072708) (lf 8855256896282189807644) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953526455) (lf 981886981401952314) (lf 12953526455) (lf 12953526455)) (node (lf 14161600663) (lf 7453178242589612261398) (lf 14161600663) (lf 14161600663)) (lf 3309873)) (node (node (lf 10805829787) (lf 981884785868357686) (lf 10805829787) (lf 10805829787)) (node (lf 12953526449) (lf 8634085142770878251080) (lf 12953526449) (lf 12953526449)) (node (lf 15101313184) (lf 8191264187117543702566) (lf 15101313184) (lf 15101313184)) (lf 3228009))) (node (node (node (lf 9463472261) (lf 1080962874132037639) (lf 9463472261) (lf 9463472261)) (node (lf 101166211170440) (lf 9371810779537410097204) (lf 101166211170440) (lf 101166211170440)) (node (lf 7047028745) (lf 6051225685288554807304) (lf 7047028745) (lf 7047028745)) (lf 140203773485231)) (node (node (lf 1695879) (lf 1144030862913814612) (lf 1695879) (lf 1695879)) (node (lf 16174817457) (lf 9371846809433940754486) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192781) (lf 828747003226963980) (lf 62128917192781) (lf 62128917192781)) (lf 3227913)) (node (node (lf 270359) (lf 864776898415689756) (lf 270359) (lf 270359)) (node (lf 1532085) (lf 8412616123096857378880) (lf 1532085) (lf 1532085)) (node (lf 991305) (lf 7453205266386399789082) (lf 991305) (lf 991305)) (lf 3244351)) (node (node (lf 4362346513) (lf 918844286689706056) (lf 4362346513) (lf 4362346513)) (node (lf 8338874188302428700867) (lf 9371900864724097204300) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139264549) (lf 882809992917844030) (lf 57731139264549) (lf 57731139264549)) (lf 3359091))) (node (node (node (lf 1237127) (lf 900822189115768890) (lf 1237127) (lf 1237127)) (node (lf 8633913990596238000266) (lf 8412670159695316156468) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99740291233317385855918090) (lf 8191093033839028895752) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 132507124760752)) (node (node (lf 10805715085) (lf 128652189565034) (lf 10805715085) (lf 10805715085)) (node (lf 6863008549520194945170) (lf 8855446061760190873654) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132506252353737) (lf 828744804740546580) (lf 132506252353737) (lf 132506252353737)) (lf 3277079)) (node (node (lf 120409073901723) (lf 8412670146501176623132) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216705591) (lf 8855446067257749012544) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826911) (lf 7453277327278972731424) (lf 1826911) (lf 1826911)) (lf 3342663)) (node (node (lf 2886000675) (lf 1144026467081896012) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 9371972926716181774420) (lf 125907840311491) (lf 125907840311491)) (node (lf 15973761222) (lf 999907975907491910) (lf 15973761222) (lf 15973761222)) (lf 3539325)))) (node (node (node (node (lf 548875) (lf 112161729863756) (lf 548875) (lf 548875)) (node (lf 12148056197) (lf 1144046258291196016) (lf 12148056197) (lf 12148056197)) (node (lf 1468216364308684806) (lf 9371999957110039068772) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 131407411765419)) (node (node (lf 81000833945388945089052676) (lf 1080969473014235200) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 1053941276905127988) (lf 11879702699) (lf 11879702699)) (node (lf 114362968260804) (lf 7453340364479616499720) (lf 114362968260804) (lf 114362968260804)) (lf 8121147447)) (node (node (lf 14161240211) (lf 8264952078723155656732) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 8633977048683239768122) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 828755799856988180) (lf 1744981) (lf 1744981)) (lf 3227943)) (node (node (lf 10805813389) (lf 918833291573428276) (lf 10805813389) (lf 10805813389)) (node (lf 9371806279240076607646) (lf 8412670170690432434248) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967070879) (lf 855785095410728998) (lf 14967070879) (lf 14967070879)) (lf 3211615))) (node (node (node (lf 1597603) (lf 837768496066019380) (lf 1597603) (lf 1597603)) (node (lf 12416508069) (lf 8264979113515059462196) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453641) (lf 5682272789415183171592) (lf 44535120453641) (lf 44535120453641)) (lf 140203907735787)) (node (node (lf 647215) (lf 109960491892808) (lf 647215) (lf 647215)) (node (lf 1369155863667154960) (lf 7822284278442500816950) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 14027448519) (lf 6493920523659648335884) (lf 14027448519) (lf 14027448519)) (lf 3195139)) (node (node (lf 7822230220957683957892) (lf 7379535384781250838556) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638576050203) (lf 1008908579166224442) (lf 34638576050203) (lf 34638576050203)) (node (lf 14094483606) (lf 7453232285785140805654) (lf 14094483606) (lf 14094483606)) (lf 3424565)) (node (node (lf 10671579287) (lf 100067101835318) (lf 10671579287) (lf 10671579287)) (node (lf 869299194036617376) (lf 8634103157169387765832) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1859683) (lf 909828291207708714) (lf 1859683) (lf 1859683)) (lf 3391851))) (node (node (node (lf 10000375941) (lf 98964099989515) (lf 10000375941) (lf 10000375941)) (node (lf 58827831894059) (lf 8265042163909842763828) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912455598217) (lf 828747002958528520) (lf 114912455598217) (lf 114912455598217)) (lf 1974385)) (node (node (lf 7600842271574581133446) (lf 1080983766665396314) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691421747) (lf 8043735279319965663286) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461298454544) (lf 6272613637970259607564) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3195149)) (node (node (lf 172041) (lf 8043681221830785957916) (lf 172041) (lf 172041)) (node (lf 1581229) (lf 8855355995265201438784) (lf 1581229) (lf 1581229)) (node (lf 52232909840411) (lf 7453250302382673575962) (lf 52232909840411) (lf 52232909840411)) (lf 3408193)) (node (node (lf 123708011454623) (lf 1026930677746794568) (lf 123708011454623) (lf 123708011454623)) (node (lf 55530505183301) (lf 1026932873280389196) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134604255219359170596) (lf 111063023288394) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3408249))) (node (node (node (lf 9740205138888510980100) (lf 981886982677020730) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 9371900851529957670964) (lf 95119232770189) (lf 95119232770189)) (node (lf 129206375243971) (lf 8191102041038283653128) (lf 129206375243971) (lf 129206375243971)) (lf 974947)) (node (node (lf 11879456905) (lf 819749700650844188) (lf 11879456905) (lf 11879456905)) (node (lf 1387172460461588500) (lf 9371972910223507357750) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8855446076609906966728) (lf 6272586620770541846548) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3244315)) (node (node (lf 8043618172539944263818) (lf 9371900838335818137628) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140200686117051) (lf 1026926276210622528) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825498701855) (lf 855785095008075808) (lf 69825498701855) (lf 69825498701855)) (lf 3457357)) (node (node (lf 15235063971) (lf 1080980470345105492) (lf 15235063971) (lf 15235063971)) (node (lf 112713432342661) (lf 9372026969911710318676) (lf 112713432342661) (lf 112713432342661)) (lf 130857051930790) (lf 3441023)))) (node (node (node (node (lf 1106053) (lf 123156845821959) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 7527091336166825705524) (lf 1368103) (lf 1368103)) (node (lf 13893181639) (lf 666609718516678668) (lf 13893181639) (lf 13893181639)) (lf 130857655943338)) (node (node (lf 112711552868493) (lf 918844280247222283) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452199) (lf 1144013269855305780) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 7674737322161552801800) (lf 1695823) (lf 1695823)) (lf 3113076)) (node (node (lf 5704491029) (lf 9371756723147742019612) (lf 5704491029) (lf 5704491029)) (node (lf 105015642841239) (lf 7822338323837052616762) (lf 105015642841239) (lf 105015642841239)) (node (lf 117112149942421) (lf 7453277320681902964756) (lf 117112149942421) (lf 117112149942421)) (lf 3162411)) (node (node (lf 4228128799) (lf 1053941280394788916) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028256) (lf 9371900862525073948744) (lf 175926223028256) (lf 175926223028256)) (node (lf 1843297) (lf 936849888703545382) (lf 1843297) (lf 1843297)) (lf 3342687))) (node (node (node (lf 2483101701) (lf 900818890580885556) (lf 2483101701) (lf 2483101701)) (node (lf 12416508041) (lf 9371783757939645825076) (lf 12416508041) (lf 12416508041)) (node (lf 5436416069) (lf 828744803935240200) (lf 5436416069) (lf 5436416069)) (lf 16175194319)) (node (node (lf 1302673) (lf 1080976069815566412) (lf 1302673) (lf 1302673)) (node (lf 16174686383) (lf 864791192066850870) (lf 16174686383) (lf 16174686383)) (node (lf 14966972619) (lf 7305577262904345001996) (lf 14966972619) (lf 14966972619)) (lf 3318163)) (node (node (lf 10256632915856606773254) (lf 837755300651417628) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1414162721943142426) (lf 1053944575440011322) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8120967253) (lf 909828289865531414) (lf 8120967253) (lf 8120967253)) (lf 3424567)) (node (node (lf 14966579351) (lf 102266125090874) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 8855491107652069310536) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 855777394668585002) (lf 15369789635) (lf 15369789635)) (lf 3260783))) (node (node (node (lf 13221666949) (lf 837769590141796363) (lf 13221666949) (lf 13221666949)) (node (lf 10994736881380318601226) (lf 900818889574252596) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 110514207752328) (lf 6125039683181291503624) (lf 110514207752328) (lf 110514207752328)) (lf 62129454063665)) (node (node (lf 3288473613) (lf 1026943869671735392) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 8855392018564662329398) (lf 12550840499) (lf 12550840499)) (node (lf 123709085573321) (lf 7453205258689818394636) (lf 123709085573321) (lf 123709085573321)) (lf 3326221)) (node (node (lf 50031738724379) (lf 900805695434719260) (lf 50031738724379) (lf 50031738724379)) (node (lf 1417373) (lf 8412670166292385923136) (lf 1417373) (lf 1417373)) (node (lf 1558295504352788506) (lf 1071957876719599642) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3547567)) (node (node (lf 864779649745649808) (lf 1144024268058640456) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 97926090784102505085681668) (lf 9371927890719907987540) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369781412) (lf 7674728344649111994430) (lf 15369781412) (lf 15369781412)) (lf 3187075))) (node (node (node (lf 900799099506311300) (lf 1080966172666970119) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 792728653582860428) (lf 981883682867068980) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8634004080183119200394) (lf 7453250292487068925960) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 811059)) (node (node (lf 14027202705) (lf 981879287236476956) (lf 14027202705) (lf 14027202705)) (node (lf 99517816152213) (lf 7379562422871689527354) (lf 99517816152213) (lf 99517816152213)) (node (lf 8855446076609772716176) (lf 7453178241490100633620) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3375389)) (node (node (lf 18143888236557) (lf 1008892086491807772) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117039) (lf 9372026958916594040896) (lf 140200686117039) (lf 140200686117039)) (node (lf 105785658228184424664121374) (lf 7674755349754201849888) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244369)) (node (node (lf 12013887651) (lf 1026940573351444570) (lf 12013887651) (lf 12013887651)) (node (lf 125908377247941) (lf 8855446081551400173658) (lf 125908377247941) (lf 125908377247941)) (lf 66528037642313) (lf 810733704162213916)))) (node (node (node (node (lf 1597573) (lf 128654404313194) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 8412535051706494795828) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1695943) (lf 5460866824533992112136) (lf 1695943) (lf 1695943)) (lf 69826572574827)) (node (node (lf 7527046286980976582794) (lf 1008916274136809479) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452263) (lf 8043618185729653817398) (lf 16040452263) (lf 16040452263)) (node (lf 7449747535) (lf 8191264170624869285896) (lf 7449747535) (lf 7449747535)) (lf 1720444884563640382)) (node (node (lf 117110136283283) (lf 7527091322972686172188) (lf 117110136283283) (lf 117110136283283)) (node (lf 828762948696850582) (lf 8855392020763685584954) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 117112082825364) (lf 909828289731313684) (lf 117112082825364) (lf 117112082825364)) (lf 3309867)) (node (node (lf 6375596059) (lf 864791195556511798) (lf 6375596059) (lf 6375596059)) (node (lf 12953575585) (lf 8855419050058031251528) (lf 12953575585) (lf 12953575585)) (node (lf 6510223393) (lf 7453340380972290916390) (lf 6510223393) (lf 6510223393)) (lf 3391845))) (node (node (node (lf 4630618117) (lf 954862086377865268) (lf 4630618117) (lf 4630618117)) (node (lf 12416589961) (lf 8265006135112823734324) (lf 12416589961) (lf 12416589961)) (node (lf 57729259970569) (lf 7453160220494521352200) (lf 57729259970569) (lf 57729259970569)) (lf 17114718443)) (node (node (lf 1433739) (lf 1008922871206674439) (lf 1433739) (lf 1433739)) (node (lf 106114751766673) (lf 8412616117599299239990) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040845519) (lf 666609717644263436) (lf 16040845519) (lf 16040845519)) (lf 3547567)) (node (node (lf 2214780949) (lf 8043645193033766928412) (lf 2214780949) (lf 2214780949)) (node (lf 105015911211163) (lf 7527172407557188288576) (lf 105015911211163) (lf 105015911211163)) (node (lf 991317) (lf 6272613645666841002010) (lf 991317) (lf 991317)) (lf 3440955)) (node (node (lf 4362346525) (lf 1008911881190768704) (lf 4362346525) (lf 4362346525)) (node (lf 15235326147) (lf 9372026963314640552008) (lf 15235326147) (lf 15235326147)) (node (lf 1859747) (lf 8191264189316566958122) (lf 1859747) (lf 1859747)) (lf 3408241))) (node (node (node (lf 188423) (lf 1053942377691824182) (lf 188423) (lf 188423)) (node (lf 129205167022243) (lf 8855355988668131672116) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829979623499) (lf 7305631303900850290696) (lf 58829979623499) (lf 58829979623499)) (lf 1657386792259289136)) (node (node (lf 3288604689) (lf 1080989264223535204) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 8855419040162426601526) (lf 12282388643) (lf 12282388643)) (node (lf 132505178579145) (lf 7453277316283856453644) (lf 132505178579145) (lf 132505178579145)) (lf 3260687)) (node (node (lf 85232590831888008332066826) (lf 8633995046589074866204) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 8265123235300205346880) (lf 69823350956091) (lf 69823350956091)) (node (lf 122060489244826) (lf 7453232291282698944544) (lf 122060489244826) (lf 122060489244826)) (lf 3211591)) (node (node (lf 1008911880453062800) (lf 1026932876770050124) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 112713432342723) (lf 9371954912317672259668) (lf 112713432342723) (lf 112713432342723)) (node (lf 16040878279) (lf 909831585313407038) (lf 16040878279) (lf 16040878279)) (lf 3416479))) (node (node (node (lf 352267) (lf 102263642062906) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 8855446060660679245876) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921925) (lf 855785093397463048) (lf 44535388921925) (lf 44535388921925)) (lf 1859763)) (node (node (lf 10134659219) (lf 1144008873822109724) (lf 10134659219) (lf 10134659219)) (node (lf 828761849185206420) (lf 8412580091001303466042) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14698586323) (lf 828750302298767380) (lf 14698586323) (lf 14698586323)) (lf 3522845)) (node (node (lf 1279039888305635340) (lf 9371972895929856196636) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 140200551866527) (lf 8265060189303468556360) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862875) (lf 828753601907441700) (lf 140202833862875) (lf 140202833862875)) (lf 3490133)) (node (node (lf 55528894275589) (lf 1026943871886327904) (lf 55528894275589) (lf 55528894275589)) (node (lf 7822338331541218279556) (lf 8855464099248444571744) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1925227) (lf 1026906486276390940))))) (node (node (node (node (node (lf 548869) (lf 102266125246522) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 1144039661221429348) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027628456416746422278) (lf 1144037459111116896) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1630361895557480490)) (node (node (lf 1663115) (lf 954868683447631936) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 1026919679140855860) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082885) (lf 1071957875511640072) (lf 114912724082885) (lf 114912724082885)) (lf 958549)) (node (node (lf 12013723795) (lf 7527082315773431414812) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 8043681238323460374586) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728659) (lf 828753600833699860) (lf 1728659) (lf 1728659)) (lf 3227941)) (node (node (lf 10805813403) (lf 1144000075715772444) (lf 10805813403) (lf 10805813403)) (node (lf 9371810785588751548574) (lf 9371864833728054919240) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 140202833862815) (lf 7453250308979743342630) (lf 140202833862815) (lf 140202833862815)) (lf 3440987))) (node (node (node (lf 1597579) (lf 11543863416) (lf 1597579) (lf 1597579)) (node (lf 12282290339) (lf 7527109350565335220276) (lf 12282290339) (lf 12282290339)) (node (lf 40136939708425) (lf 8190984947447971807240) (lf 40136939708425) (lf 40136939708425)) (lf 13503584177088541343790)) (node (node (lf 385031) (lf 109959216431111) (lf 385031) (lf 385031)) (node (lf 1369129474381430800) (lf 9371783759039157452854) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 7449731143) (lf 6051198665889813790732) (lf 7449731143) (lf 7449731143)) (lf 17114710206)) (node (node (lf 954848892909928580) (lf 819740902141902876) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953526453) (lf 8412724206189379584058) (lf 12953526453) (lf 12953526453)) (node (lf 14966907031) (lf 828750302432985110) (lf 14966907031) (lf 14966907031)) (lf 3326257)) (node (node (lf 10805829783) (lf 1008906383632629814) (lf 10805829783) (lf 10805829783)) (node (lf 12953526433) (lf 8855446071655795523656) (lf 12953526433) (lf 12953526433)) (node (lf 123709957996704) (lf 909818391173873702) (lf 123709957996704) (lf 123709957996704)) (lf 3309929))) (node (node (node (lf 10000343173) (lf 1080962874132037643) (lf 10000343173) (lf 10000343173)) (node (lf 101166882275464) (lf 7527172400960118521908) (lf 101166882275464) (lf 101166882275464)) (node (lf 114912455614661) (lf 6125012661583527231496) (lf 114912455614661) (lf 114912455614661)) (lf 17114718415)) (node (node (lf 1433759) (lf 1008926172627337306) (lf 1433759) (lf 1433759)) (node (lf 16174686353) (lf 8265060179407863906358) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192777) (lf 7010456379322219577356) (lf 62128917192777) (lf 62128917192777)) (lf 3293449)) (node (node (lf 188425) (lf 9371810766343270563868) (lf 188425) (lf 188425)) (node (lf 1532077) (lf 8855337980866691924032) (lf 1532077) (lf 1532077)) (node (lf 1549304248956256328) (lf 7453223280784909303834) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 3277119)) (node (node (lf 6510092321) (lf 954873083708735560) (lf 6510092321) (lf 6510092321)) (node (lf 1613893) (lf 8265123241897275113548) (lf 1613893) (lf 1613893)) (node (lf 55531981545509) (lf 891817192172601406) (lf 55531981545509) (lf 55531981545509)) (lf 3424627))) (node (node (node (lf 1368199) (lf 900822189384204346) (lf 1368199) (lf 1368199)) (node (lf 8633913991695749628042) (lf 8634031088580233429044) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99740291233317385788735498) (lf 828753600028393480) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 132507124760752)) (node (node (lf 11879456909) (lf 131950724448368) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 1008906380142968886) (lf 1482805) (lf 1482805)) (node (lf 123709085524113) (lf 7010438369321756573716) (lf 123709085524113) (lf 123709085524113)) (lf 3293463)) (node (node (lf 120409073868947) (lf 8634031075386093895708) (lf 120409073868947) (lf 120409073868947)) (node (lf 96111964126363120197550110) (lf 1008911877701107776) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690034767) (lf 7674638256163890004000) (lf 53332690034767) (lf 53332690034767)) (lf 3195211)) (node (node (lf 11208532131) (lf 981901278542774356) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 1053958869091172436) (lf 125908377182403) (lf 125908377182403)) (node (lf 15973761190) (lf 936859780147445834) (lf 15973761190) (lf 15973761190)) (lf 3359103)))) (node (node (node (node (lf 286739) (lf 112161729896524) (lf 286739) (lf 286739)) (node (lf 15369412773) (lf 139649520484472) (lf 15369412773) (lf 15369412773)) (node (lf 1468216364241534982) (lf 1144039658134372452) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 129207851638955)) (node (node (lf 9887797105876965343236) (lf 105562176946240) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702695) (lf 9371999930721760002100) (lf 11879702695) (lf 11879702695)) (node (lf 114362968260748) (lf 7674701293364533772296) (lf 114362968260748) (lf 114362968260748)) (lf 8523800631)) (node (node (lf 7748434236364146507923) (lf 8412526031313100505116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 8855337977568157040698) (lf 105015777091751) (lf 105015777091751)) (node (lf 5704933397) (lf 7453250299084138692628) (lf 5704933397) (lf 5704933397)) (lf 3260711)) (node (node (lf 720662262378037388) (lf 954862088592457780) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1581121) (lf 8634031099575349706824) (lf 1581121) (lf 1581121)) (node (lf 17114587343) (lf 882806693175001126) (lf 17114587343) (lf 17114587343)) (lf 3244383))) (node (node (node (lf 7158066364012550996100) (lf 864790093561856052) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11208532105) (lf 8412553066105004310580) (lf 11208532105) (lf 11208532105)) (node (lf 7047028807) (lf 6051207670890045292552) (lf 7047028807) (lf 7047028807)) (lf 132507192090831)) (node (node (lf 81605370723245044590002182) (lf 1144024265575612488) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702701) (lf 8265006136212335362102) (lf 11879702701) (lf 11879702701)) (node (lf 14966989007) (lf 828743704692031500) (lf 14966989007) (lf 14966989007)) (lf 3227907)) (node (node (lf 954862087519248516) (lf 7822257242551085383708) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 32439015923739) (lf 9371954898024021098554) (lf 32439015923739) (lf 32439015923739)) (node (lf 14899789974) (lf 7453250300183650320406) (lf 14899789974) (lf 14899789974)) (lf 3522869)) (node (node (lf 12819095707) (lf 1144014372453990454) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 8855464086054305038408) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 101166479114282) (lf 7181475939) (lf 7181475939)) (lf 3441003))) (node (node (node (lf 11074117765) (lf 98965375615028) (lf 11074117765) (lf 11074117765)) (node (lf 58827831861283) (lf 8412616116499787612212) (lf 58827831861283) (lf 58827831861283)) (node (lf 114362699792580) (lf 7010456377123196321800) (lf 114362699792580) (lf 114362699792580)) (lf 62129856913489)) (node (node (lf 1187857) (lf 119856096542810) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 8265096208204882935862) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461164236816) (lf 828750301761896460) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3244301)) (node (node (lf 270345) (lf 8265042150715703230492) (lf 270345) (lf 270345)) (node (lf 1581213) (lf 918839885153534016) (lf 1581213) (lf 1581213)) (node (lf 1558297154224275530) (lf 7453277323980437848090) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3440961)) (node (node (lf 123705863938193) (lf 1053952275511066696) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042054213) (lf 9371972922318135263308) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134604253569890156580) (lf 1071967774337515594) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3424633))) (node (node (node (lf 9731907717) (lf 1008908580441292858) (lf 9731907717) (lf 9731907717)) (node (lf 97318390243469) (lf 8265123228703135580212) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314784459) (lf 828755799051681800) (lf 129207314784459) (lf 129207314784459)) (lf 974931)) (node (node (lf 14026940553) (lf 864785696924631068) (lf 14026940553) (lf 14026940553)) (node (lf 101716973740181) (lf 9371999931821271629878) (lf 101716973740181) (lf 101716973740181)) (node (lf 8265082710607389065360) (lf 828747003763834900) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3277083)) (node (node (lf 8043618172539877081226) (lf 8265123215508996046876) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691372719) (lf 9371972915721065496640) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825364451407) (lf 101165808025632) (lf 69825364451407) (lf 69825364451407)) (lf 3490125)) (node (node (lf 11476983971) (lf 116559776251988) (lf 11476983971) (lf 11476983971)) (node (lf 125908377215173) (lf 1144030862041350228) (lf 125908377215173) (lf 125908377215173)) (lf 66528037642341) (lf 3473791)))) (node (node (node (node (lf 1138821) (lf 123156845821963) (lf 1138821) (lf 1138821)) (node (lf 10846928735012479320070) (lf 7822239241346715402292) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893181639) (lf 720660610626617370) (lf 13893181639) (lf 13893181639)) (lf 129207784521898)) (node (node (lf 6346382602072256233604) (lf 918844284475113544) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 7379535399074901999670) (lf 12819226795) (lf 12819226795)) (node (lf 5436465227) (lf 8191246156226359771144) (lf 5436465227) (lf 5436465227)) (lf 2089087)) (node (node (lf 5704687637) (lf 6863008536317934354460) (lf 5704687637) (lf 5704687637)) (node (lf 105015642742935) (lf 8265060181606887161914) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295908548) (lf 855785094202769428) (lf 14295908548) (lf 14295908548)) (lf 3195179)) (node (node (lf 6375612447) (lf 1080962878159061044) (lf 6375612447) (lf 6375612447)) (node (lf 1441187619047604256) (lf 8265123239698251857992) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510338129) (lf 999900283486847014) (lf 6510338129) (lf 6510338129)) (lf 3408225))) (node (node (node (lf 4630585349) (lf 900818886352863243) (lf 4630585349) (lf 4630585349)) (node (lf 12416589989) (lf 7379562419573154644020) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874309) (lf 7010438362724686807048) (lf 57729796874309) (lf 57729796874309)) (lf 16175194287)) (node (node (lf 1433745) (lf 1080976068271767563) (lf 1433745) (lf 1433745)) (node (lf 12953460909) (lf 7527172402059630149686) (lf 12953460909) (lf 12953460909)) (node (lf 16040714443) (lf 7453151215494289850380) (lf 16040714443) (lf 16040714443)) (lf 3416479)) (node (node (lf 12282159251) (lf 9371783744745506291740) (lf 12282159251) (lf 12282159251)) (node (lf 12819325099) (lf 1080966173204283450) (lf 12819325099) (lf 12819325099)) (node (lf 794709) (lf 1071957876451164182) (lf 794709) (lf 794709)) (lf 3522871)) (node (node (lf 14966841503) (lf 900825490133680192) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 1053952272021405768) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 7453367404769078444074) (lf 15369789603) (lf 15369789603)) (lf 3285391))) (node (node (node (lf 13221798021) (lf 837769595577647158) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 9371846808334429126708) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362699792520) (lf 6272613635771236352008) (lf 114362699792520) (lf 114362699792520)) (lf 1657386792662138960)) (node (node (lf 5435957261) (lf 1080987065200279648) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 954863184614424630) (lf 12148170915) (lf 12148170915)) (node (lf 132505178595529) (lf 828753600296828940) (lf 132505178595529) (lf 132505178595529)) (lf 3162383)) (node (node (lf 50031738740763) (lf 9371846795140289593372) (lf 50031738740763) (lf 50031738740763)) (node (lf 864793395117523100) (lf 8855392024062220468288) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 122610245066955) (lf 7674755346455666966554) (lf 122610245066955) (lf 122610245066955)) (lf 3195205)) (node (node (lf 1008894837821505680) (lf 954875282731991116) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 97926681079912863791333380) (lf 8412724220483030745172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 125909249589412) (lf 882809987549134910) (lf 125909249589412) (lf 125909249589412)) (lf 3219847))) (node (node (node (lf 1138699) (lf 1080966172666970123) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 9371927873127721943092) (lf 1433647) (lf 1433647)) (node (lf 8634058124478226456714) (lf 8191120055436793167880) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 679987)) (node (node (lf 1204243) (lf 1008900885000749084) (lf 1204243) (lf 1204243)) (node (lf 12416622757) (lf 7822284280641524072506) (lf 12416622757) (lf 12416622757)) (node (lf 1728595) (lf 6125039689778361270292) (lf 1728595) (lf 1728595)) (lf 3391773)) (node (node (lf 15944730714125) (lf 9371954881531346681884) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117023) (lf 1144019866925072448) (lf 140200686117023) (lf 140200686117023)) (node (lf 12913288357932668928030) (lf 936836690403262496) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3293521)) (node (node (lf 15235113123) (lf 1080983768879988826) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311429) (lf 1026940569861783642) (lf 125907840311429) (lf 125907840311429)) (lf 1621357445551784008) (lf 837755301926486044)))) (node (node (node (node (lf 1204359) (lf 131952938975239) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 8855256909476329340980) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 5534653800828964536328) (lf 1646665) (lf 1646665)) (lf 62129856929871)) (node (node (lf 7527046286980775231620) (lf 1008916276754251848) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040583343) (lf 8264979114614571089974) (lf 16040583343) (lf 16040583343)) (node (lf 5302214727) (lf 936823496263729160) (lf 5302214727) (lf 5302214727)) (lf 1720444884563509310)) (node (node (lf 117108525670533) (lf 7822239228152575868956) (lf 117108525670533) (lf 117108525670533)) (node (lf 855785096552431766) (lf 954865383637680186) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14295793812) (lf 936849887495585812) (lf 14295793812) (lf 14295793812)) (lf 3178801)) (node (node (lf 4228112407) (lf 900819992575541302) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 981894677983346760) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457250336) (lf 7453367402570055188518) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3424613))) (node (node (node (lf 2483200005) (lf 981883684142137396) (lf 2483200005) (lf 2483200005)) (node (lf 828759099600830600) (lf 8412580087702768582708) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7047094345) (lf 8191029983444245594120) (lf 7047094345) (lf 7047094345)) (lf 16040943823)) (node (node (lf 1695883) (lf 1026937272601968724) (lf 1695883) (lf 1695883)) (node (lf 132504104607917) (lf 8633977046484216512566) (lf 132504104607917) (lf 132504104607917)) (node (lf 1712209) (lf 8781316788803793485836) (lf 1712209) (lf 1712209)) (lf 3383707)) (node (node (lf 1543675913) (lf 8265006121918684200988) (lf 1543675913) (lf 1543675913)) (node (lf 102816351084699) (lf 7822320312737077985344) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120967241) (lf 828750302701420570) (lf 8120967241) (lf 8120967241)) (lf 3506491)) (node (node (lf 6509830173) (lf 1080969475228827712) (lf 6509830173) (lf 6509830173)) (node (lf 13624729795) (lf 1144024264971583560) (lf 13624729795) (lf 13624729795)) (node (lf 15772442819) (lf 909820590197129258) (lf 15772442819) (lf 15772442819)) (lf 3441009))) (node (node (node (lf 319495) (lf 1080963975187660854) (lf 319495) (lf 319495)) (node (lf 6862972516324592599178) (lf 9371864822732938641460) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829979639883) (lf 7453205256490795139080) (lf 58829979639883) (lf 58829979639883)) (lf 132507191877809)) (node (node (lf 5436088337) (lf 125353654681700) (lf 5436088337) (lf 5436088337)) (node (lf 12282388627) (lf 981884782378696758) (lf 12282388627) (lf 12282388627)) (node (lf 114912724066449) (lf 855785093665898508) (lf 114912724066449) (lf 114912724066449)) (lf 3293455)) (node (node (lf 85232590957989897410068490) (lf 8855355975473992138780) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956087) (lf 8855419045659984740416) (lf 69823350956087) (lf 69823350956087)) (node (lf 122060489179290) (lf 828755800662294560) (lf 122060489179290) (lf 122060489179290)) (lf 3227975)) (node (node (lf 1335331) (lf 1053954474534322252) (lf 1335331) (lf 1335331)) (node (lf 117111478853827) (lf 8634103163766457532500) (lf 117111478853827) (lf 117111478853827)) (node (lf 16040878247) (lf 936853183077679166) (lf 16040878247) (lf 16040878247)) (lf 3441021))) (node (node (node (lf 614411) (lf 102263910498362) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 1008905280631341108) (lf 7449485359) (lf 7449485359)) (node (lf 44535388921869) (lf 891813890416492552) (lf 44535388921869) (lf 44535388921869)) (lf 1728691)) (node (node (lf 10403094675) (lf 6715425576528734748700) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 8855301948771138011194) (lf 1499191) (lf 1499191)) (node (lf 14295916739) (lf 7010483405318030360596) (lf 14295916739) (lf 14295916739)) (lf 3178785)) (node (node (lf 1279038238836817932) (lf 8855491083462813499420) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551833775) (lf 8412634141893413404744) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321423) (lf 7453232293481722200100) (lf 15101321423) (lf 15101321423)) (lf 3178841)) (node (node (lf 1315079680977813508) (lf 123156846018656) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 8412634141899923931268) (lf 9371972933313251541088) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 61030076604459) (lf 1080949681804935196))))))
set_option maxRecDepth 524288 in
private def p27060 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3cfe6358f3d828e34b2358c2570d621c6273cc28700be01ec79e832d03ca095c38c87c90e1a39e279ecf351a5d3cee6ce8dc31b663ce613d8eb29e6f1d1412b4f35828e31d2799c5931daf140c2b047459dae1bba1b5c28703360cb473c836b0e1a1f243a24d359b260c0c69a476b8e921daa374c7d50dd138c67188e789e6301e406a803b01153cbe3e4870d04313cb601584029e57020c0d88f1c9e53069c0664f27883214b2703c04b1c0d3c962ca80e3008a018c0e481710132136c03a4f2380be0862790c0e1093602ba36ec6dd015d3c7e07a84ad01993c7607a8f1b895e033278cc6cb011d24ae48b835f1255085e0f082169e2f0acc0664f15856a0332789c65309953c4627286689d1b0ed47464f0f8eb61b02786c17103a93a5e74b80ae9e170a0473c4f0981ea3c12783c75d0ecf1f5c3b34f05810a0a340664477810e11da36bc05b015e1b5c3ea86c100da001473d42c185820332781c65f0b553c0618b838c88f3021c23c4eff80ce0a3c0664efd89c219a277dc033011d3ab606c849f1d59102624b805b076a102277cc05b081310b420446e18dc202ba77bc6990af13bd634c836a9de702bc36b87d50d8201b2708c59b1c213ab6219830580b63ab2180c305060219e2197c32f0cf13bc636b80ae9cf739ec10c47118e221e4c37381349ddf0e441554eed8b36133274bce9704351d1e3db87469d0f004c0578e870d593bae3c9871c9dd306cc18c47598f921d62773c0fd1d811d963a487648d971b2c0574ee58db202ba744c32d015e3a240ad4e11815e133470886d69dc70a4c3304ee19cea1b3a128c32d04a13b7e14883889dbb01f41284e598d06396276dc35d07253b663f5873b8fba1cea76bc7b70e353b563bc87490da93b4e0458eb58e3a1e4c369426f8102039c1378eb49da31f3c3a749678226045c4b34ecf8d261f6e34a87cd0fba1f6a72cc68b0d251e163ee87848e73396439c47cf8fa21f3a36fc6df015d38be16782ea8e2b1c5471782a69d9b0794758ceb11cf1398e1c98e630e713b2e16782e98d120ba2764c2d106ca0cca739c0e51ce51f9e3f487e71cd53b1e34182cf06661ce43f487cb0d253b1625880cc9d87038c35a4ec180ca06cc188813a9d7f0e8407581d49d7b1f5438a4ebb8f921c3273ac7c90d891b6e02e86da8dc71fa439c46db815e1b6c358c6b10dc604d2716c7171d3e0aa26fcc0471c591b363eb86cc8f8b39d415446798cf21a546fc87c49d7339a434f4e6f8d0639ba35fc6bf0fce1a7a75bce270b993ad602780969d6701f4753c05f03ca3a9c758c2530e163a663eb87169d2f3a64386470980be3a9a365c6d70faa1b2a35ac081008a025a355c7090e221aac35a86c10ec63a5a757c6db015d3ab605786d70db61aac35886c10ebe3a5e74b806c9d571f243af4ea98e221e4c3b14ea783ca0862752c3b5081d3a8e04582a71d431b3474fc7d70e413a7604384ab01993a6e3e486e29d331f2436d47258d6a1c9274bc007081139ce04081891ce53a563db86ee9d27111c1ff4e319c620a9a740ce810e113a4614d831c9d1f1f5438446eb8fae1baa3adc7d50eb53a3605786db0d621d7c2034e8b815e3a263758e878fae1b62742c3a3071105b6041816c9d0703f409d46e58dca1edc3874e818faa1b02710c0871c4139fe35a87109cfb16bc733c6031cce1eaa3d6c7dd0f5939ee38880af0d6a1b7a73cc1e5042d39de1538e75815e1c7c3ea86d69ce7013404b47c1816a02dc1c646bb8d761f0272bce690d390e1e25f848c82df020c0b74385870e031c1c247378c661a9a35ec3e90a2d07ce35e873683e307c40f986808f07395c35f87390f0639c619986770aa139be7348e6a9cdb05540bd4e6b8d161a7a700c7cd0d6f1adc3ed8e008fbf1f34395c7dd0e551cb63ef8e008b3f1a542cf872d0fb539a63f38e678d7e1f663ec86949ccb388c0174e638d7e1d2a730c4f90aa1397e347869e9cbb071c1ca4e5b8242146272cc6bf1caf1d2c1ca4e55872a0c24729c74b0e631fa439847978fbe1a52396c7dd0f2d1ae639683950d721d3a728c7e70fd21ca2727c2eb1c4b1a54712872c9c9b070c725c3951c931d34723c6b70fb61a523e3c7c70cf11dee3e8877a9c8b1fa43c14e438d721cd41844e418df238fe3e8872c9c7b07dc14c82609c770a5c12f41c5854a07141cc44f587ea1232276c4ed017213d271cc68f06be0c1a71bc01900560ff271ac1e904d6097a087c5270a42043a719c2f502020492707c3bf1c1d327e04384b3077e11e264cc0fd0249325664c8c9f085e3252718c7091c5f1f5438f4c99887e10a464c4e2d80c603ac03a4e2b8ec238a63db86e49c4f1a543cf8e258fa21f7a711c1eb03da1a02710c4b508f1282e5058347166d387e07581a703a9387633086690526386e25e80cc9c3319ec295478b8faa1e2a0eec0fd024d07660ee80b503b1385e4e083471601385607882c89c2713243ad8e118faa1dc2707c087096611ca706c20f0bb5381604383b91c09382e0d585a11c1312bc2c94e0780c603bc22680749c0b121c25584729c071a541c987db0fba1d32700c6830d2937fe22e8dfd8a9e37ee34a87831bf31fa43ec4df783de097a6fac6830d2617346f9c7cd0f3b1f743ce4df188ba15526f7c4d509ce03326f6c7e90fcd37ae27f8501005d37a6168835b0661) (q (ReplayFast.packedGroup 6 0x1d0a718cd4b028e34b40d3819b065a38c40a681891a1138c6072828303aa3d041c7871b0e8e0d9a377cd4b1b3a361c6c586ef1ea239e46ae4e2f80be38c210cc279043137de1418f569b5301e47514d7581023c923f4c0791e311f9602f8e7a8fc7017c74b47dd8d1a3b1a3ebc07f1d591aae03086aa86d7017c1b5425180fa09423eac49b1dd91f4613e8eee8f9312a477b47c789423a923e1c0691e3d1eee24c8ef88f7301e477d47b785023aca036c05b00d9173e34285ce82b701ec0ad408f80f2023a129c07d04a5057603d815c82bf01ec0af440b80c2102a045c0790115118e03f8462880f0184203440f80c2103a206c0610819087602f821c8437017c10d413580ba04d2230c07f08c1119603f8464811b01e4046409180f20242175c68905d50bb634482ec8a271a1c289425780fa095a233c07f08cd1a4e34186928b971a142e545cd8d0a17323d2c7d10f8d1cd63e887348f3f1f443cf46f78fba1bda357c7c90d5d1e663e487a48e0f1f2438347558faa3bc23a9c7550ea51d063aa87408e5f1d5439746fd8eaa1bf23c4c7990f111df63cc877c8edf1e643b746fb8f321bea3d8c7c30f611db63e1876c8f431f0c3d047ab8fd21eaa3a4c7490f751ea63a487a88f2b1d243ca47798e921de23c9c7930f711e9e3c987a68f231edc3c847818f6e1e02380c7b70e011ab63eb86ac8eaf1f5c3ab47058fae1c1234ac7e50d291f863f186948d671f8434a40138d66004a357c6af00251ab6356801299bb0cb40cd828306cd335602f8f0a98bf1a24717474583523afa38ec0851c791c5e0428e3a8e2b014c719470d810a38d2239c08708e5027e040809e8137020404d4475810e11d2133c08504cd097e042825e84c302141304263810a098a36cc0851bed099604282648277019409d407580c601d204cc0810131025e0408096813b020404e416b810605aa0b4c08302d11b1602286b183123d82260c29f1d8909560318495019a0a7c6d4849d094e3d2a057c0af1e75086638a8252815f1ac43868f37015e353c63c8d8b1b56337403d819b050e0cb40f282570e3a1e4c3788f4f1eaa3de2057c27d043202bc6a58ccb1a9a351403c81e51eb902be12a80af1eee31d2057c05f033601ec13e8065065a07947ac825702761c6438b871d016a03243e487d70f261b1436c87210da61d1406c80af09823d5c62f44c181b2017c03d8c5f006605d40368efb0552107c23d84c10c9a13c46ba4c5f829e33523a2c27d18be3d6c612425580f609f46c38c6b1aba336419680d902ea00cc769421984323dcc63a421984fa01f410c8ea71a9508667b4827d03360cb410c807d19b2342407c817704aa1d140ad4f69834e3a0e0328e829e6f1c343588f691a9e31e46c58dab050e079479b8f79829e359279bc065034e04ec00c80f71e6d3da638686b11ed231d47b98f77829e35827bac5bf005d3dce0d38065027603f47b7c14d1a1d3da63868f691ede0864629814f1a893dc602682f902493dbe6358f6d829e35727b5c7d70e2e3d027b4c6b1034e019409d8019034e06347b0c0e501023d8279bc0e501023cdc0b88f61812e3cbe1a681d484e703940408273012d1c367978d4f0e1a362a7aac065034e04ea7a7c07b01ee03f40ad81771a291c366d5828700f607943864f2f8d623d3c7aa8f611e5d3d9e11d8d809e5f35841c8827d1e5e36b27b2c49b094a36ec2258db89e5f08ec6c081e11ac203747974f6184fa069c73c8cdb1ec236b27b1ce0b1b753d8606a80eb047636040f08f2f071e3d7e0ea835306513cbe02f82a71e5e1c8a7aec2530e2e1f5c3908ecc9eb703540ba8f569eb303dc07e8f371a07340c0ba8173196d340e66a81771a053d5e03e832d04ae1c743c986d31e6e000c0454ecd84fa03747664f0d84a61c5c38e87d70f261c8436982a701160e3c7864f5584fa3aca79bc07d03360cb479b815a9ea703ac35a4f4f84fa361c6a5832d1e9e35747a8c39101ba0cb413e8d9300fa08ec6bf81e30e2a095a74fce9f0e2d3d3e03e8065034e04ec07e8d091cf2336406a803902ee3b4e76982549cf303ac0c686b59c3e0d3435a46b19cf21ac479d4d71828a35c27a1c65505511ac67a18d4f1b1636ac698807b03360cb407d805f050e079418186b09e8709f47a28f431e413d366c0823b1b591c3619682570e321f2438687089e4309f46c38d4b1a5a336403e819b065a017407d80d504aa1c5c38e87d70f261b6439086f1015e056c0b8817502ee357468480eb1bf20a9c1c781d50356369479084a51e97368c2258da09e8b09f43778f439e863534697819b060636b407d871180be1c4410bc05f0476085c6c04f4384fa086469283031d6307943afc07d00be3ac210cc1e500fa09f419682570e321f2438681e500be09f410c46ef808a038c0318d871a9634b402e86ef014603846d18f430e321f243af80751c0e107c2258d9f1b420ec42034f43865a3d0a377cd2d01f6066c6c3832d00fa09f47a2817102b61bbc3db871b04ae078c7a4cd7f1e8f08ec6c94f45808a018c0718075010209f404c8f410e2e1f5c39082a705520e3c1c88d5d03b2369c26d86551b4539e673c8c8d028e34e273cce791e7d3d0e13e8f4180fa095273cc05f050e39e41818d251a5e01ec19681e504ae3cbc38c4ecd87220a9a73cc28700be39e46a6807d1d99) (ReplayFast.packedGroup 6 0x336670d8f6f18e931e60d383a303b517062e08f748f6f177434042558f6e0952138c5810b45095663c8c6b1eda31e4635803f04aa034466c814d04e2342212acd93007e31e4635814d1a1209c466c8e8902e209546ce8ee71e79095614182551a953a260788da91e793a0603e82831d1137267408f2284e309c47394d359a6a3722752c1a903160752751c4fb0a2d39e670e85a29c5b18e43524e1b847a36b26e0c065036603326dfc5810d5136a60d38da89b5706d409d4da9875607526c5c6430d4935fe2d985d28c2b18b430a4d6586920e226b0c2b71d8535760328f289ab315240af4d57836e0e0a6a5c2371afd31e663c8d929a8f0a440db8f1c815f06dc0574d318c9634962dc86169a1f13ec35e4cdb8b3a1322660c62f019931e611e803f807e31e46e044c1836601942604c79807e36ac6d646d39e46004420346b1862a1a021b3c27b0ca21892057c29f1c35028e2d98616807f362c1b380a3007e1b4c0578f391a9902be35880af0292050c6878ee71a5d1d161678330815f09ec0f28745006602ba3a2c149196e3b9c0a18cc08d6303743db8cdb18ea05d411d86b100763602377c48301191ac613d823b1b02078435840af81ba05d405746d3807e09ec1b380a30dde35346658d4503ca03540d482530e323bac73a86d30e8a314c019806d0f7235742618e2d01e6355a3a2c23b0e8a351c0b882548ddf00fc1b380a31b52336c6b086ef18ea051c6978ee71edd1bbe06a827b04761d146c0817103c200ec358c08b1cf21b3a01fcd4b007e361a1b3c0a31ab20d9c63c86ef1aca05240a18d151dce34c21b3cd5901460d9c63a8d251a1e3b9c69786b102863582358c1a90d61349637781491ac10d9e1b380e51ab2028c6928dbe9d370ccc74bc6e30fb139ee1db83fc9b7f36a46a243679ab2028c1b38d259b52314c0a48cf51dce050c6924db7800e101a1b3c0a31b520d9c6a24d599b16356402280e31b56361c13d8db69b7309ec3288e7a9b6f01d4703823b083e112c6db8d811b7207841d88f231b771c4c3b2840a9b571edc01f8d4a9ab335646c5cd8b0f6e36aa6accd591b0e36ec070823b1b7e360432a81e104f639ee15487231cf33aec7914d599b52352c6ab81e501c2356432a8d5c9c7b00a41094e3b871a0d0c1c54da79b4e0e0a71ace2505d138ce30b85b30b82084a718c18903a938b606c827900fa00cc7864e2983520e847af4df79c46084a6e1ce8119a936f673a806c9b531edc01f436783520e841b34da7853e1a926d2c3b1080d368e08186bc9b4313743344d5d84f238b41294d2d8ee2132260dce450a9d00fe60d8d5d014600fc6358d930292342477381431a59367e1838cdd9c8e1cca01fcc1b1aba037413c80a3007e33640ba8f4904ab00ec0f180af81163ad4129403f9aba011407180dd032601d401f8d09015e364a10cc07d03c60862057c0e3010209e403e823b1dce35fc6d38d2d03c601741298e990e423b9415482550caa06dc6d18da5089612946d0403f81ba364c13c823b1afe369c0f1803f04a61c6474c87070e42080415485c9015d306e0518cdd19b20d6460d8d7f1b3e34247a3814d18d5367e6cf8d92815f19540574d9f86b2336460d8d7f1dce08ec79f4c1b81aa06e460d807d03c6392c10c4d758ea60e526b8c3bd07761a026a7c19d0ea933766c980a30ddf0e8407281a906cf06340ea42178b021a9207cc7310e5102be6cf8e071b45028e05783670146353c6d58dc303ca0a0c19682ff01f1028e0518367042e1bbc6d98dad1ac233740a78c7499bb336c6b083911a9a05d47b3827b0ebf035401d8da8842f02bc1b386ef1a9a028c66d821705fe1d7c63a803301aa35c473f86c719b935c613d8d3985fe086a66ec06d088a36fa3afcf4d01aa09ec01d81e1043a1c2c74786cd0e3e022c1538171071e387a10bcdb3063e34bc17f819b01f6085c79a4711843a1c3c7148134842f09ec38840a386ce02bc17f8217014602bc3778c751eee33743af4273809e06341394cdd834e3dbc358c04d0d611d7e18f8d2f027e343c0c48f7105be0c821b4c18d012d028e1b380af05fe085c0518367015e0bfc66e875f1ac236cc6d680e3008a01d46a6807b01ba064c1c8827b00be08ec6c08dbf03c208743878e7f1d1e1c043a386df0e3e0da424a8f650fa21a5c6de8655036a36ec6ba8f328ebf079413d875e99bb028c7a28d711a71028e1b380af05fe028c10bcdc31a9e36ac141832d03ca03e612b87191d760872051c04501c60d9c02f80af05fe09ec3778d4d1b6601ec0cd8f45034e3d4c0b88075014603e41c78dad03b6085c73f8e8f1b7e1b7c38f8f651b7a16847a18dba8147107c13d80a301c236ec703844b1b6e36e41d8871b84361b16754840681f3069c3628d0f01f2038c02280751b5a066c03d827b00be085c385870f1cfe3a3c6df86eb0e8e1b7c38f815d06d23d9415585490d2e36f432a8f628ddf0d9c13d80af05fe3ac21b3c0af05fe352c6ce8d871b160cb4141819b06ce336406a8f410e321c6c74c8eeb1cea3a6c3a387210da633741c783911aba364c3778c6b00661ee404581710e8634b40d381d501e6368c15484c300d91d0e07d81348ddf336406a8d871a963c8411d8e1f1afe05c40f18df686cf352c6ce819b1b0e0a0c1968d8b015e0bfc3778c6b1c6235741c883671ed6))) (q (q (ReplayFast.packedGroup 6 0xdcc34185fd1d36085c14f861b0b023f8c45a88cd1182399c45c882109b614e445248b59b7e160410b829f1d3617f41c08fe306e63f942d18dbf042e0a7c341861b116a03342c088cb81e6169245ac8b51cce232a7b2ce47037a3d927f2c82109c63dbc06648218b4e123c74480e510420d540ea4fe388f2327c2dd85050d6214c274dcdbf06b2160433886831e32054474d4fe1896e18241e184749f9f160410b8dbf1e723e647e78f69062a13ec7efc7b70a513f7678585a69ccf19b422e8e669fb33f6439f4fdb86aa2492487c90f0226045c4b2490f921e04545324fd98f1215427ebc6330d493f5627d86809f3f16bc2e54f5186e61aa2796c3cd0be6172a6e7c4fd0b4215741d58f4e9b6306a47b54d558b62174a202c5af080a180a1f9c5690a9d0f861f083f3005d354600c8f2c9a6f0d7c1ca4d25810e021469248738d123eda3dfc79f0f7d21b62d785cd0f473d443d146bd860218060408085056e082413a43018d7a21fc6a8887910ae1a341808e010d2617d42f7886710e23e7c2d883590d1a1a0c7238733060e08542a5c4190bd10c0618086bd10fe36fc7ea43018d7a21fc6a88fc110ae3ed444088790d1a1a0c05f80bd010e02140418e470f9a1fac34985ef10e2028c439864b0c3a34dc6d88dcf1aaa1a7434d8601060215942a584f70ac621b26e4cdc900d9354635e887f1aa215144334d518d7a354443f84e51fab150c43746bd8d7a209a7e9c67b0a613f4604380830abd3f3e27d85810a553f362f78ece9f93136c2d54e43810e02140518081004e005c7e44d5387a2172a6a8c2c50cd120a62b28e6e900b18ac33146bd900a1af44144d23841e1752414c34f0fe6204429a88191052055472146bd9f823ed441e8813010e0204041834f0fe605546628d511a4613ec28b8545028e202c62686bd089a203c23f8d529f8334f41a68fc10a7a20427e0c34f1f823ce2414c2d10d061a543a08ec9066620a47e5c3591b7d3f26248848f09b610027e3c20b04e93f16166811305d53f0e16682ea9f83008c00b832702493efe3138fbd8f261b7a7ddc6830d293ede7128eca99f3021c04084e1091d333604380830afa157a661c085198633340ba817719f133366618081010a32ac0b98ccc907b021c0418fb68ff71fec08a811310791fee3fa81170ff53ee67d188ce9f6f13f42b04fb58176008c09d4fb384ea209a7d8c4bf1f5f1acc35d86569a7b0d344134ced8d661e842e54cc3810202140418cc31a7a05e46764fad8f6218126d6c49f1b593eae2d8868083e70c240f986929f530b447d34f97810e020c281858b0ac5390e043881319b2206267fc087010a1852668c0810106331e6638f9719fe05dc6684d419c861fb2663ccc71a8137ee27c8dfb0aa133c63978cf08fa702040418d3f198a05e467741f383e61f4a7d3c1551d353e961678e4e9f47021c0418ed681f31a3416882eb01f20c227d0c56506ba39ba72ac68d05a20d6c72a4f9f859a0d2c4164f9d810e02042474f9b9c8e1ef27ccc5810b4933c63e98692998f33c40bc8cc69f2f05cc0ba8cb08137014404d4f958d12391a0fac1f503ee1a027c9c07d04f21b7a7abcf5706aa02627c8c49f076a103c78384669f1f03d42794f8d89460ed42074f8b9e3211e27c4c07f09421d527c3c28703463aba7c2c5970aed3e0e0788f81835203327bfc0f11efb06ac0664f7b851a09a47bcc1e904bd1f9e02480748f971f9c3e54df39be61a4a7bbc35303a93dbe0328f6e9cb713ec72d4f758b5e173a7b9c67b0bd13dc60a38ca09edf01a42974f6d81e6039465c4d9d893210b46ce840c9a1709ec13f8d0a9dbb022c75a8edc9ed7021414b80cc9ecf184c64f4f658e9a0e527b1c057005d3a7e2dd8680854f09e41538e9f1db93d8613c81e304a53d7e25384069d433a841544f5d8ca60aaa7adce3f0e9d04be07f8168825304bc00c81289eb30fac2e947af89fa145a202c5cb0f3e1eba1fdc3fb003a101232ec6b30d7619727abc0e901353d4e1668f518e5e0ba27a7c4fd0a313d362378cd89e971a0c3594f4989fa14727a3c2c50cc53d1627d851a9e870fbc28f4f3f89ca16aa79ec2cd06be0c22303c6b30f62181a79dc67b0baa174c02b83bb07f93ce627d85189e6f0b4c17e45d987ea176279ac5b30c213ca6237855a9e4b15a42a94f21852e0e2278fc66d0b953c6e2db85b5005d3c66281855c858316042d342b185620b02787c63b0c72033478584eb0b4d3c3631d80cc9e17073c0e580cc9df703c40ea4ef9878e123277bc6e30de93bc612d86129ddf1bf434a4eed8b661752769c6890fb20b3c37183349d8f18b43304ebf83d20982759c07f00fa3a9a758c1c302f93ab625784eb01993a9e2d786068aab13e42aa4ea580be1d8c7558e7f1d5e002c7914e89810203940664e2b80a2026270dc47708f20ee42494db38d9a1d726d6c3b5086636a62038d9d9e1e01b23e3c1ab01e63c6a09ac05d0f8e38ac09a443d806e036421e806c9b0f16e43084d81808a02626a6c5890a06156a6a5c1ad020a05a2697c5b90c953426327862499b3140c2bd855a875703fc0d2818302d109560b4816d021a156a01fc03f04aa361c70d8c751eee36b466c80f1075634bc0c58da88757353466c83ab01e2066407d8d4b1a123a946d94d09850e34226a5c1e1046e3602684c3030e21) (ReplayFast.packedGroup 6 0x13842d350f785da0bac33b86710a2617243494f15858e3c5287ac4190a5143ce26e8660a1e3138433050ef8d4a186c30150ed8c360a8433250eb8c36427a874c2cd05d1439e0fd9002a1cb13943304f539ea61a52831d06304c1438e0e190e186be392a86fc1fb0bb542261af9088a1bb1f8471282eb0efa436e33b8512a1b312fc2d141678a16059c2ae50d79dde05ea86ac3790d51434e82b8512a1a30efc2598474a19f113c0258456a19b15a41af8e6e913f236444f50cb8b5e3ada864cc5f05d60b3455050c782aa2542862c5ef0be6294a861c4790956124a860c1bf128142fe2a18545174542f6064838aa17719bc34f50b98bde17c45db50b7864a0c7a85ac6830d0a2a1a859c3ab0b4922a646c88a89107236444150b188f2032409d50af8222317a856c02b003a04aa855c4df019942a61128318a14f06e41ca50a58a0a00ba851c4e10b454286294867b0bc9427e347835f0d39427611285ea87870f0c23c509b897e195a82cc1191f491d1682c87449f4b1a247d25099896e0a6484c50878786421a831c28d20c54266133802d08f1425e29a8539174d425633d8528a1270d6472b50919f86394434e508f87d63552846c1ad020a05aa845c1310a5d422635c8fc2a10f0ee42e950858bde1962804ce470f2e1f3471f90090d2522d625b88b508f1420e1f5906ca103070c2cf507f805e0b8c83ec5070d0141ee28381370a6140f620c903ca0f339241cb47ef8f621fbc34e50778d061a1c5355075834a0332839ce470f9a3962838c687023241ba41ac8d9106941be71282eca0db082c2ed506b92aa17bc4a9506984161752833c4190bd541960e1817aa0c70a64331506181fe04b282fc1c316e5417662f8e16a0b70aec33450599db21a72303c6850c0d415e33b82ea8c0f16bc30350558532192a829c68b0d1a288a5fcc0db17f1000e13e80029d03066c740502b896e40aa7aec0e11eb93e1e02f8f869f0b126c7c24d9d81b6367209ac1a1026934262538d088e3b19f438e4c7981e231e2828c03b011d404602f901092ff06744bf504f894e1032377c0d70ddd3e0e1488f8284a30a0c12847d581be1f523e8c0dd0fa11f260d187c8a05b125c816500f8072403a378c1b30de141361af8e5e9eaf03a47ab47b981a21ee280ac29720291b6614a86d8a09708f433250498d121a52823c57b0b4541161b986a68e3b0d041a3871c86d303941b450438cfa17a2820c67f063936a61d8840a8d5736a4355503f897a06dc3518592a07b140c2c58528a077162c78c503987a23dd281bc5b10bc940d6293831c9b03038c6c041dd808e0772819c4fd0ab904be0d8812ea0631a046b8902f8b7a00ba816c3b308fa1182815c60d1f1538c60d380e51c6140a602184370b920f5a813c6a5071140960828ec0a04716fc2368610a04300741dc88b505a636f2682cd11185208e4682443580a2025a1eac435090600f406b849907623b743ae8eab0eae1dd41ea85370991407e1668678a03b1b3c3838200a0371c2c791501982223ce280bc55902d5405619b870ca0273ce41fe500f82f2403a808c07d03ca1ab2807c0d30119402e33d851c9bcb01a403385e89bc70d241c14d738dc21e542b94d3b83c2087246cc8d90aca3dba3efc6930fbe0baa61dc3a70b49236661d843111b1005600f801506a2402a64ac1e50fc9236661d806911b2378a62ec2810e11236661d844511b231742d080691ae6019403481431a75317603484451bc930ee61d806900c632523e5c7cb1cb130ee46c8f6f0b4201a40328063201e10bc61d814518b91c863828720a01f1684032806318820514630500d9d56103a805c3550249402633882ea91b315042a288d8a00f1cac7e14de3888211146f1500586960d3c09250038b621752669c67b0a5933266648d4302ee334a664c17902e63322800c68b0d353ffe23786109e0307847804ffd86ba39aa7fdc3b508c13fe639582e89fef1ae462f4da9802200146d44fed80ca018c7f64ff18d821d6c2034db39b660232062c0c5018201a40328ff10b253fd603480651fe713ec2964d2f8bd234bc2f54ff18a0614b27f6cd271fda30a403280631fdf04f461a4fed80ca349c0318c589a4f349c0a1814919c9349e67e813f1a4d3fae0ed834f03ad3fa6093835302553f9e1af8e5f1fcb0e4c7f1c7530fe13f6e03480670c6617aa7dec5b10bd13e9e306860f0bc93c0613d87e48d571aac7914ef584ce0d1c1304edd8762108c2034e9b83c2399e1448f229b7b145c0954bf9899236f43ba4add808a038c03a46198b721862470c63f0b721792378c29b1e01056e1dc847280070cb4378815b0006003c47046f18de23a5477586d104a20014045497f8a9a057a471c1a305163bd2470c2791db91d0e0cc8742917301740d086de916b14141e1868090bf3ef431248218d1a36fc10b8581053e20847e788b510f22a8c58e838110be14e458748b58d1a36fc10b85811f9e0de456a829f10c20df442f85391581217e2d18f6f1bdd20866df821710423a6c1ac86710d0618f45fc885f1f4e25fa42fcdbf042e0a7c323863d11c2238c2c08f0b0b49208674d832b1b7e085c14f861b06b2160434686710d062084430885f15ba26ac3238e67159222d41bb8ab31fb605540de8739066522d61c180cd03a6138c2d34821842e191c7e78dbf0702)) (q (ReplayFast.packedGroup 6 0x124273dc083010e158273cc13719a538de09b831c913f0c6c1168320907347b483e45b58cfe0c6a1fbc3f722b900861aa802089df16d41f385d28007035400140218baa008471b8e791aaa400c2d883e703f613bc331861b1e7204440c585a50aca39ec413883905da1ca46f69001113d20e62a2883889df00846aa83e70b6239e471b85d509de39ee6f291e489df02c42774e7987f2457271bc0211aaa400c2d883e707f208141158e371e72179c0c58f029c6f13ec6f28f390d02479408882cb1142393c42748a18a861514450489f8a8a22c2010c0211aa9079e18e831b04420e22010ce7b004219a41a48e371e76381c1a78329048e09240f385d105ca1a0204dc5650b490086163809b056a227c71b900304220ff4013802124463cac78581cb09b239e2795c5ab0b4a3cac0c7489f913e39ee80185b1044a17a41088e7a913f38dc79d8349069e400c0fd8211040a1ae41fe82e5004e40c242cc565211520d62ad85611a9a06c406646b9906a220c46c88af10b2227c1af918d059a166435c515181de091a573d15115cd488e02a812a95e72bcc5bb4fef8a8a2c4a0c3c57b1a4e061c2d24d278af63c6234fc5650d3d31666938c591fde30a2910c4fb2061487e1f384ff0a3948763158612a43719c434f52198c36159435052178db2179a902c087240948561ae8332a41f47b4907521386b6288a908c6831c91483e2818680a41b0a341498612a41716cc801862b1ef6184a904c28d04bd1bbe01e86eea40f06b4082813aa40b0ee401751fba3f62c2429c8b1aa3f714d48fd5087a10e11ca8ffc3c108e545468a8853f23fd1ae635c82e8a0ef1a2483b4f3d8d1e3cf2579cb3b06b62bca901c35d07294806169868082c305842ae51ff95722aec29a8ac289df19a42778662a3c347b43404ab5a3c22ad28fec35d152d47ee29f8b04a3f32d641ae8b1ea3ef0c740848680a3eb02dc05a8388a3e70b5c16c802ea3db0b748f651d780ce030c8eb453393a627fc29989eea3e3160c2d351efa3a2456a277c4b109dd47b616f802ea30f14f42a18b8a956b2c041b28ab4a2b7456c8c38bdaa3cf141c16f8680a3cb37ac017811b0a3145668f391e522b140fe81f8593036a0c828f5c52923d319fc18c4ae795ce2b5a8a9c535153544068808b4916b214cc5b35101a202454a8f3cbbf17de14cc60351e58a7214d45d551e395ee0d9455651e186be0d7455251df96c215a45b351dd8e6a1fb2080c10102061a028edc0b90192076a8ecc5b320d1475e03280c107120c7a8eac1390a61474e2848474a0e71a148394469891e386c2348e20a3a314f42a289c6a39f14b46d58528a39b1a2c3468af0a39702dc05a838aa393168c2d585851e15471e54885f114a947162d78602a387091c3f38240a383159482651bf89ca46828dec41908a946ee1af8392a3630f448d851b98b023f5a8dbc36d1b7d46d620c84db089d46ce7f1869ca3630f3c5c251af86f646b631d86a69e1f3c3c35244d389c6134c06651ab89f646a61669149a292146289dc41b0bc9173689d85cca34f1a04817c5bb205d45a62de91688f471e8c7ba51738aca45ca8d2c203041a00ba8d1c2250b76104c2f451a18832113a8cfc41d0bd93a7e2828e9e9f9b1a343428fcca33b3b54264519b8c663f5c3318d470cc14666070865304fe1f128cbc2c709d2199260dc3d1079e2df23cdcc1b0f35173e2d685cea32b159475c51938cde15428c8c4192139463e1e385cea31b413472890e88fdf1a1472346058fde16bc302518b8d123ae43388e4e8ea31d441c94fad8d6616bc7d64e5d9cba3d6e7ad82ea9c4f389c7ba50ab89a242aa8c4c45d0909432e34290caa30f15045c947518d761d421c3c45b070d11de25a8476a30b141434051838d0641ca8c0c45b1df145fe30e909ea2fb045c727517b9c8e1fac3505179896a11d28bbc565228945d62d89164a1df159487751738c361a928b8cded200145be31c84d70cc145b620c8456a2d70b347275169843e17a28b3c61b22cb10642f251638c36159480051618b62152a8afc04b0485453e22e914ea2bb08442ed515b8a6e14ec5d4515997ba14fc5ca4ae795ce14cc5615157859a1a3418351559ed214aa8a9cb530a7e2cfa8a8cacf0a722aea89ec5e9227a17928a7c76f090945360dc8e4a85c30b84171802ea187430c248514b8fb239146f851498222393a8a3c3b908e9415e82b8550a28b39a48005143844a16c42f34fe59fca1a728a0c22f0bd544fe2f484b7227b0a743255065823241922ebc5b10bad39267248398981330242f785f51759302660485f317692bbe345868d15dd3fe66fa87cd0cea3fe289dc6710f4544e62b48eb8a26f1a24777513587ea174a727c6891c9d44ce342910ca263044c0de9088a25f16f4340512d809a039c04b512b8056007409245d58b6e08142ea51298b6e081c2ea5127844a0c82892c54312e1445688a8664a2470f1c088851ca243044428c511f80a6147288ec35f1c05446e71f90e8a2330b6c1a051178cca17ac88ac23308ad444e30d90a09be737cc7cf51118a862f5a887c6871c8d44367138f9ea2171cbc33882e8a213039404b51078cfa179271ac2cd0d1238d2882c7a70ec5437634390dca20719d43014ee39dc619a2880c5350a722d0a87fc5350a72272a87ec0c703a943ee1628da0a1f3) (ReplayFast.packedGroup 6 0x21c2ec4c97919e140c2b145d98abe325c46745b787ea402c2ec40a3810a021c05142078b6e081c2ec47bf8be21efa95bc58b0d4946ce1ae91b3240548be1ae922f24054ad61a68300a56706a418d4cf18d1a33c487452b185763682957c21504853aa6754840ea537384c1314e2b88aa115c94d848b891638aa6d9c0d704c611fc6d952ad88fe2fe2955c11912a94aa62c78e2ca54f186c80052a5971a17bc5c852a392d6045c489463b8c76198a950c1fb1f6d4a7e15a8221048d4a761bb86609a4718dc691529b81d2038c22b52998d1e0d9472b52978b72184a94ac5b90c7a184a949c6851d9d4a4616990a8a51f16e4946c419251718f42f252898be64432943c0eb03ad20e641c802e86ef12f41bb52858b221aa2941c32904814a0631e85e6a4ff140c8ff527d8b36072293dc05b01b209e436e527989f63ce428b805519311e6e27c85af07a2172c22e879aa4ef3ce402a8516a4cf0d941688330a43b12f41d24c2f8b724872380d2670e0230ba93ac0ff02061572939c62b1b0d499e0bc8c2ea4bb410c18c51938296345a6dec14b1a0d36a67548da885eb012407e8e07045e08ec8c98dab063247a417a8dbca32703bc0248075089608ec11791928e370a1c38d519381fa01948f5813b017645768b49259005d407625386aaa00b03440364195832a037c3704fe38532099a731cde906b6398a798c22504811a6e2b48ded1c8a464c34d4d0186ea1aa267bcfe31a6d232e46585a299e717bc8864cc5998a32d2619cc33195133ae435811910593316680817519e530ce675817519ed30be667817319891d7e21183b103ca129c8ae470182ee34fa368c03b203a4142069c34f01a50e9614f864a81a70d3492e900501a605140a783a51869034e802926724ba0e3c2ca86d101a63ce402a834b024a00a42e881008da3053c0a28c3281a7034c0a78c2e81a7034c798875f0da202a438081c8985f051461752718d063eda937c1010249401679c80fd00aa40120fac1f504bd320e2a68c82992f325c2a68c92a4db12d40ad526b83ea1c5a934c3ff00560492933c1b91e72169402a817124ba0d0c097834b02ea05c409280fd029e051461651478956451a932c1b90b55498e16883328ba317444ef42a783c60a9a10cccad194e08646555261805a00ac1728d70a4bf04f4657525d8372381c2d5525b81d6069c0ed4e09836a382292bc04719314956023812a9d3703ac0ed47a99d361c4c3d485f6a3bb3a942039179801a445600887e4a0931cbc824501ba0362da40df8946a037071c0de897699b710a466d5011877245e27fcd01120352776237856093af15f42ae45cd93ae19b42e649d79ff21a4a406c9e3101a15144e2480d93c620344f085ef13ae2772407c49709952036406880f0832477433d91150c6a18dc294852d036a0334929c4e900e6115a88ac41923ba19ec2f582230a52465c406880f222a03340da8cd2a22b135c88a51dd8832278c302898d0bca17a430d8633042a08944f289a1059a494c34584fb0a5214b42b281312002477418549df80ae084a4ebd2551aa918164f19257134221944ee85ef0be627844e28605069626e44ee81fb040608344eb854313b61394332822b20cd275e406880f0c5649744ef87eb0f3a14f47ba89d7078e491a302c605069626e2302c9a10c0a496c929525d8c3618cc84f89e4a4b713ec20c91cf023a3d12302c6050cf619f4929880d101e0fc4818811d0a311816346853d13ae0fc4407880d07be47cc4ee925b13ca0d7c92e861b0c56277c302824b24c207e492f5261901a203c10f925f9bd61a0292ec5e5088e198292dc6330d02179c10f8deaa4af278c19182d3101a203c1128319063a06cc43289dd0bde17cc4f089c52346495c09b91a4a4af0d2c92b52598b76106c2f45257868a090415a919b071149561f792538a7a275a928c4b508e5493e33f852aa49b27bc29b89fea497150c29e89e88f7f130c1e686570f7e172a924c5b90bcd491e6f58516a48b141c2964e7781c2126c73b524380ae48127d6c6851f5935063478d411cbd49060d281689e2703847894e8583523a12779c05b1de53b762528edca47f126476e523d810a0a540664263893e0ed420341f784c6097c0fb8610a47716cc30952398c5a198a917d22f0e9948de3168612a46b036403643d78eb20f5a778c5b91de1401e80387ea9ca3394462f52339fc6480a918c60d08e948be39d922aa45b04647e1522b859e0cca914c73b0665489e08c8e4ea44b380434951f18d063d4a6f2c06900ca334c6f2518d85a20d6c18350b587de35527aec27f1eb942663069098a0a3035482850218d1242d21e0c3c12041407e344901e9c5f0934717515d8d8a399a845c20b20053d6e0898c5e9e77011c03a4f2b8c921a9a786c11918bd39062c385a69a4703cc76248d99cda22be7208c5e8c7318e4786437785263dfa1bac37706ea0332454c57d0b4d220e7ad920290cb16c469146b98ad2397a277c0b70172192a061c35306aa0084061834909c20d3c33486610542186c27788831152236445788650d160d747f244ef8042030c2708669058e3b8c3308cf909de15fc25b85a7031a123a277cf0b23e20332061c02107ee17541a4834f23de0fd427785db0ba607ec33d867d0a3a046c781802f00ca03040618389113e1ae2781c081010e)))) (q (q (ReplayFast.packedGroup 6 0x3dda3d1c077111217bc446477f80ee21c42f788788ed33bbc73646bd80ee20942f7881a8a1b33dc826407780ee3ee2230c83d0046005c7f4407780ee20041aa882680ef01dc46d81bf017602c40b881d708c214340b88023002e020c4278125022633a2230c8db02e2008c00b815510fe0d140928f3908c1196e1e38ea280ef01dc4134563824a3ce203bc077069a46e447488910ac60d1c43f456386ba158a30cc3731b7d180e3428e7c8ac70d442b1460187d2124203bc8e700ee106445685f111be16c483488268ac31a24734436d868a1af20e2c087010a186203bc50d104e01dc1a6889080ef213c3448081010a01dc41383470576158443f4077904e01dc473836d071e422c46f82250bd6186c07d85d911ca213c1a3887f059e1a2405d80b101061a543a986011f5a39f41ac832d1f6e393c6df81c5029200d40ed8dad1a8518061a3887f0ac7213c3448081010a380c7db82a103f609d22b0d2a104e90db603b806b06da1eb400b8023024a02ec09d80b10652075462c436d80ee218c05d8023027602f43d6889106520db41a4887f07060d6c6b681431a650db6194889110c602ec011813b06da0d240c5887f06b634cc09f8d1686db02ec05e8de285eb0b3c44142b7837a044c67d41ff87d63c0a03bc07703fe400c1158fbc8413332466241ff80ee209c099c081010a3f1a03bc07705ea02ec011813b10c6021c0408085010607fc10482a1047208cc11e90431a6a1eb41a0889110fe0d6c7318dc71a66337c6c68d83076a04cc32d420991be1a140408085104e0d1c13a887f03f608247db884e83ff02f405d8e3b0176008c09d80b1017a15840ff82b707060d1c16442b786da0adc18041ff8176008c09d81ff0bd617a43518fd283ff020404281fe8ac318cc66985e48903005c058807501760204041818f1e223a6a187cca70b9232ca17ac077061e0bd407dc22501f5118629b88c285eb01dc18788e9010a020c230838f0902446443f835d05ea14361a8882685eb020c0408017004a143411d822f042608e418f83550cd2200470f82f5198d14360408085104e0aec13a4481871e02f405d8c910711118669e8890861f0c3c04080850f4608f411d8fb2861f08942f585e90d4642520ffc22f1f6503ee05f80bd1a5d01de240830f03fe04c47e985e901f601dc05e80bb08c1120603b80fb017a02ec04380830ac219ec2f48461844a38ea0ffc1ff1f460c3e1878077017e02ec2c98ff311be1204230430f81f601dc18780bf0176009c00b85231f46164c2ca88df0902118428685171e720ffc773841f010e151c3bf875b04c63202240ccf911ce17c445684db08ad11861878027002e100c22a842f115907fe07d8077010e021404181ff189231d46188c770a9a12020ffc1ff00ee03ec05e80bb08c238ec04383111901118603b80fb061e1184240c0bd017638ec0438083062e17a433d8563119d11861da849f017a02ec041840f0ec639fc71d82ff062e3354623854d18d907fe1878c3f010e30f41da8083185a12942a68081183e07fc233846108f6120495c8c3883ff12948068768832b1d940ca40fb80ee0c3c0438085010623a407d81ff223221fc1128fc111220d746468c7118d2127c1da8ea918b907fe07d807711d20c3c4318fc111220d7c1948087191a0ed424f808518e2020461182e7081e1d743b187051cfe3174634822d18c600ec0f181fe81f701dc47487a310c603ec3d6889081f70d7c63e4077861e176430187370c02237c47288e70be203ec3d180770f5b0d341a1830080ef237c4488827068e01da3d1c22524b91ab633e831881f7176447288df0d2e02ec058808501063f044488827068e01dc17f82251b7e236c0ed81c718ae310c62d836b18a901de43f8061010e020403b80850106218c1668fb506b6308c6468c4f186e31c424f83b501f6093c203875d0d5a00f401d87a28cb70a040f2803b1ff1180639b88df11ca213c1a2865b0c020c9c94883008cb7239c2f888910f5a0c8c32d47ad81060d1443f8061010e020403b808510c63ed41ad8c23191a313c61b8c71093e0ed407d824f080e209c3ae82090d5a00ec631465b817a02c411283510592091a301c5d90c062394043808518de320432d85ff190d196e30180871902020c62686a31fa2320c46746038bb20c3c043808100ee021404188df11ca16bc628861b0d4618cc47385f11842314c6128c750c0632743d6819d094a1ef46138c6b050207943f280d501ae196a613c081010a326a610c5d911ca31443518fd1119e020424f83b5080e1d743b186cd1cfe31cc62e845d184215346138c6d045a08c4632905118f530860408083188e30841168231188a41446254c73810e02140418c4918ee153464b4c518102021464d85ea8bb316e4945430f98fe020c628808518e617641878c930d46322c196887f19230d1c413430f8bb20c3c0408085192219f42f48c9b845a08c47d94c918d0216e464888e4861f02f405d867b0cfe324c2f48c9b0d460c3a64dc08318a202146398c8b0682326a187c30f1c75326e196887e9927021463980871926326c2f285ff0b722392648c08518e6021c64985ff1936237c05f80bd1e6634c467c900b11764ae445683cd19214ae601380171176100c22e883d119d402e27284569e6702fc05d808701063ccc2ecc08318a2) (q (ReplayFast.packedGroup 6 0xa74655870919512bce0068cbc86270c4c6574ab599660c3c2128f5f220a17da550c5ff1f2123ce03e8c9491d7129c7558ebb080e239e0088e6691bf121c8a348dd804232f246dcca5029e307246ac27b0fca3c040f28ca70eff4054655400180021dfa467c4b300d23dac65581e51b71233611d8cae91871e4c3bb48c1994222fe2938cba8f4f409465740018002002c6e445f980fe125c36b4363911a32ba006c8bf1eba10ac13f865301c212640308c15001a101c3b18eab0f4e1e4c3ba85f70bf2342431384cd0fde1f643f587ab1d663abc1b1856d1cd50036329827f01c210ac24c8061001a10343b18eab0f4e1e4c3ba8eaf0bf2189c26683630ada39ba45fc42b09321c8c755840c885f10bc65e488d832222346528f55020a328c0ce819b197632c41d08e29016e472c1c1858106920762446c193240e328a3dac28b093a149c65d86990346189c7c287910f69221e163866901de0922441d15b10e315148c3486b8a7a4442433cb1f0a6e2cb2430caed16de0d6c599485d90ba2ac41b28afc90bb0d7c1ae8aa0909f2ad45794843956a2106420835d08c20d7c8a94841a3c614d441dcaaf104b0d9457d481d96b62da429a8b769023283c500853513e1203e1a8880290172d644a281191485201e08c916a9007492c92647ffa3da0c6a3fec1390a551fee3fd88f3022e23aa3fdc113022a263a3fcc70119f91fd61c887011a211fce24c859d085213323e9c5851c591e8e02b840288fb11f4407477f85121b5a35eced50995181631592488903045c08a891488c30d741af8a9e86db042c0b4432781de3cea0ffc35f23f9063e56c8b2106b62d6a099c11921b6393a07dc3c71e8901de3418e02807f08941234021807e00840998865004307fc03b87f5068a1dfc2308481031e17cc2f788a50c0a1ffc0aa802102221af4446836d064e0b4c112831906e6106407d46bd8d0606f486b402183fe118424087f5068a1dfc03b818f0bde18143ff815500421a0c1a587a31c8e06f43a687d3072a0c8c1ad88608c0b0d4c3fa418f8fea008403b8081010618143fe818f02421af2302c6052032181403b868303fe1fd41a2877f08c212043f086fb02aa05fc73681bf037a23543d180d31d45181635e807688c307fc3fa83450efe008403b8081010620f4230818f0fe60d2c3d187f90bde18143fe47f98102020c230818f0c0a1ffa3fac1ff007e01dc42485ef10811fce03b88c10bde22fa0ffc1ff06a607fc01f8355100518160de838f08c2330c1958461017a02ec0408083022a33a41968cc71f2e0e220ffcfa303fe18141a887f48c0b00843fc81ff0ff60d14043808306a21fcc302881d1026201c0aa81bd08ba35123fdc085185d07fe3fc803f0042008c00b8085024a30bc0ff47f5869620220ffc83f0fea20ec421845d03fd1fe60438081091e01dc67c84dd114107fe04380810106340c0ff8d4502f2332a01fc03f00ee0b9c3fc80210ff60d240408083031e04442a1854510163e94437480b9e7e3e9443347fb8046005c2b147f985ce005c011812b0ff200840408083031e1fec03b86830d7a391c3f08e4f0f2e1f343be82cf1c7e43dc435834710211fe603b802105ce005c011812b0102020c0c787fb0d061e5c71f90e705d907fe04380810106340c67a403f80ee00fc2f781ff0d7a14f42d8906910211af629e88be83ff0b9c011801703fe158a300c3f51e0507fe01080810106063c088834900ee1a0c34a8e4f0e5e0b3c17690e70efd00fe17380770046005c4128545114a3ce4751812507de0d5435e402180ee008401f87f90c0207fc2a288a48c0300843fc803f00ee021c04088dd0be6229440586011181209629e88c08ff300fc03b85ef0bea1fe4451880b1a1e22fa405c53d00ed1fe60ff85b10ba60fd429e8898807f00844278077007e21242f78841026716c48348802807f008403b80bb016204cc0ea803f06aa20942fa81110d7a202c08b8f43102100fe0108133017602c40ea803f1c9e0b3c1a4877e890301dc46685ef119100fe7d1803f09021fe42d8906910191fe6051845d0b6241a440e44818b6241a4409403f814604cc04380850106120401f8e4f059a089442e448180ee0084240853d0a8a230485a88a48903008405d80b103aa02f404384810b6241a4164818b1a29120603b86830ca21acc72787b1220504ce24081d110e204cc00b8023109e049401080770ff63d0c44185f502261fe2441c1130ffd04ce00b8023109e12040e881251f463f041d480871a3a028c099881d102611744064871802e008c427848103a204940108fa3010621c446687ff02263f04677815506861dfa438c48103a23e8c0dc80770bde1ff44648113226e39b41a1887090c71a2c72b4481817602c47f54021817602c47f581b900ee02ec058886303aa0084150835524222022010c0bb0162218c0ea8021109e005c012848106aa084a240c0bb0162218c0ea818b017602c443181d5109e1204124832910f30894121486386860d3418082c5002e213c0108025069a084c0588f1100ea0c941244021909e008c00b802103a204941628cf9004e005c78890131aa9008605d80b103aa00841aa81b910c61d344048fcb0729218e35b8076804302ec05881d519f2213c0dc80770d06008478882a11aaa0fbc724853d110d213e05d80b10696) (ReplayFast.packedGroup 6 0x42408380ad196a04362f08680815b042408380a7197e041465180a5021a10ec60e80ad094e03dc01486e5197212ac2578cb7197632f41da854d0866101c550875d19561bac3b3897f026b119c1958c3c815b10ec0568c1c821b042408380a7197e007c0118043019a043460e823301de32e2086c023003e010c06680cf0212041c0828ca3014a02b60538cbf094e01ec65e843306c60c12052c0a5026a32fc0568ca1020e042405340ad804609dc00f8043021a04d465f80a50c7e033465e8261196a02b41348c1d0866050c2068caf194a1d9411686c9184a329a134c47d046a497c6524261814a178c65f8135826a0292086c0a5021a32fc09ac27f0e09043613084bb196a12dc65b83b5097a32ec2588cb9014a02b407b802b0032007c0118cbd0856101c3ae86eb026a0cac170897f014e0434651413584c2191c25b8cb7097a32ec25d8cb5014a09dc07b80290086099c655828319620e3437882ff026a3282130c0a504ee007c011802900860334130826719560a1461f42618046007c052802b00320b8428380a78bbe1a02052cca9050e0a046588cab066e32a413d8cad0086008c13b80a5050e32c400f80cd050232ac1448cbf0052099c38b860b057a479c1c140a599520a04655827b195a0a1c6588289197e09dc0148043014a029c1c6838904ce0b7c1cf860b23ed029e1448cbf096e32dc25d8cb5076a12f465d801f0e9232e41408cab050e32c405680f706560cf4651897f0dda3aac6138406814b0a2465f84b7196e12ec65a83b5097a32ec00f874919720a04655827b195a0a1c65880ad0152029c052827701ee00a434b864304c2099c134832b067a329c65181e10a9a25fc37686f30d5e1e5401a8575183a166c1874749851232fc02184b118611c6e25b86091f150e8602d849b0aca1b940218f71029e1e9c6578ca519460c441d08ec100f600ac07b8e29016e03c48e58383195a1a5c1958f850f1a1e4437586dd24f625fc13f8cab196e40ac65f4709834622341888cb08dcf065c621456d85123c8c38987790e9215b236bc49d05163aba10dc2931d89010e38d8c1d0086107c10d8cb9016a01d40258cb3086e32f2021c21b1972010c24d8cbb036a32840d581ad828a3292021c043194a06b465881b3028a3282021c21b19721b943848ca90322010c0d281a9183a328c658807b050e1b5a372c0db01be1b92187c47d1949086e10d8cad0e362dbc60e421b8e36307423e8ca50e1232a40c8827b01ba0c3c20f844b089a32d465983b123ba36ec10d430f816a1c24654827b197a1c6c60e8e0700ea1f9c1878031194e07843738f228f530a24000421b815a1c2465484a5043632ec0da81b719420c0c658474384ce11e41958d588e131c6c38440d981ba0364372cca508fa307211dc27f0dc906b638d8c1d032211f46528145194232bc0d68235047a08ec6518ca9195a329c03d828703c203743f247218f221d8238dcf71034e1c460a78ca48e1310ec60e4705995a08c61188cae8dcb1944155436780d200840668f6b04ee0a6c1488cab195232b40f28f2301b21c4c3a483670bfe233c65b456d8512125425c84ad0966189c65d8cb9196e110c06d85f90ada133236dc0db1de51b1e0788d5c890f32cc1d88ab4846708cc5798cac88fb010c21dc235195d0aa632a847c80871b6c6548cbd004203ac03186e5196610ec0218cb909620aa465a83b1090e32ac6d8829919621f1c6ae8cbb19421294181871a890f32a465e82a9196a1b94659843b1b523172154c0431972112c38240438dca1b6c6548cbd004203ac0318709196a12ec3638cab0502079402180cd1aba06a40d28ca11962328c181848680871b6c6548cbd052632b40708655119a07941408cb3194e0c3c02182a90e420802382cca90db61b1c65581e5197a1b9407587e700ea329c187803118ba1b9e385870504011b6e36d86e5809632f407580751c0e112465c870919691b6e65e8ca9197e32cc372843b119a1b6a372ccbd0ca2305236dcca7061e1ea2363c4bb01d6018c0428db1053232c40668d5d050e06946508ca306061d0c3738e7f1a7630e2005ccbf0ca61274070827708321ed4650805d033e002465482950bc232ac7c987930c4a189c2ff8699196e32ec3638f668013067c02e830300123abc36d8ebb001e0872004c00900161c42363c57b1e9e220a243c21d0dca1d0a142c5e3196a32f406780b9016a02dc0588285183a03bc0758c3719723294656865504f20aa439387790fe50a160f181fb0bc632d465e80cf017200d4219806d1b5a1b0436186c7196e3af414287050e4a32b413c8f6104020aa42fe830f0caa0ee465c848708e90a1607a8cb9050a126424e8cb50bc632fa142c0f5197200d41428d9d19690a160788ca5019e016c03e85e3197e0a140a187551942065c45f4c4582763282621c49b1c21236e65c8f6d01de236a61fccaf045a329a61ec5fd04cd30e64668ca6986f018c07680cc986309ec1408cad1e1232aa616cd711ec5309e2158cbc984b03ac7b68c1d184710a4610c035183f036c0364709983e1c2421484990819307e65f800d18291c2601080eb0852018c24c87631d5639fc3ba8c1f16de32b43848b32983f3aac3ba8429093212f465d8597166630566568b6f847a32ba599c0e10caa1332384c597197606ac06682770532))) (q (q (ReplayFast.packedGroup 6 0xa4c65f828d1956317438787910e8e0a44658816f9ee2007c021813b0a4e0bfc65d869911c61f241b5832b0a9205ba10dc043019e1b9465c802101b232b410d8cbf0f86033465a84ab04ae0ed465b416f82de328a12bc4331ebd08ee0cb8f8884670bfc09d423181ea086a116c60d1fc506b67529179081d04d63068478821310ec654401f803e32840568108800b48d4002821c8213307400f8f70815b11f40d640a59ee23072050c2311951017e25c84b31976153465b401f814a03dc0158105020e0424651807b015a007c0508cbf05260a7c14c829d195a32c46558ca901b20cb402f8135196a149c65d82bd196e25fc2508e8a826b02b40508cbf053a32a414c8cab03ca029479180ad014232fc14e8ca900be0414651829f19620a64655832d03ca0a4c65680d9003e032c03d80a501ee00ac3858ebb1d321bac757825702be127c2fe8134814302b40508cad051a0a3c6558ca9045a1c2c62e422d820a328c05680a1195a0a44658828d19560cb41478ca903ca007c06580a501ee00ac74c86eb04ae057c2fe85ff026b152423c8cb6814302846548135183a016c0828ca3015a0a6c65882951956036400f80b700f6029407b8043045a1b7c740872502e208cc0a7838f03aa3292119c0d9047632f209ac105194602b40508ca9053632c414a8cab065a32c423e8ca507220364153822f194d028606c801f020a328c03d80a1197612a409a8c1d01b23c0461c4135803e1ea4087c44519790286116805f01b2007c0568105194601ec05286df0e4a39fc0508cb1021e307423e8ca50fa2194465e410f803e017c0828ca300f602947578527196a10c447540a1852e32ac0f28e66803f02b405b81051946029400f8023014206740c9819b1976329465880af08fa0a6c65f8c1d1952149c65a8431203902b60828ca304c232d4056819d117d02b6011801f008604d4066810f194a3db41338cbf0d8e32b424e80cf046632c40568ca9020a328c03d88d4821f099c65f822d020a328c0c9810f196e099c65f8023003e010c09a80cd019e02b4654805f00f6029407b802b00521b7436f8e950f2609a44798629195617f43a14269820a328c0c98697015a32a402f8105194601ec0528023003e010c09a80cd019e1b7474a810f196e08cc6588109020e03dc01587e311e60bfc655838d0656057c2a484790c1e1a02130c267197e008c00f8043026a033406780ad19520414651807b014a129c1348ca503263a94130410f84ce32fc011801f008604d406680cf015a32a40828ca3014a128c0878cb504d232940c9828084d3033c23e8f6d0852407460e410f850a1a5c1338cbf0946008c00f8043026a033406780ad1952017c0828ca300f6041c052810f19760674134428584ce32fc2518023003e010c09a80cd019e08cc65880ad1952017c0828ca300f6041c05280f7050a32d409b810f071a32ec195819d1d1625fa133c043046632c413381371c750a16011801f008604d406680cf015a32a40828ca3014a127c1408193194a11f47b684290d563072140c42f23b9099e011801f008604d406680cf046632c40568ca900be0414651807b0212041c052802b0d2e1a8c3408cbb033a099c65b84a104d3153436e87910af1099e3048304826b02b46548267026a32ac0f28495020a328c03d80a504d232d425c8cbb033a1f92134c269197202b46548267026a32ac24a805f020a328c03d80a5050232fc25e84b7197632dc0ce8c271d190a060f28495020a328c05280191cce1c4c4798765033a0a0465d83b5096a32da134c267026a32ac24a80ad1952041465180a5095e32ec0ce88f284cf02b43728269197212b42f54135846632c409a8caf0622223209ac495015a32a402f8105194601ec05280190dba1b7c75786e11d2a39fc755876b026a32fc13384b3095632d465c88e70503125405c84070f76107c03a8c1c84cf0414651807b014a12540568ca900be1b7474a86e10ed604d47578eab046632c407b8029196e0a04133832b12fe32ec25c8cb5076a10bc2034281996e32fc24a807b014a017c370876b1d5e3aac36f87930bfa3cd4140854d197612e42578cb519720ed431284070986118a140c495005600642338465076a0ecc23d8cb5196612e425683ff197632e422483a1183904d624a80f7005212ec25e84b7196a32ec65b854d12fe0ed409a4233815a32a402f8105194601ec05280f70052066c1198269050a3a541878495097612f425b86e1196a32ec65b876b0a9a25fc1da832d0502119a187c2851d2a08cc1348105194602b46548109020e00a43db8cb5066e0c3c65543378336029407b802b03ca0cb44798c5d02be127c3858549196e3a6423c85fd04ad0c3e77a860b0d010c162ae8478857b1c6c3404285846609a40828ca3033602b4654805f00f6029400f802300861b7424a80cd050a32ec15e84990a4e32d215ec233020a328c0cd807b014a02b4654805f04d21b74011801f0086125446d80cc850b126c46d4269803e008c02180cf0dca03342588cb884670414651801f0046010c65f8233019e1b940668cb9095a12bc2558cb5197632dc2a68268850317f477a8caa84d33e3439087c884c344542074233997e0414651819b015a32a40848107014a00a434085b91dea32ac479822d820e041425484a71976043c65a40ad8626) (ReplayFast.packedGroup 6 0x3640b7835113e505be324863d0d2218cc05680d9118e37943239285019a043c5cb8bf30c3619c453781ad0cae196425f84c305422f1c4f9809521162fc40b78275068e426424741ad8d063e6a087c633015a18f434880d9118e379432386490c36043c2c881ad019907960898e4e835b2fcc3468adb0ce23d2c35d8659054227cc1a88225211601cc5378bf1048605be0fd886c82bf0ee423c410f8d521a4431980ad01b21a3456d8419021314bc29483171ee5036630d86831f6209c2056c82117e902ae2c891d4814b045408b890c80ff01fc08a8117122101fe4b4811314d101a6034896102262982034c115022e242a031c087096a3df202fc4db0925010e0d29286806b00d4672814d186900d60a381411851007e2df9184801f11bc30b400d8d0e37ea005c29f1f01002603191e4800b0a4c32f82c8800302b460e8f71000202b460e800501e21c42003c59b0aed00160568c1d021e001465a8527197602b460e8cad001232a41198775000e32e424d859704c1001e0568c1d000203cc3884005995a0024654827b000a1b043ad8e8f085e3c8c008840a800b007c021813b015a307465680091952000406780b30162007c17f80051976148c218826700da329c01b81e51c4630b4659400584f602b460e8001094a002c0cb8ca51eda10a40508005000e1b12005c001019e06b2004c01f00860c4c09d4001814a32d400580010972042465d4001801232c400580ab014a32d403480ad183a010c0008ca1033206846518cbb010602bc0b78cbe8003000465c80ab014a32d40068ca9006a02b460e8527197611042cb82330eea0982004c00b014a002465a400b843232ac0428001197202ac0528cb500d200d40068ca904f602b460e80d900b6010c0078eaf00fe32dc259800a801f08646558085000232e40528cb500d200d4021800f00173dac0668cb10532002a007cebb015a307402d803501b202ac0068ca904f6029465a84b3196e01fc77286eb097232ec7c4871f000232e425d8cbf0ca60aac1c780cb043232ac021821b196208c434b838b1e420bfc195833d043a328c007805f02bd08c601a800d195209ec06c80ad183a016c05580a5196a12cc65b807f0dc21e540008cb909723e1465d421b806a0034654827b01b202b460e805b0156029465a84b3196e01fc3708795097232ec7c4871f000232e425d8cbf0ca60aac1c786990fa215dc652859523b508660558035001a32a413d80d911e5078601b8439183d000605580a5196a01a401a800d195209ec06c8043095a000465e8021019a0a6465588f30002029465a8069095a010c65e8021019a0a7c6588009833e068c4604001801a029465a8035197e078465880ab195209ec0568c1d01b2002465085271976068c65e84450001079600f804302760c3465741e1814a32d425680ab015a3074021816f86ce32f2055c0ad183a3dc40528cb500d202b460e8035001a32a400f804302760bfc29285271976126c25484a1197232fc65b8cbd11ba0efc74e8445053232ac66a8e8f0d8248d421e8031196647b481840a582de02ac052416f815a307401a80d9001a32a413d821919790296052806503c2127c0b78cb683c300d40068ca904f603640d6416f82de32e40568c1d00863a742188035001a32a413d80ad183a036480e8cbf053232ac62e87131d1e1d94360840b000e48d2052c0ad014905be01a800d195209ec0568c1d01b210b424c86aa801b088c0338043001a32e474e8cb703c205bc65a41e1801a32e40338043095a07820b7c00d1972019c021816f197612bc0f0c8dd019905be0068cb900ce32f401a80ad183a010c01080cd096232fc13f87d702130424657400d80ce010c65e8021019a32f4006841d1969003624a80ad183a110c01a865501b2010c0068cbf097a12dc65d8cb708121d8c75587250eea2ccc3ea8595194a076c1c782ac82131c240d08ca0806b00d465640a1885a307a01accbd015a307401a80651ee100d60508035197e00840568c1d00860a240848f05019a32ac12b829118ba32c438787470f2205bc65a84a7043105be056816f183904261448021015a307402180cb092a042410c8cb50f8612e42598cb9197632dc32784430bf215b40ce81a303ca328c6588cab067a3dec0f08ca6843310cc3554109815a307400f80431ee2086c3b18e7f1a7204ea01ac021015a30740218231052632e406686e5092a12ec25b84bd196a32dc65d840900fe1d8c7558e7f1b5a00d4653822b19523e1c62e877f196102b660a88cd015a32fc6538109197a03640f08db8815b32f40108063015a32e4077804304d212b406680d9054211f4652801f053a0a6414f8ca9195632c41c888cd194e08641538e2f05fe0c0c6224269815a32e40778cbd004211f46528063008609a465f84b1019a0a7414c829f195232ac6588c5d1d761c8c7664269996a02b465c8cbd0ca223347038486815b042465e865508fa32940568ca104d20a1465a82950e4e1de421f87d5117d0a5623e8ca5003e1f446588ec1195d0a1613d849908562ccc3ba8eab1d761b4a140c4b7052630da134c47d0b3a3292133c035019e01b2119c27b003e010c73a8ebb000a08cc7b84261966632f212bcc1d01b232b4149828f051a32fc6548cab18ba1c4c3b28257196a10cc8274257983a0364656828f1952)) (q (ReplayFast.packedGroup 6 0x38fc72290568f4f232c0ea85a48ea31aa413880f31f31026e0dc809a8e4f24ec29e8944818b0314693857b0e2f0d5446585a5034a3cba376d2a3022a044c53545898dda3ce219cd213146904be29a8b5a818b0d1c1aa871106a2031409787a70e220c5e2a182878a7a2f72097c0c5068e0d541a8812f0e223d3c08882870a862a02143c5431f4a2cba097c711152a162459d40c5825e0d341a3835506a2031414387170e4e3d3c281833901fa14b418b854108322c4218bc3170a82106452a47279e9e044453f8b2d0ea225d238bce171486162634487971c7e42bc7a742878a0615741a6835506a241dc3cb8e3f050e1ed470b428786a20d341a383550e22159483b82870e2e25ac8fc858922f51c5e1a3835106aa14dc14345898c3641dc0e1859f20f212fc15086530cce1c5a143d0770f2e38fc5ed8a7f165a3c344ba40c58a860d341a880c5147a0d1c57d82cf06aa24fc143922716a50a1e14384190a8a2d0a062c6830a0604bc2ae858d0b1215941a383550e2239ec7378e4723060d743f59001018a186c1588543165618742f78b2923b22c9a097c34706aa140c0a88d4b0f52159409787bf0d061c9c3e487c70a5a3d3c20c91fa8f930d341a383551a961ea409785030a5a3d3c20c91008e8f3ff476c86e08e4f0d541a387a9025e1c443a38b2f1e9e1c9a3a3c34706aa1ea4097834d0e221d1c7a7881c8e8f1efc1a383550e221ea409783510e8e2a0429a8f4f14d91d1e1a383550e221efc43981fb02a23b4c12582cf0f5204bc7a7874712ee14d44b647478d061f8437d8355244e1d1c0be921101120a8413a47bf86aa0d1c3d4812f02a20d3438883510f7e261c6038a9516ee070c34487e10df63d3c2318bee8f7f0d1c1aa87a9025e15940a8834d06a21efa3e3c35d0fb23ae4371867124291efe7a790771c8e1e5c3ec87e10fd638fc37186fb0f7e2cb470b89351466419458f47bf8f6a0d743ddd21b24291ed64058c5f14851ea61aa83471a96140c29547a7930e2a5459d905917dd1e5660c8e4a8f273c8413a478d8cfa179a3c2ce971d911dfe1ad92628ed743148e3476586ba0d6c4944763859e45f23adc75b1ace19446bc475b8caa193c6b54751837a0bd238bca9113061c5c5b98c13166e2fac08c82f485630ac43314749821a0c823a3cbdd038625b23a1c8af08c51c9e590853516751c8e0898117125d1c8658e8933023228c238fc57b21451c46281858b0e2240ea38dcd171ada04f469942879e9e140c29680fd06710a0e14382831b091c5e601905f13051c4e2818f190e23352c295470f9ca23ff2385c17324051c26693857b2482169a382c54314f11bc642e88608ddb349c2bd90b28dcb18b495b46e186ba48aa252c365212103ce07984a48dbf037c3f946d3893a3c4a307c60f0e6d000e0cd8002893f127c7fd444388863082087c595021d0a060438280800b03d400246c58d4648722e8c5b9250107b60f685d08d8300cc80246af85223a12033c067247902660c4809884c3060c13046ab89f649da245c0e90915196628188348c870b7c8fb463b897a40fa314c49d2331183e7ed919a8c170b74897460980a6399219cc125025201543d7401f80ca02140f480fd00a600bc14b87171d7e0ce400f45f981aa1f122f0c0d51d42022a2efc1a30d323efa2c2c11f023640ba2bcc3eb091912ae1db8e92854f3f5c1538736894f1a0c3598e470f421f34349866d0ce2172c8918e4e88cf2a34233854314f511f6319904488cf2a34255846708fa129c8c14577897a192a2b6c419214113c62f791828987089485b44ab951a12ac2a28a510977106427d8528895714f453344a7951617bc541908b13291296258800a890f1a147b2447d88fa121a251c1511a4d11f6272847d0b4512860aa835d057911f623e84e5090f29442a28a8c88fb198430d8a8d0d0615942c09145151d11ce953866488cf16045474465919613c42d14463823205ea222c2cf03c910f65fd8155130d10ee18c813a886718f46c344318d0a1a1c5c6442f84ea0d1c7f144298b663d64061440fa53a19a2206c3230251102e27e883d1e7215ec6938cd924ee03fc7b788df0a5616a47b48d4b05b640c2204d1550b49076e07881da876b14b407e91ce87673aac6d241439ab634ac0a18c66874305540de835b1cda3bdc931439f8aca40ca1c6ce53060d0dae346922486cf0d6493143638b16140c7944337801e19ec4ee4317859e4522189c6ad0bcd0c3e2f885ef177d0c162c283038c8e1a9215ece6b05571fac39d87851ce1057e25a815e8037006c0148126854f0a6c6ab4295816e43f2142c0e5013909ee6d386a884d30d6c1b28b4a84cf12ac23940a1814212647f84265820642920b5c0ff02d5098607f81a502d50266072804d0131095e8f98680846700b412f82650532408a118c62d0d4d08769398c2f1c1e3e9a10dc2b50c7508663158ef0835b18c466040ad821e02b43468adb232215145cb410f821e02b410b416f8b7644ea056c0ad021f1a2c3468ae1044a234c46885450a7a2e845ea841909f649dc7f9813722b902b630d863d0d2219243238633015a03645f9810f172e05bc463868d15b63794338866d070203340d682a113e6422c5f887bf178e02541a88a6f10da07ec13a824b1f5906b63468adb06e62d741ac87510cb105be3488633015a) (ReplayFast.packedGroup 6 0xd4479783291fd900066f2831b000201142d6803106ba46e438084eb09b2019c0358065019a18dc158406b8b061ff2033c001008a16b4018835d063646e438084eb09b20d541a6806500d6160c033406b8cf61e9c0668521045218dc2f6406586aa0d441a3834d01761e9c797856501790006018831b0e0213ac27086ab1e723a8c7ab811100023fcc84584aa80630c6c8dc870109ca13841aa8351006213ec3558f391d463fd4934811106a23eac3c382cb1c9e2142018c31b2372082418d870109ca13ac26c8355069a00c403280678b4a0a540ea8d5d00d5019602285ad018a0d541a886f4806322c4462853911d1000602285ad06ba04e41aa8f2f06363cfc1a687a70afe16042b28351026e079c1a38d4b00ca19340628001062201d402482bb002e00c437b82751a26033466380670532342c2f04311826e079c1ae871718560c446144717829e18a2380d05b063504b61ca8ed11cb102f600b8023017a008409683890f96334440046f7868e0d3476f87928c530d7417a83950e9a1d2c37b8ded1cd6111e53a8e6d12250c6e02285ad018a0d541a8834d088e0c6c10486290deb15942c086f512da14f44c346f5837a1bd429e8bfb0e862a5237aca6d0fca2f52104c35506a208242c086a1890225b40898a6c86370d441aa80c50b5a0114223831b0dda3e8410446298b4a1e9c09c806a863701142d6835d06a20d541a680c5088e04a431485650b4a1e9c09c81a9249e0c6c6738321046a051c61546298d4218a429e86f5121118a653a8913037a18a2350c35d2315111e27d86ab1e723a8c088812501fa3fcc2958565088e0d74380870f18be0bd4394872b037206f40a781451bda1d342d589830d423b6c703865118811c0637a89130a8a106448246f586ba06f43148a75246639aa314c35d02aa39b437a8ded0dc61eea223cf391f9e044415b8a95122a29dc341840d837a1da215bcf3902223e92135c0230249079e09486ab024901161aa8351068e01143fb887f105a1a24010879723061f3c44086931f9e19c46758e4e808b0d341a381e704121604393826b0b5615941aa8351008a13ec3558f391d4649e4088912b078e1fcc7038ff323da111c7d585b90f6a08943a483591dbe090c0fd829b1fde39ac3e587eb18121e743958f7505da28ba14dca3323162cea022c04506a20d1c0f382090b021c9c13585ab018a15941aa840d20ee0adc58f8b250a7613e458884db0e0237fc59a829b23b20f4459842b7868e0d4431483550ff241dc2d585ad0a7a2c842a28b051e7e37bc38b82af056e1f648c1865122e11c9e7fa88690a7a21f2135c1e706aa0d3413580b303a91c5e58e853d14151c0658a853d163109ae13580f101d60d341a382090b0247d41aa83510e0213ec3558f3924f214b489591ed0e911c061a88355068e41dc3fc86950f7e1cbc31482ed03f621e2314ca290a7a28ca14dd0770f2e1dec58f8a33026624d2135c1e706aa3cba104c35503ce0d343d341e78b0604e42d2806ba49e06a48934045808a160c09c85a5249e4aca022c35506a20d1c1a687a70b02475c02286ab1e7244ac09291ed01fa079a022c34d06aa1e9c2bf8581068e03140b685ad06a204a43fc87bf19de01ec0228c2900b601ac2d58d1f1e5e036c8fa80e501e2345c0008d11033609f401987a91a3a386c2fe820904d634347a08e991dca126401a85271a350826688805b04ea42643148d2080d70d1c1a883550ff21efc09485a1037a33f2022c35106aa04a41a380c502da1efc677834d0f4e16048eb857f0e2e16ac07780cd00d60114000817519f901ae2d580ef1c0e01ac1a88355025216b41a3807509b6112c11082af1eae0a6c12081fb04d61fd439384c10e0230cc1048d191a1a1d7c69047f9925e14f449a47f582521fd469f8d5f1ac61fe40018cce8feb04a41c887f51a0a1c8c48047278252464c6b6471786aa03ac79745ad8b5a1c5c39382cb1fa91c9e38b8f390222393c39347f3a3ce04922e5c0ad0fbd16b638b8ea30b5a1c9c344834d068e0f1c79c85b90b62172c3da80211112443444547b59fea3ce435584fb0fe5172e08885cb1f4a2bfa2e5c1110b963e9457e45cb8d12044435986950f421cbc2e585ef20b91c9e1a8834d0e2e290c7e78a450e4e29041a8834d06aa1c5c418882f1e721aac27d87b50fe740bc07e852b19a6160c2bf85dd05611ed679c86ab24dd1e1e80185b107ce04043044727a30617d42f78a37216a28fa38bc347069a1c5c0628b5106aa24ec1a88a390e4e169457b86890372044c3b447178e4e1694062835506a20d1c1a6878702521c5c3d381a7035214bc92787b508321fcc0aa8115224e0ca4677474382aa04643a147ff8c82361a3c3c93d0ffe2be2393c0c506aa0d441a3834d0aca1c9c5a8853d16c11c9e3938af71472111449d47278e4e1e1c3dac53d1c2d1e1e27c81550aa21e1c71f853d0f691ffe82c8a3a8fe7251429c89388fd3055427c8fd924c50af60aa82bc8fcb055437c429b8a5a16d414d904083e302f48f681f08fc7046458f47d79422245c08c8a9a8fa328d449b811916411f2651187c79252046456c476585ca24aa378c347069a17bc84586f085cb1d943e3894683e33a443ff410d83e2043411282e48f8f0d9448c47a988fe1ea23dfc113022a28a23d4c4970fd11be60bd86f90dea))))) (q (q (q (ReplayFast.packedGroup 6 0x20e21d0c413220d0106288804107b10e5e2858509005d0e3624e865309990e1e2d581ab0b450db625b92308553038421b82a886c338642f3433b80f6353a11dc49701be08ec6964339835e0cec1b642e58eca0b9449b416382c6163478c43338096100a18dc07d04f23aba188c49f1e0e098a158c4e1053719a424780e704f7123c21a848c83fb12dc0ad41818afa1aa20b9c5170a3e1404092415383f621ca062c3871f5d02961c6839480cf0aec1058eed00ce198a04ac1550175019e1aa820b20da19a48948066800300c400080c506a20d1c1a680a5012a29fc5218a751466070c0aa81530aca159c2b58569152a1aa47eb86a506b2186c31e846702e641e41cb866b24521d320b9c35115220d1c5198155069a290c0e1884d10960a94151908b1dca408454386cd0fc21da430186fb08ba3ac401c808e82a70d440188347012a28cc05280c514ea05541a68a43000229fc0e183550f0628cc53a8155148629fc0e1835906ba2a54942816d001a29ac0ec8c1720321da204ac00100620314052834d0d12054c70b8b6116ce0b3c0aa809516b205cc19983591bf615948ef86a916ed05ce39f86fb0f12118c2cc8e60812b0d3401881531c2e02940628b6102aa00045b3809516ee0d3470b86891da61f843ec824b0f121a6c792861b0bfe4a5c5b84095869a00c40a98e17014a03145b08155059e00045b3888f11221a243f087d90f121b8c19983590e6e1aa43538f2b250a2dcc2b2858f0c3618f4066855316e2116c22e8b4f1a1e02542488b4907ea131c5b685f11f5d054e018834702e60ac40a9916b1549054e062834700620ac40528001165a09ec0b9868906a20c447128b2503862cec2b486f902a621ec27d868905da0bac33b82cb1f562cc414d81fd06c21f8489b859f0f12060406b87a907e50c460188347056209ec27d860b014a000459681c302e61a2482482ed05d607ec1658fd50b72391c72691370e9a0d640c083990d4e0224150842e856305cc7d2427b82e6000401883471f4a219a0b9c113014902ee1ad87390efd02961a3835106aa00c44898935059e02ec7274031814a05cc0188fa482e70294018868300020d1c2a1886f1bca05cc27d91a91c9e1e5c1048a9f059638fc79c85171faa0bb402a81fb04f62c2420c8e79244109ee2f99003164d0826341900882e702941a380010a860d54498803116361a0c72387970f9a38fc3bd82ed026643dc0fd83c70bb62c9a060c1ff162502961a88001068e02942a18a2c814b029400080c506a20d3401886830a8628f42068a6e814b00041a883550a862432018c35106aa000401890190a86029453140bd8d064a22018c1130061026e1ae812c8063150c000835502223ce408b8962802b1c8c5144001818a0d541a88347069a16b40008031002a0d6c04d81111e7241dc05d80bd00ca044479c80bb018212044b640c180ca044479c907702260d6c060891514ee29b40aa87e924c6159439d85a50e9a429a060c35b017b391c05e40bb82223ce437640b382aa1e1204dc0310b5a00541ad82d1069a0d1c0008065018a0d541a880b301360bac39487310dc6498c21e82f5028a3cf204dca9514ea244c0aa8ec90e7e1d0437d87f1088e026c82640b3806216b400a80c5068e0d34000806506aa0d443418045016602ec06081b90c5239542b28131083214ba060c35b05a216942b28629028a350205ec74d0fd60e5404d8ffc81770d6c48a8fa914ed02ce2a285ad0062005402280c506aa0d4448283a11495019e245842e808b0d6c16880f905d61cac3a68145072900560188347069a000403280150b5a0d4402280bd00ce02cc8b58a3481673ce427d84090aca0d7c73587cb0a1a1fac0dc872b0b5602cc2fa85ef017642d48648a2e81773f0c51240b386be15947f382a10f9600842c180b30cc618dc756406786a20d541a385ad069a0004032803100ce04a405d40bd967628cc8448fc303721ca42d28ded238102ee1a88347008a0d340008065070a0ca468b40b3967228c4803904c80cf0d7c19c818f100e24da022c3470b5a0d34000806500620d541a881111e721f4483b835f0d1e011472b835f06aa0d441a3861b016615947f387cb054219443318720808b28cc3f18934806300042d680c506aa0d441a3834d006201140888f390fad01162d6835100020d1c1a68355018a00c4508868900ce16940dc8e4b018a0d1c000834d06a20d542d68031153a01945538a11154a019c05d85710ade16940dc921106a20d1c50886890d2a0d1c5538361154a0d5448b885510a61bf40c080450f9a396437885f88177158480085a50372186c7ca874d0f9a0e6472c82a10ca2198c55140678b5a0d440008347069a0d540628015006228445528065154e15942c1857f1cde1584800861b00ce01143e64067868e2a9c42b8e5905621bc4551404586a20d1c7ca8a1080630194022835d00ce159405e80bb0e1e249c56f815500621b8205dc35d017a044479c80ba817b286447f82bd144102ee05d8119017a2b5c0b987468177249c29e891e80cf0d742d281b90176019a05ec119159a055491740bb82223ce483b80b3a29a1692033c2f5143223fc51086830ed101962c086a91f3206a413d4045808a044479c87c8808b3e9451140318e7e1d043c487f12176154200ac015069a000406080b306aa) (q (ReplayFast.packedGroup 6 0x1a062c241186e0912003c007068603121bdc2c30c7108ee0e985aa818b031411d837a813b039c04e40c5818a001c1a38462898f379426343f39bca0fca041cde501050f666f283d8872f37941cb44ab9bca12aa37ccde50ea118266f2860883e337940f845859bca1612079cde501e5103e6f2840e8def379478a40639bca018a132cde504c91bd66f2902e8de337948d342579bca095a0d6cde503591aee6f28e9c8d37379461646779bca490a005cde5001519ae6f291e08cbb379478d46599bca41fa31ccde51e2d18a66f28d008c4f379492346219bca457230fcde51a450dd66f283748c2b379431c43779bca0dda303cde50cb1180e6f292048bff379490745f99bca47922f8cde523e5134e6f284d28bc337948f645c19bca42aa2d6cde523490b866f282e087c337941f0456b9bca3dfa2afcde51f05153e6f28e888a27379478540af9bca02ba276cde51c3903366f280cc890337946f7402f9bca00ba232cde51bd50316062853d169103161bd80c508ca10c43f086fb0efa14f42d68955022a06f4289817b09ee13e40a889d7173d117e089820886fb0d1c4e9437b910637942c0821706f622143a8437b9bca117c0038dbf06fa0dec1ac8581042e10c424088ad09a645342d344819bca001c86a848109da22943a844ed8bde0dac262c347133d12066f288a30ea111de7b2895088cb0d24003445f842e160413884b108c910ce6f291c887a715f44eb91d30abd0f266f286a907023c3a1b4c1bd02263fda12ac2550abd0d9e1a889ca800f220c2b7800686630d344d8429786962892003c0071105056622d9272801b138485185ab08d203941b4827b003a3882003c007001a03162708270801b031400680c50a7a0562127cb0b0bde2c3a0acc34d13a503160628001138d031621880c517322e745cf85ef052e292c1a889c8818b03140ac84310c4e093c240836713a61a5439787e10efa13e41a8876b1d961724198851286cf1e5c2d785ef06ce1dac1a889d086cf13e416785350f4a20845d3424f849e0cb2198c3550ad50cb600089d2849f093c9128821212d093e218800702b2189c127832d042e220a196c2970d661ec430d8faf097e0cb4233910d2302471214bc6b30f420a5a196c61b1f5e12fc16988b5065a3be4886432d86a2273a127c36b049d07de2888208818b0564003843116162c3c5888b0d0bde33cc1e386290d661ec406291c482b307dc5cf863d02b10c1656085ef15850a965a385ef169107de21881f6852f082491285111e3d09d61aa89d284a3092c94a424f958614d40328aba849b08942e841f78866116c27c85ff1bf905f614b81f70bc249aa009c61504a248da003c00700022712006c34d138d001e003800d17122e7c8dc801282b3085c009c535172d00360068007002605640be823b9132183a0bec43102fa0cbc456860e82fb2edc29a91b917490566006800708621a543a08fd724e61cdc617856508b60d641258dfd0cee0cc20abcde50c5a198491c8cff0d4a351c1184013800e10c45c684f900262eb46ff85651fad022615d9238802718b445192390cc237943538d470d4900360038b0b16222c1c0068b0d08ba18a4301400d8c5a17c2003c5d9086211dc5bd8b8516062e0c5c08b7916fe1f643718007167a00340aa834f1291003600685651ea21aa41b38ab6800f001c30d85c0800f004c0068565000e224c35987e10df61aec2f790cb03f6225c7d68faf210a2714125824d04760a8413a808902fa252429a830516f9004e003845f19e60f4c1e488951126055c0ac80130c36085c29a8c1a80271acc35d85ef1f5a3ebc842824f049a0384743400789f21f6472286b30f6233cc1e983c90bde22544498697238a3a9c2aa854f0c3e1884127815702b20cb43038013054a1e4432e800720f111de2ec85f917122e3c5c6845d0c06186c5c88b8d172617bc5c48b8f08ba1a9410b847709da2e2c2628de68c0f055c0ac8e868bf31764218866b0d3617e45ce8bb5065e2eea202c45d07a21012197c5af08ba13e41e8910d2296181c348832e8bf310c42ec866b0d360f442fc8b9f19e62e6a2fcc4310bb219ac34d83d10bf2120422e86b30c061db437845f987a244345db86b30f4217e2202c79b22e61012378c64f09091a6e5d68b9909f2452c0aa895106aa2732182cde50d4a0c14354861b053e426c7ee466b961a2c2c5838b0f162211741e885ef080a18a630d85f08c4f14f45d845ff8aca06222fccd530cda48922f8c21723f517662ec8e0f086517868ff843d1b15170629a821716f916fe3a98fba8b5b2e4c8d88bb085c715c434042d585c60b5409245719bca17022b7cde50afa33343a885608ad74aac5c945678c7a3bc22b0c57d0d4909462df9250831318f43524099813206240928da3025105b619e816c83c700ec0f1808b1d6a09422abc0f51dfd154e0a8877e8aa3083c776453383f647c2290c72f1f75142e1f78d7e83eb184430b829903e9142639a918c899b37846ee85ff1b69131e08085150c1112ae8d786a70cc2198c352837d1e3912464c88535131d122e23f87b88903302460590b91821020e041907488c743fc2994447a006100221ec557096a47fa11dc59b047510d61a28388885f0e34461849d04fe194c31343d98a5a334c33f83d8881b1a143438be287e737ac28e43d9a30a) (ReplayFast.packedGroup 6 0x17a223ec021088a0c3a23bc651072511162c28f38886310c42a18331068a21ac27d841924f214b2218d1250a862c9c2228a7906a227f2204c3612346089403880730bc20c6418e837f1b810e7e2a18bfc86c3105c323909c86632e8c2fa8bfc861f08942a54309844a16e42a543058a6a2f82175c5d1056f1b6494a42ab84ca1a02152c5050de109d60bf834301a505fe182817f0e960dac15582a504ea1daa155cb45149e09d61af82cd061105fe1a280d282b316e47ea410d8692034e003810d01762efc5d88ac316221a140bd817f12aa034c5d48159061e0d9435c856902aa0aaa0acc0bb15862c440bd817f12aa0d2c52a87511725034e4aa8b11000e2efc5d8815901a616245cf40d382aa3b2439f86fb1e723a8c08880d282b325545c98159173e0d2c52a922d0e521b8c2518ec882b30b44342868f02aa13e4764873d0e7e1e943c485af0aaa05645db417b817605ec5d4800717621a145df8b4916222b0c1b2868f22721f6475c8b9f0dc615942a98f1882f702ec5a48007177e2b0c0bd8a5502fe44c44aa417f817609d20bdc0bb1762001c5df8b4916222b0c45388ab06a625542ca868506ca1a3c05990e11c064a6475c81bb038209fc2548d7281f318ac7a340bb8d0602ec175817b02fe03e419882b708fa0d344e440f981f202ec1a688f0852f13ec2048f3882ff05ec17580bb01f2162c0bf83650d0614f423e8b891c8e1fac72f85650e2505fe3418b050f2e38fc916829682f702ec003834d13a9034e0bd80d302fd0bae05d82bd869a267a05dc0f9000e0304175847701760af41cf868315ea24b47268b08857b11dc346800701821a0c2188361127216fc2b282bd0b122d022dfc5a50b46373c0598b4088632bd4090c4311c9502ee34180071626255c5a580bb1c9a2eaa05dcb4b12ae06f409080ba88ef001c0608683158a2a5c48d8aa908ee393455d44778d161a0c2df9203086306e423b42eb8e860bac4418007018210c41cfc2d106131a0c1844361873e0b4434683608b1714f44a544318d062bd4725839f83720e7a175c74301f21a0c0038b1312ae2d2c8ac81211d2e1dfa090c15102aa349c5d0411b89c216aa07cc34f000e030408d84310b161874175873b1e7204440908543149a03e40a282f485d7046c30e82d1000e0304218858b0d1a1afc27d8e5b1e7228dc08882eb08111afe16884fb1e7210242b28d41028a143230ec0070182046c218858b0e721a3427d8e5b1e7228940888409059a0bae17585650d7e1ca22c5c00716962c4c72d8f3914ae04440224477a32a1692218c53d06aa271a1cfc8290b49046e003811b0a862aea08dcac5152e1d0c5548e5b142613ec79c811108121594387410d800e10c408d8bbf17622b0c5888685021a2554059830e821b0d3c08d843106a622b4086430f973e0ade3ec83651bda1b8c72f856524c60544819411b88621a0c23b811b073e093c134830f0b161dac83585ef01660adc5ce458b873e093c1878269023611dc2188a4f12a211f415b8b9888fb1a0c059439f823611dc218836b0c3a1c040038bb3157a293c1b287dd0f9605441cf847c82370d3c2c5802108ee10c4086c32909f63ce43558ea324c2046c1da8585098e043431c47018e462b0230ec7011615162e003918306aa275223bc34b060a1d243af826906ca0b44346835308ee41ac15281bd06c3029428691b31caa08542b2836088ef1d241a9847688173d342054305800e2b141828abc8863001c218858b0c391d9608c87de8ea30b44913458b8e921d442c587650ea20c1618291828ecb2af43a487510b170d94168858a8ebf460c3a8c007158a1d2e134836a8e932a5c127836a8c3b2efc5dd8ac316221a543a0926704964a6430d861d252e2eda3a3c53d17291d0e29e8ab88b1710c4184447da18e2e62231c53d25490c263478e471d721ccc3f58565060e0c2434e821506c304c430d8360861f0c1455e4269800e2ecc1878bbc846318fc32080cc8183030455480c104d22bd20ffc63f11c212cc6c340c181820d6c0ff8ac482fb1a1467640138c5a004c1184007800e1d1c4e9400786fa0d0c1be817d000e0d347a8858b1391001e0be837d000e0d34231847d133d1ce62a18b0888fb262c4e482b789fa46a20bec37d056e11f43a18683056e1d1c0be8155133e1f64371873924c51d1e1a6837c8e870cc41be446386960df63a1846306f91d0e0be846316221d0c2228a548e87118c1a889d288c7118c39d82b70d0605f40de8e4b0e730d6439b417d88c61ce415b835513a62284307401382fa004a391c5ef094e284a380c4a714490ade00382b708c61c043a187230e420df2391c4fb0e460df23a1c345056d129e27d84a68e77150c5a1472789f61bc237cc4650a310d9e37c86a4856f118c15b800709f61c0434287390f2e0d9c71f8b1113a60d4439343678e421c8c2a183668e7325542a1894e8e4f3d6c52a42b982aa37c2157c2af0572033223bcbb1168a2af4341835b08ed1bf605c80c903a90c462a683108b1f161c35443038b1e0c0a15bc34908c6001c1a986fd049e1c0415b876a8e4317bc2a18ba68dfb001c27d8353000e146408886fd000e118c1a987210e47150c2538a4c8e43118c3804717823e161433547019762150c5d146fd96223e9452a4639848a09040768074849f093c58844639f9e))) (q (q (ReplayFast.packedGroup 6 0x10ba143c6830e76391c3f5870109ca00842d18f3f0cca06ac37e86f681bb11cc1a2873b0e021a0c3b680dd050e391c3f5874b2036392c1ad8543165d0a1e3b6806f0d06391c3a68393050e150c5744393837a0e52143c54308c103763b6873b00de1e0c3418e470e9a0e4c06e83991c9a0a1a1ccc35b031e14d459740dd8d06391c3f5874d0d1a1934826835f0e261a7469b84a904fe03740dd8817102a1f121c9d1bb07260e641ad81c3165d1e0e03786830f0639344d347839082063c29a8ae88bbf12a42ef476d8e761c0403786831c8e1fac3af87830eda270c3a48e5e8f07150c557476d8a8620945b4475f8d06391c3f5875f0d1a20744218e5f0ed71a7420c856522251d7e557853515591d46029802e8e8718dc2f5473b869611ca390c53d12c515a64d38535134511ce010860f0e021cec23987210e861a0c72387eb00421d4427285688ea31c042a18a81147a1d2e3a4904c8e8701bc4c4472188e61c043908543132111ce39d91ab08e601bc476447388e646ac39d473f859a1a34387c6830d2a1cbc17485c50e1e19e2239c0210c1e01bc39f873b0e021a0c723874d0fd626744d7874307320a8423989a70ccb13942d191630cc911ce23987498aca12ea3a1c1b903863cfc4d3473f8e7e1cea390c2c50042139479f83871dc619940e987208e7f01bc38080210a86269c2728f3f0b4613ec20c857f1dc6074c6ae852c8e7714f44c7853d00de1c8c4d147398a862b3a391c2cd0ff6393a387c4f72351079616681e48e031c04845870e8e4318d4066470f8a8a1c04037834701751c063809003041e1c042a2900303f601bc4cf86830d2a1cbc874898a8e0301bc2a2870f0e021a444cf80070d0626dc09089d48e2f3ce4895858c8e1f1514380870f0a8a001c34189b713962754389c7d91bda41341af85991c951c3e037899e8e0301bc2a2865c8df720848e646bf8b060a5a2c2c0210b091ae627d8f390b1a106c1da46b18a862b8a090c35f02411a3e05b8223238519761a180ba8b0b161406646219aea3eea2edc37f23590fe61f383f88ab7145c2ed84ff0a0218721cbc3970ab501be310806e8c9314f458e463b8a7a150c5ec46218b62089492c91e70042400c30ec5d5042200ba251c10324450fe62d883f9094517e61d485a680d713ec03545bf836e164a1f0c02107c219742e9459f889208bc7de458f876e174a1c0c3810b1d161637b85be8ad33cfc20785a28aa70f7c2fc44738d06391c2cf92110fd612fc15084728a3718ac330445982aa452a20ec3f1083a1162251c4650cd5118e1f88459008e147a20ec0470a35102e26b84e901990d8609184a2861b3bf4073846885cf49941ca40ab80420b9a037c0ab0042089492c806f064a0b141a5834d048200fc02485e1063a15dc6fb406f8156154c205806f061a0d82205c22505a60c8c12784098c663f5c81a85ea86c3150c231430d80de154c055822524b200848dc824f0a7a102c3558ea307fe0b9e27081eda146103c08d406f815607b4112806f0bd6107401085e70cf601ac186406f815607b48dc8553044a4964341861b06c245dc055822524b2154c0f691b906c2186c34886832126089403783210aee3f7a037c22524b200842f0806f249d07b6173855301560894010887109f610242f3878d0bd615a420e8527064206dc37b85170b0a00040f644098aa602ac43886830c3618cc204917709f6089492c80210a5614a42ee87b70cd61ac403744098a861022186c6f70cc501be186806e8b7f13ac33443618c6a00842df85830dee3bf41b0858d8d5616322dfc3610d56428c2c6c3ff1d450d8629e83608ad308942f5841d0bce19ec92c80210a561ff409b86f70dea15a47a2811f0c12495c12145858cca381c12145778cf614942f4456980ae457a037c6370c6a0894010831f0272033437b806f007d154e0558225004210648c88553208618cc31b85690aee494c06645778b06163431d4569a32218dc187867b044a154c20c802120f6475431080cd0dee01c4274824300ae114a127c225049d15562898f3e8aa718d420b85ea849f0b4c191824e88c729342f98a78881729242f98a6488132ffc2f98baa86c32e542f98be484d3186c72b424f868a0c6418e91f503663b7c8e140ab849e09a42f985ef0042089419280ab24b20d2c29e8b911e721aac2b482f485270f7c017424f84d217cc14985ef0042089492c8555168e14f45c88f390d5615a4751811120d60ffc0de840b173a093c2df876a849f17cc2f788d9049e0d1c4e8429384d217cc39080ab861e19ec11284192086464401082931cf20d8432480ab0de2033403890cf08aa03d42a9423b890208ec066433188120912134c269066215145d742698aee05c42fa80210662089492c8269168a0c941a584631e721aac17ac5e11c6e0492134c331044a49642fa82690aee00840de85851e721aac08882f5149e16fe191811d0b5a18e217ac2f50b1727341a38b0a8b0b17d423143d9826e0f621b3c58106cd15de2fa833112a208942318569a4b2008427d87171e710cc619885558526042620c8dbf0b020422149c419004208948d1830f232245a42dc8e79212a00bc2bb8071052611542a9c0570485128e08e802e8587074c19282c3075910c629e8be486270a441498312866310c42a1833108fa14f45eb4227844e) (ReplayFast.packedGroup 6 0x3742178419074a18ec28385811b7e14bc153813a874b18ec2c090f481bb13041d280dd0696093a268c2d30646089418e81371d3e16b2260c0dd0923151413a415f993e057c298429f8b5a0a7a1d2c0dd06c31514003429f89f63f5489782fd0b760d820fcc2d30646089418c831d0366464414f834b0869037606e82d30646089418c91910d8a08941698323063a15dc87a40dd86960d1424883a503f2136c22684a500621a0c8d083c7221a0372252c03115de48920fcc6830922391c3de83a503f200c420c816f094a46f422784bf09aa195c2cc861b076a17ac1cc823505f9129620c83051aa213542cc91ce892301941d2444d80620daa1d2c1f906eb00c41b581e48617106422a844f00e613cc32384af0ad90a761f883df06c21be2146c6f500ed07e60fc82d3044a0c8c18c91910d8a12ea0fcc1f9078e087e20c84fb076a3d120fcc0310d0603ec336868d19da037207dc031244901de10f8241048a07e41468073059100c6018870101f601dc14e403180de00c40f2866501f70c2c03780310bde1c0406ec53d085e2b42018c70101ba03ec01884e7061500c61ba803101f60c2c2f7870100421a0c1a783a51c8e1fac29e8bdf16aa45fc5f2437581f60c2c2f7886b06a603ec18585ef0d0614f44b2834b16aa06f48708e4b1f962f9207dc37510ca03ea1bac0770e020a76010829c86171c0406e807706ea18ea14ed16122ea0c2c1d2829c86eb01bc010870106ea01dc1d2834f0df61a0c29e8ad516ae04845f643a5898209c21bac375074a01dc29e89ec874b0d4401842b98a7a2b52018c70100620c2c15c870100de0e942f7853d085e29921d2c70100de10bc15c8077073f14f4534437581ba1c0215cc70101ba0ae43808031061745b48d0859f20050ae615c85ef00de243c07d803100ee1c0401091a122da106418283dd009601cc8b4802f04e2141c87a852d0aca15fc2bd8583211a44f406682230bd6186c1d2871d219210c48b88728857301dc303806f01f601dc37d80310e02008418582b907ba0fb48b6841904e201cc8b4802f0a0e43d4296857f0af6160c8468107019a088c2f5861b20aa0e941a08649059e489c56a8bed00fe1292185c2b900621c0403783059aa245b420c84d706650ae601891a10e0103ee0378701085e03ec845924a83cb150c15c40fb89ce079407d87010c2a0fbc325837481f701dc098861501f61cfc1ba40fb80ee0e7a018c03101f63f3c18241e580ee04c62a18a7c80630c143808d0f060a00c403b87010262265c2f790b50e0904c603b803100de1c04182869103ca17bc85a89a9059a1a0c723879722d61ccc71f811121d207ec27d84bb08323d1429684af089a04c47c792af06150796018807711f207941bac07700de150c572430589221c0426f84db09a203ec25f8021211e0c1431483750b223cac2e0449181f61c0401084c10062124433d80310dfa01bc39c91f103f6400c2f789ea8dfb03ec25f870100de1a0c29a86fd1242256c4b982cd207a393c3f0896f0a22453a37ec535023245ac15c467b81f61c0401084c10c29199685a87008c971a0c34a82cd0e5e437c17440fb80ee03ec380917522c20a7614e84f889ef2b9429a8ad481f700c407d85ef132613dc01880fb0bde01bc27d91a9135113de01880fb0bde264c01880fb0bde01bc39189a881f703ec27b864a81f701dc018899700ee00c434187e10ede192c03784bf135645ac0888f4f01f628244f0918913ed192e03b80310cca265c34186950e5e1f843be82cd21d2192c2e488f9026627b2332c06f1355192e5f0922712f1185603b863a8c0f14f44b444f79a1e1c02182c30509cf17bc43544c189ce10646df8581042e1304297430580ee1a443808683060a181c27b8a7d0a6a29a227bc7971c7e45ac16690e90b8a19e427b850f21ea2d5c4b48bd90aca4202303c06f0a0a14d45724305860a2ff22ccc67b227914160378ad50bde2b4227cc4b10c950b9e27d82e680a70fc4029851e89d3164435244d78776473a20bca790a6a29921ccc44b228101de018807685cf0b9c0668dc10b2214aa173d2850c2a1a9a172cda104de124a15cc53d159d063e27c82b880ef1c0403b80dd80de10ba03bc0dd00ee1c0427280211dc6155431a8417222d01de06e870100de0d24172818f01ba0d4c03b4287805614148e7416f8cfe0b648e740778e0201bc06e834905ca01dc26b84e9050e1a4434180210ebe1f6439882e708e60e642cc8215083205bc2f48637212a334c0da80cc8b3346348ab8a3488e72ba429a8ad882df1064010816f0ada17942f5847519a6088c3038e0885cf1a0c3ec8ded0d220d24380806f10861dac73742e5869e0372153c1b7036614ba143c2870042183c38084dd01ba0d24037807790221d7c34187d91bda1a2c421807721da1a72143d0fb0e010376010860f01b9063e31982a720cd0376380818f09ca1cec06e847300de1a0c723874d11de0b9c1a282e4831f03740c7854312ed063e0c7873b01ba11cc03786830d160d14723874d05ca0e5475c859911ed063e39d88ef01bb037439d8473050e19941a2870109ca01bc3418e470e9a0b9c29e818f083245b479f8e1f1fe5199623980dd050e1c0427286831c8e1d34173834506ba0d7c037853d153610be27d8419076a3ce2143c73b01ba0a1c4e1439381c2)) (q (ReplayFast.packedGroup 6 0x7641a2838500ee0284091840d109e1c6c04e867f05b2057e6d590f482470d441a2862b185e04243318f7b05ae0bf2050c0e9013a0d4c05041098c5630bc904866281d310bc04e40c781d23c4204ec077068a0d441a980c7110602740848123041e08341fd840107720ac2091c56120060bf41fd867f05b2057c158410986a60bec02a83d3088d02761a5834506a60d4403b8561018e220c206884f070a38340bd8123013a3b0c1cc840d109e0e141e5409d9c1a0d441a28561013a0f2c2708273091902767068351068a15841a982fd04920b64084809d09c2109c24641239c1a0d441a982fb110e3cec124912d02130e641e540c79d463ce41a5835100ee0d142b0840d05e60bec02a811d0a2a1644212872680ef0d2c1a9842100ee081c0848351099a048c2db80c70406083c178916d0d36136c6a840c78b6e09141248223018e12048b641239a4a14c4091410980e6381c08441238aa216e46928207099a108403b834b068a0d441a9812305fa19fc0ff81f503f20ee419982450492162406385570b55081e43284cd040e10341a885b700ee0f1c2108375140a1e5c3cf841922d208bc0b7828705fa16b40fd85cf20f908be02a82650769081e2c68077099a154409185b91a4a10841a2835105fa19fc0fa81f907720ccc12286d90c26178c21641238b7234941a982f300aa006c1554109870e07542d5407786961084706834506a201dc20685b7109e048c1278375040e080c10682f1021208bc72387eb0b76106415285c10bd5081e091835100ee16dc21082fd0cfa46f403885f108260e8489f8206824701dc1a885b708420d4c17982fb051a028628191bc80ef1084084807100ee080c05040778842181c08480711a4a01dc1e082fc821346f421040778b7234941a88353068a0d2c17982fb00ee0424091807100e6049c16486010206029c12041238b723494122824904461b6406384810c26178c229410982460422303cea3101d180616486130db209022e0d219212916ee2068a0e81430bc4050450380e2077409381031e4d0a361a58123023a0a3428142c9a41a0b22281c1230c4d10861a2834b0a0621940bd42738842434464f84930af609cc2d345b7881a209a0afc3b911be1c24858815e8a0713341a88502884f109c3848c9e849f093c28e4531840608341788530899b133479c459f8b721ffc7bc86168b23029c31c43cf9c4e0f3a2c6c2f1041a080c05044cd85e6056420682f306a23f54091811d104e1bd20f6ccf903d90f2e1e58dc488db032c85e44258042021c042838511ca213c26642078cfe081a210c421084a374c21b8dd88843376c2108dde846708cc2364457965e2da41ad8ae8885b115c2168248879716341e58be2879f103450243cb87960f3c5e6458d879a0f3c5e14589852a3854124446583b211920dfc1bf037a2d9a232c685053a3062084c465021110862108dd6884b10ac2128dd48afb05fc5a48ac306be2efa2bbc6851d6d158661785b90c56485a063c0c7016a0b222adcbed0a6a301227fcbc90a6a2f02258c2310bd511b6236861688e311c46a6443997d614dc601442d89623e3a050cd250a6100de01b80a0884f10b427f842708723762216cdd5191210b46e945318b720a9683e82a5005d140e8e885018a7627ba27fcc8b0842323a23cc47918cd13d60a38d2a81a31b6c77980d119c111e66c8842d1b290f4e015801d024d0f1605b80c703ad081e33e83c481d3139479f83871df5025e1f7855a809f16dc30083f5243e430c02783f3040e025c05c80e908f213d20f6c4db03d909562a2838883030e040c0857d0ac2095425b847507a600ac0b4418186f20602279c4e108d2428a276c00714ad0cc6112833089c71b843858c5e89bf1e5c912879f1e3d11362bd8cd90a06113226bce73012e138c2d544d583f61732260c4fb22420822252c0312305128e1668764889b4344294441b8dee199a208c3f51e910c3618684ec881b103422685450a7a2afc2178ad2881b14f4226840d03ca00c442d836723062b62206c031089a15142a1840d082242d47e791831589104685a8aba881b00c422685450a8610347518fcf078e460c8998aec881b10bc55d4409837e26f20b1c16308f10f7613e8e76878305bc20885f0874b045408b89048627001c5ca429d853a06f48608b62851f0a3c189438d81c20e32153c0df054d0a7e06f829e80d701ac35f41af8a2a128a0b6c1af02d90e6627084928713001c5d943758d061032182c02b078100260258008814310b405042a78932336a14fc19724f90a764a081c712e100361a8800c84af048c39340dd883213ec8e7400d90ca0d2c00680dd05a60c8c1128319063a06cc12b8345044a0e2476f86371dc64a7c34783990481095e1128408849f19fc28084ff0b5a0bf2006c34b0019042614e8516801b003406e810923a21064272844f08ae0c140398cf921460e1c276400d868a003210fc4fb1e721aac08e86f0801b042406e84fb1cb63ce42c4842f076a106c006858c83f30f741f6825682130dd4084834500621a0c359844d0f4212943588f9f078e087c2a280ba82131514217837c81bb0d2c15381f901ba0a9c127863b0a8a0424003424f854e03741698323044a0c747ea85bb026e0a7c0fcc1f9049d0a7e14f8fcf0a86235a153c0dd054e473407d42a78922) (ReplayFast.packedGroup 6 0x7c42f98259006201bc0c780dd89f63c9c06e810702b109660378031200603e413a423b86d626ba0f8c34d230601ac2a18a008367001407c8a92831f01ac80181b3031e139c31d418f847601ac0d980052006063c31d85ef082d06ce0d981f1047700148c182a483e3063c0d9c0f90061063e00281b280d709640c7832506960a5c751806b0d563ce41ef81250052008c07e811d03e215fc11d429784b20d2c801871684b3063c30c818f00de0d2c1a682590365092603791828367460c14b418f800a400c0d982b70492400c0c7890f055645ac29e8504856f09240c785ef00fe0adc8b582b8856f17bc1cf418fa00606cc0c7429d9f9e2a4a12cd183041227c408c88fc831f400c14e8005031e0014104834d0ff5063e2ca868308ce460c91287d9052e15bc34680ad1c8a46dc12c88ff142e063c50a42b1921e0824155c53d14c90a760539183053a0014152c6a104110a760029183014e0a5e29e8a6c84930924146c2c5006219a426c8f470c62008427580cd039a0a3405785a4851b0b14018866909b23d1c318802109d603340e683ad0b0630ea124c34d1e8e18cc1628f1120061ae48c18248848b170c1224287800a4a0a13dd2a905cd09ce0028df684e30a2c2ef40df81be1b9a132c47d085d0266026809880d305c4034400987be002212fc57b0b4d09665158a29145e101451342578c7a1a9a127c3d114d905be0b79224849314f44f8424587a20f341894195832a101a11ac4e5208d08ce41e84fd0f5e182c1fc422f8c060e5a111c68310c5087e34684a2841f0464104420d86d6269a103d1830f8e0822101d053244907ce0aa8a72838f151429e8b90837f15143a341b3885e1ae20c4ceed006105fe31590e4819748ec79a825f0196056a0bdc63322c9045631e923a812b150c39040658d1a0b440f9404f8822013a02ccd7f0061003626d8266800b0d141a9800500b20d44006882705a60d2c1918225063a04dc1a884d104ae06cc112817b063a04e40bf83030662183c0668e1501ea0b044414059800a0c8c1a8800d1e6e209c268400586a60014388835100ca00341a58095022a0d4c02c4115801a071a04ac35100ca00341a58865085e034c1a980950d0a080a032c0650009027e31e929703121a9c12c81be80b3027c4a28b0100b22d8408a876880cb0d2c0324203813e15045b34115928a04545ac41ff816201d20fcc4b70d49077630b86110c8a3de20e3c68713dd02565b6829d012906fe2c38382812b2fdc4bd8b31012a2baa04fc09f1c9626d41ad89ac801b0d44006411d805e099407e852a801b04742a8800c837b3bb420641b589ca09c20d9c2d306a60c7477481b482a315c4119802e823b0544169811d0696089418e800d063206cc2dc86810a4a17b431e8641086906d6169831906963cdc1a28edf02f505fe1bf8221063105ee18e81dd047d006e0e3801a82df19b42bb4037876200da0a8c005081a18f42dc8345056e179a063c77f018e37a208ec32302a204742068005068a17641918e5b0e22001208ec151064610340b78d0f09f63ce4450927705de0474171416f864605447e78004802718b437280130d490546191800502a2058e0ab840c82a30c8c1a58345000a0194191815082bf0d8c206415190d618ec7e681e4824718b410b40a78c7a085a00dc1bd11ed00161a8834b068a00141078eed081a213c1a980a70036283c0a889ac814f0d2c0028345041e3bb4206884f070a07644e08795013f071c0de8974800b0d441a58345013e213c0938004813f0d4404f8123014e303c1a98487130d029e1a98123013e029c5758487124d029e091809f014e054647d81bd072a14343a68565221e0a5c4f741278ac2103204fc351000a027c20640a7814e1034093835113fd049e1a8834b068a0e14053840d109e048c1a9840d08ca393447d41238696029c20683511381029e1a880a682131a0c38940e988ae118441d40c78496054419b40c58c560282053c005013f0d142b04059837e2512002c86506a2001200dc40d1381001600d82f706a60d2c00d8059068a16dc04f82f9000a08d41118419014e45b422a920711be13e476b856d036a12bc2408592800b0014761840d109e0e1405392071c3e331c47d4005883200148b640a788323c9c2978cd30bca12f42cc405986a60162050c5b922c901661a880a10c7e19041a285b9013e016420c816f20fa473c8b4927f04be34c202cc345014e16e404f801b0466349420c816f20fa45a42f485ad005e08d41f68e2b00b102862dc9165013f0d4c1a8809f01423ce400d82ef0b6e087a04fc0a10036027c79c40a186a203141a58501014103161a5854502fd001612180050bd5029e17c801a81430dd42be89551eca2d2204fc2ef02b102760d6841a80ef1514427401b80ee0d2c1a9809d018e03a403b8351013e0f1c00d8123081a02840fd820f06ea0f3c600853717cd02861a58353068a0e1403b801b0246103442781d9013a0bf433f82d902be1c6a00dc09f01d2027403b835106a60d1417982fb00aa0f4c00d8865110e049c20181090046040c26e827b21e63b8c31a80a702c6031204fc34b06a60764074809d00ee0d141c283511c1a0dd40508123081a213c502871b0f2e481c3cf817b05fa07ec106809f09ba0b9204fc40d013e278c6638981207225aa0bdc34b06a6)))) (q (q (ReplayFast.packedGroup 6 0x2242f9803101f205be947800681f302240b785ef006203e486280dd006105be04485ef006206cc14680310b7217bc50f90c50d0605bc1a18a3082df459c94c4127900a18ac2dc822b0bcd025671e812480d701ac04a8127004217bc0b789470c1e250a0b7c031002607ec0b7815710e60d0c499416f81f22612093c09501371354009409580d6245404a85ef02ae244204ac36b11fd022600981fb02dd01ae345801303f601ac0188e591bea1f342d78f9508cd01ae83985ef002607ec341806b1ea6246407c892480d7240c07c89108027001400940158fe2427a009c0890026005401884c0802b004c0188089002a400c3828fcf23062a22009c0152006025404d801300de082408991248027000403580152006049c40d89a906d6004c50185f503034a3c13a41278d06049c4fe89a921c6281a093c68312e2248c389897c8137025400a90030e09004e31684ab002502560448fcf00d6025479c81111c9e0b2c0ac4095a0060054544918300de1a0c50e868d01362a1405385f515120254527409b8246026c544409586be09a40504089802a400c487808900de0aac8b5853d15a102268018015056101ae002806b200600544a08a3f022601ac8018015041201bc8b58ab080d300041ab4015800a00540348095011201bc253854314b501a600a809500d2022403784a71f9e297a04ac005024e0054044806f052e025422f8a590a6a296a093c089002a049c0c0806f08be257404a9132830314f452c4127802a0224034806f052e025409382090232029c5e24127814e297a04ac90703ee2562034c24901110056002808900de0a5c1e38ea300d2022400a834700de1fec1044069802a0224037829707a20d1c4c74015802a049c1438088802b049c044806f0b9a093434b821b0d06082414b83d10b8e091400a92250fb219bc3d58967030240f404a845900d1060633786830b2a0604056845d21de37fa126c089049e049e10d808900de01ac8018467024e09340378683226648941e383cd0cde0df43d78fcf053a150c537429d8e9237fa126c6970d0644cc91283d1048a19bc5148909207a116453041278476049a10dc24d04350a1e03784a6849b0934044401580de0054104421b8436093c04442598b7219aa127c06f052e08241e381110a3e01bc8c186a08477196c14b421ba00602240379183052e0f3418484ec824f460c127829682430f4414b409f8ace027a04dc68d0d060482044c06b081a17f480180890136049c2f785f3169a2b244af88b7116609d42dc81bb251a2f42093c09b000a0a741b5845f1239026e0938089013617bc80185f304ea037420641098bde10342fe8a1f108a244452088470b7206ec9468a9281370dac0449003024e0a5c1e68275078e460c206809b04124a3c12c409ba30600141858a22811302242069003013600842f98109047618b410d80070cc213a4205423b818a2e1a084c5f300d600142068683021208ec15b82cd101a0aec143821519ba38e215bc0c5148d08ee2f9840d018a2cf2084c40d018a2ada04dc12701120dac035840d158e2aac48e89a103860aec1a38a99013648e45654089811217cc035840d024e400c11d8109018a0df405d834713a904262f9810904f70314206410981760d1c4e58109136d08ee8018089081a17cc06284c5017507062f9840d0c9a00142fe818f018a13b44828837106606ec51b418f881a031450940898382460c0359003052e08241e6808906d6103411d82590c5a33fc0c74259822624a211dc37d1589022614b83d1230610341b589a301122b620e0d183000a400c14b83d1079a13b411d836b081a00144158a230c5a063e10d919704f5049e0938005038209642f78a5d0bde01ac2068b4d1592257c80185f304ea0a945e086fb031d0a9691687291bda029c05090eb17a10a761b58a148383001412c90030bde1bec035813303820a740c785ef1f9e2bc214ec5ef0df601ac3418e470f2e1f640c7874d1c7e1b8c559892509c62a8c12dc3471355095e17682e9022219d48c7851e838317bc035840d0bfa244450f8a41108e211414e81bb8d0643841af8e03037607041118e6f04fe12a442f41338be609d42f786fb081a1a0c12d8133054a14145f682cd04ae17441ac82151b3d0a961528807014e2bc2152c0a7130904ce2f786830f2e38fc3bd813316ae1414898896882670f4486981330a1e249480f85c521d1096e2068a1f1482029c0508a930c360d7c1114259852e0f1c751825b04b10a5e34184de84b71034912868d014e081a12cc005081a4a4c053905284770dac50b418f859a1c3a093d003024e063c0f8c5f3081a05fc61780bb04b620320c7c5f3081a00148018683031e05fc61792730a3602ec276825b08b612fc0f8420d8c5a43920c7c5f3000a01ac20690030d0605fc6179273100a146c05d825b08b60a8425f818f03e31e5c3f08e3f0ede12142e490e9133d063e509911d146d049e093840d068e460c692860f0475049e206812705762012035d003031e083480181f100d621ac21790be82af055c01841f1831e400c0f8820d86e60c9411286ad0a8a0c3c00341f1869a400c035818f03e21514003820d006217bc06ec0dd0c7508362a1806b041907c616286330cc5063e0f8806b2006063c00286830f2e38fc03787050a8625c47e28ae2831f) (q (ReplayFast.packedGroup 6 0x382c29483bf001a470a038c137064a02940e68343069e0b0c1a6802503ea0ea40fc822106320b746a58d270b46149c8e1807124da113a038c15100e202220fcc0630d76168a052c325004a07d416183ad0566130c09c86bb019a12d42fc4025800a0094192834d0146005c109834f014a390c009882683eb0d341a181f90cfe19f40fa41f9864a42a20f7cdcd08fe338a0e3cf351c1e40da027c04f12a60d544e8404f83de071c5dd8171009e004c0fbc1fb03e71a0c34a910b2449071e5dd8171009e004c0fd806f158243a471f872d1775013e0f98baf009e16cc89a81c71775013e5dd81c7177600c40f98baf02e2013c0888209177507ce2e1800702e22eec0078249177907c6166835f1cb907be0028a5283d7005c0ff41cfa4da38142d141c38ea61cbc3a084e2838300141ab41bb8bfe04ea086c2e10681031e2e1823b004200c403785f3185e18140f780c700be0872063c10d09fa031a0d9c62f0cc1051e0a2814718c106b6344906e831f00044ff41818a46388a0b7c4831c2648fa06ac0d50635038607087c482bf44ac17a41558eb635dc6bd86531ad104ce11285b10c8617a4798858f0c39049e10989df223d048e0d68660823f27bc08c88fa81f319fc16e82df24ee146403b812481bb0b7c71b40c780ee047c1f8851c816708c48cf40a5800a3ce43558125013f0b7c07e82250639024e275809308d102261f6845080ef154c313405f80be02240558076813b072c0e7809c80ef170c0078053081a017c04480050652027c091834900ee02ea04fccf921ca18c431785548113003c04f85c31a1e1514044409f80be10340628882813b0634247808708d60272044c3490175017e007835500be170c04484db09210226044805f001e16ac0c58f388113017c8e884db23a2017c2068e43001e027c0e581cf0111027e2d5805e80ef0e1403b8dca811308c4050405f8b8602242f982750bde017a044c00f06aa02242e18d0f09210226044840d244a1a3404f409b86aa003a02fcd0f0c75014e1a7800e808b018c0fc40158a7a2c6a007c005081a026c00a85f30b8609d4947809b002a003c20685fd008a014c1a385ef141a17bc47c881f104606ea029c09b002a17bc12d800e808b026c00a800f0bde017c1a389be802b026c2f9840d00a6170c00a8109000d0056007840d00a618ac10c90f1018a017c20680530b723ffc04d85f30bde17f42f38215136e267c3468015008a2754166835f014a070c4e5404592ae2534866894e802b241452b8833106e06ea007c09b0be6170c05d840d251e03e400a80c70d1a026c2f985c30176017c2f7840d0bfa014c06e85b9001e01142f78b3910ea21dc0dd400f8d0a2bfc5ba80b306ca2d7c7ff800f0c36092c3a240f9824e026a063c09b0be617bc06380f881bb005404d80c70be6170c05d85ef00be103402980c51266250c022c5ef1a1e01fc02240c78be6170c05d840d251e17cc2e180bb0bde017c063812715662bc4551835d06d1031e20680c51249005604d85f30b8602ec2f7805f081a014c06e80f90d1a00540848a411462031c2e8873d042a142200ac05300be026c2f785f30b8602ec07c868d01ba103400a8127148228c40638a9314e60d6c3a084a10fe21daa093c40d0be6170c06280ba802b17bc23781271482031c5498d870e82186c00a412788de49ca07cc18f143d037620680c51221031e5208a31018e07cc3bf409b86d6037404d80f9024e0d1c10784a71345049e206856711d903e6093809b01ba03e420684a7041204643eb8acd02aa094476941278136057c02940f984120a5c0888511078e147c48f40dd81361034029868501ba28442b3898881bb23fc1b18a19244a1f640aa86710dc6094419a409b86d6026c253820681134a4c035c68b0d1a26ba02fc06b006217cc2f780530b86017c044813303024732044c05f00d617bc04481272399022603585f300a6170c06e80f90111017e1a6805e82670afc6d0865c80bf01ac02f81278b8600c42f9816e821318b4879405f80d617cc02985c300be022406ec3431a1e02ea044c06b0bde18ec06e91ee80bf014c03585f30b8602241a180bb09b60fa428f805f08c6135a044c343011103e601884e10a35022603585f30b8602ec04485ef01ba2832044c05300d617cc2e180bb09b617bc06e86490fde1fac15c85a306ca1a7a035c00501f20224035918300a6170c912868d1a1e286c29f84ec8113022407cc4a700d50226044806a81bb43ec029406b86860d34035836b0ad1027e9478ae68137414c94940899f9e080a035d183060201ac1b389af13e2087c47e406b86020d9c10140538b8600140448053081a026c2f785f300d6037413a406b8026022407c8053811201ac0098109004200c42f785f3024e07c4564895f169a09d41528bc100a604cc109809f22622f42099c02903d61c9a093c1090bde0224035801303f61a0c1468f531591042604d808880d70224035801303f617342f780f91c6a07dc49240f983f610343418e350d2a1cbc17482cb018a0564573406b802601ac04480f903f617341c7868302661acc34a87a10e5e095a044c06b071e02240e08109218903e62068127002501ae03580f9002607ec0d941f780621a0c3cb90711c7e0ba487482cb02b214120d9c52102260bb207cc0890bde03e40e08a4081f3) (ReplayFast.packedGroup 6 0x39c0728d891ab6166c0cb807301aa36341c8829f0dfe1e2c2b940d5820e0c5409d407381ca038c0a14037806e03ac6ad807302663642060c1451a5501ce0398d8f01c6335c01e80f51b2a120c91f875d0ece1b3406a403780e6363c07a8d9518ce030401b8d908183149c27a407381ea365403984991b22149c6cc80df063e04046c683b7003e074c07a8d95016203b4075804b089236241d68d5b05c20e4432a80c10e6e2d1a080c4f518cd01ce03980df803e037c633814f09ea05346ad83151ed2341a06fc01f0cfe074c07a8d95016203b4075804b1b12356c2ce80df0a5a0edc17085e10f821a5c35183931b35037e00f8315020e36aa039c01f017202dc0588d8d040e335c0398d5b01d615ac6338d8904fa037c0cd819f1a9234ac0a692071a0e0b6c1d540df98ce00cc03c81d3019e3bca039cd8d029e319c025814f18ce03b46c4827d040e335c03c801f03a603d46ca80b50162052c0a28d071a56149c7418d910bc201841d78194803f0404633801f19ae0394039401f8202319c00f80f51b2a037c6c784f507aa054206fc16f016202e400f80b702d6356c2b5810118ce03d46ca84f5029a341c07e85270a4635c430480df1b2105be00f80f51b2a11ec23f84831b26363c1dc901124da040463380b109ea0534683805502de03f42b8416f816a02c402a80fd037505ae0178101820236440758d5b003e04ce0a285271a5504060718cd700f203ac6ad80ed1b12007c07a8d95019e02c40808d8f009604cc23d847f1b260ee421e901124da00942a48d4902ea064c0b5815d01ee0b8a0b5c49900c216743798e950dd21de436e86ff0dbe0a8c0e4413381ea365424c80eb1ab6007c0e982a70eea1dcc75587670d9a36dc06ac0e319ae03ac6ad900f1a0e033c05a808d01aa05c40ba8549022705ac6a4410181d6356c0718cd701ea365424182a70eea3aac91f40df9b1235f40808ee120a1035606780b5201e023424f8132803b127400e401f803e01b607a8d951b2e166c6ad80eb01e2091a00fcd97003e36440f08cd700da356c07580570312364a02bc0eb18ce00cc0b780f51b2a126c0e98bf901e236240758c6700f2018407a8d950936074c06780b9016a02c423d848303ea3f846c78d850772056c13c84750bfa035438c8e991dd639d477288b90202067469580571a9204140dd40d584f201841298f6103be35f433b816d01aa06740d08d49020a34aa036c07900c203d46ca81d300da037c0a78c6701da362432a8d9880db05bc07a8d950936074c0a78c6701da362413e82791b1a361403687750ee63aac366811304c6364a089c0f51b2a033c0fa90511afa07a4116833d022602420fac47b09060db41dc8d8e82df03d46ca849b03a6033c6cd816f1b2611fc10984c882df366c0fa8d8901e2356c03081d301ea36540ff816f0faa084e109877482df07d46c480f11ab6065c07a8d950936074c06780b90c4605bc6c782130eea1e3c264857508f615240ad421383a6083e755904e83ff356c6cd807901ea36540e980df0c9e36620fac07900c203d46ca849b03a6033c05c827f0ca60e3406f87750ee61dc46ad8e750d9a1d5419d80eb020206846a48c67031234ac0198d93020a023c23d84831b1e49fc711867683c3039c07182468203319c6118d7c803f03d46ca8d970936083c00f8d93077e040466b80e301ce319c6c4827f04f201b46cd8d850eea0db473a848903c104066cb80f51b2a126c0fa86d50ef201b408041f59b2e083c00f8d93077e02c40fa8c6701da03ac6c48d5b04fe09e46cd8d8506da183423d8c9f20a2403c6be8d0724ea07a43a841f581ea365424d81f51b1203c403941f583a601b43ba816d9cea1b02089c1751a91007e07a8d95093607d43ba87731cea1d9c366801f0203362407880ed03fd00be0a78c66803f074c07a8d9504fa09fc13c8d8d1b36361400f8cd708fe41446be81e90202363c02b86c118ce03ac01781131ab5040681686ef0a9215340b8816d1a9100be05883b7005e1774080401f9b0a03d46ca80e301ca319c6ad8d99088605240a18d7d1a0e09b400f41e183c2363a0fac1d301ea365406784c908fe335c07381f51b11083e02d8cd7040f038c07281ff98ce01ce0a78d5a80db074c07a81f51b29016e07a8d951b2e126c0e980cf00f2016c695805d034201ca02dc0f51b2a365c24d81d3019e02e405b80b100b6356c07586c718ce3624019806d0d9207e63bc81f5966636620c4cc67006603d46ca849b03a64ab202dcd97032e01e407a8d950936074c067805b00e71d546b987710a92132423d847f0311016e0dc81d301ea016c63380730b5222720e9c0f51b2a10fc6cc41339a0e04cc6c941899c1e364a0a8c5271b2104ce0b881751a9203fc80b40f581ea4542089d00f1a0d03be6ad8c67028605247418d06816707ec0c440a5874a252c0898a488113178418c4071921e017c37640258ab2494200ec64f09950036006839b004a0c94099834d004a00341b8836f003a03342dc822501650076192834f004a00341b8836f0686074c2d580b9000a134c077801d044a08fa00ec70d003a38cc93f8272803b006400e81691a4e099c2cf400d85860c9401281f5014a073400690b70b6a14b411084b301990036192834f0686352c69380a5039a07d430c82c3075207e411091e900e2))) (q (q (ReplayFast.packedGroup 6 0x1404c8d07028234ac35a81851a9201ec224851f034e363c2888d990102074420a85271aba0dec6cb82771b12126c0ce85970caa22f40704009800600cc6ad80571a0e39cc080834d1c61000e00881010066356c00581a91b1a06ac6cb81a51a9203240088d2b00ba00240018d8f19ae035c03c801f009608e403a8d99000a35f420f8449028236440168d07035e007409483e92066056c6c9847f0621007601d80c901ae05c40b08db303c6364c6c283b90269002e0088d2b0012000c6c78cd7097e00cc6ad801f003a13d40a08c671a0e37e46cc841f0892002c6c6829107460e2c0ea802503b5002e6c880210016017406b8079033e00bc6cb83771b36083c36b402f9b22035c03c8597005a0a046c9847f253500b66cd864f04e100760198d5b003e0c7c14883a303aa076c00e8025886600846cc401d863e007c0198d5b074607541a486ae802300cc6ad81a70006363c00f801102763a0c00c8d07003a0534633844900e9007666b80331ab6069c0088e831a0e00e49038d4902ee002409d80230016006406b84bf003e3644030801d1b2636cc20f807508f100760198d5b034e3a0c6838039240e35240bb813b01ee00a400f801d1b1a066c7408d85005e0d241a181d4803b069c09d802305220e8c2af804508d9004600480331ab6366401080110abe31e42bf90d8802336640108cd70006363c008801d02e2341c01c80dd0066356c0d3843b05ba00941db80890096015a012cd991b2210ac6d98d930c06012c6ce8c66803b341c0198d5b034e007c0ea8f3906961bb40378d988023000c6c7805501ba002466b84bf0066356c00f8d99004201bc008802d07760ef41dc83b72402364c6c88c99244611fc215807707c62e12008c055034e022414883a318f207542198d64801336240018d8f19ae035c03c80331ab6007c0028247009636648e182410caa11246c880610932002469581411a0e06bc0088125025200a407f83ef1a92049c0cc87c504fa36340d48f2e802300cc6ad81410316341a004c0031b1e091c00f91c30892364424c8d891b32195401082410066356c0258011000a335c25f81a70012341c01c8025040a0fbc1f081051a9205dc00e847f1b2600dc01e86690c7610e201ec3eb030e073a01bc1d71e2201fa012c0331ab6069c0018d8f048e007c8e184491b2212646c48d990caa004466b80d7004a075c0ea8595071e2ccc3bb8725055900960018d8f000a091c00f91c304823664010800902e2335c0018d8f0022362400f82471b3219548e184491b2212646838039003a11ec1208db31b260ee479c87a2803b035c35e808c8013112402580fd193204ac0d7852903020022008c01f083e470a001c003086e3662001c00318ce335c0b684830d9e1ee2001ccd7090600f400180170092011c6be8d071b32172400e8d8920a21b44367801107ad0076241803d0066356c005801d0eb214441ed401d8906035c0198d5b0d9e1dd437784c902e205dc2ca80431a91000e66b8483007a035c6cc8003047235f42e480251b36193c00e87750eb21e641ed853d0bf500960198d5b1b320084001800b19ae08e46be85c9090600f41bb8d97004a1c1c3ac902900220802012c48301ae1dd42cb84c88017127424d8d9b06ee365a001cd99000a335c24183c701ae12fc6c486550006352400584cb0ee61b34377817102e64184334807f1a0d002e25f8499092e126c6c88d931b2e0efc249802480071954010848301ae00cc6ad801f006e0aa436984cf0996364c6cd8595092a126c0058d971b1a018c1e2829902e2000c6c24037890600f406b87730d9a023a019c0c11b7a053c633801f008e03f4002807524aa04941328d98805f01e41168d9b01160a2c365401f816202d400f80331ab600bc66b80e318ce00dc0b8814901de341c169804d02bd00de0178cd701ce362401b8d970066356c07a8d950b36126c0e9805b03f21c0a02dc02f19ae01cc0738d8901c600dc6cb80331ab603d46ca801f016a0a7c1c88d8d062a03ba017c0371b2e00cc6ad80f51b2a166c24d81d3019e016c26487730d9a02440368d070066356c01780b502e205d4089405b81ea3654241805b1b1d01b607a8d95006e365c0198d5b0b36126c0e980cf007205e40768d8f00b64674046405b805e03d46ca80b908f611fc0ad8d92806700cc68380eb00af05346334033805e00dc6cb82611a92067405a80b70172153c66b807901d6319c01980f11b1203d46ca80371b2e126c0e980cf0d820344361827f04f21b346cd8d850916023c0fa8d92805f00dc00f867f0a9215740178171003e02d4085816905b6015c66b80e301ca03ba02bc01f005e05c408580b502d20cfc6c2807d0672363414180371b2e068c02b8c6701d6356c0bc8d07008e0b5202bc0f51b2a00dc6cb849b03a600cc36d402f805e00dc036402f805e356c07580df19ae00dc6cb80d50152016c0c48d9100ae364a06ac0f51b2a074c01b8d970936037c66b802f1ab603ac633857302da1e3a017c01f016a00bc6c680d5018103b6241919d0ddd00be01b8d9701ea365406f8cd7020e0a7c1c88d8901da00ba083c0371b2e065c07a8d950b3601e424d81d3019e1bfc381878b0ef215d43ea84c90d2e1a64326847f1b3613bc6c9860d0506016c3aa80611b21037e07a8d95006e365c24d801f016a) (ReplayFast.packedGroup 6 0x1e747968673000a008200fc01f002a003c2e1853f018e09d2011c01500be00044e2853f13b5007e011801f002a10342e18539139609d410c80ba804714d429f8015081a170c13a80bb0432271a010c68d0d0600dc0104015881a008c014842f018a01148c1802300520054217840d018a011434586830bde028430d8e5706be13da022c473008a3f345f6404587a20a5c2f7855a802b10bc0118053002a04bc5b4401580a6005413d84f116ad005600a80438692003a00ac0530046103429a8aaf002a03a4062841916ca17bc3e5885900c900a6029805f005200044dc40298046017c00780290086000472d89e513423ce44c6811103e1010e011840d018a017c02191830bde13fa021c53d178900ae2f780428053008c02f840d179603142788bc880474a3c206401b878e0f4475189e6802f005c1354019824a006409b85071e4d006600d8019026e0b7c44f4019800a00ac01180190052047409b92450972006c094804d008a08cc001860f0b7d01160148044809b0064011802b0a0e0964014811d0d8a013400c802b22860ffa026c02907ea011600089de8037141c09b82df0032491404f83250f6e0114703823d00ea03ac82580010b56006c2a08545031d006e02781550b56006a022c2df026e49140158023003200a408e84b9044a0c840db82430abe0a443e182af0b560114037818f0a82274a022c1470089012e2d8817a809301bc10485430041011e03781f2808b31040a78d288087001401640418ade0424049401b80361024477403f8a16103201ec06f0d2500ee34680399c7e1f3c87480b30d2500de166867906d61e5c2e2911a8017006400540358b7a089a016c02d152100ce342832e805f3f441174027958a1a24013891b0d2a0af4554899f03860d1c54b402786aa267a012c58b07122ec4345832b004a034a010c001132100560108b2b002a007c2f7805f02422c5a010c015004209ec5964015965a01bc01390190029009e0028209145900865968545161100463eb82ec8007000c2d280111e22400c2d8822b0a9500462c1857f004219a433184eb002218dc0664011802216040618005002e008c0138d550ac60ff2010c57f0b06000c15a8585200608dc11c8d6f029e3212008c00309c200444548e4121f233e4019830c8023000c0088fc901850046801800321f21384019801104be11a2008c4e104de19a2001d003006600bc2d0840f0cd202140408087004233e411b822b0472000c20688bb03de3742001c2ff1ba232146718daf00061104008402f8b4600bc01a80f3073a0d640dc8001104e18844044035805e0e740d486630522409c1a487a6805f00dc2d184e51196400c3f3802f039a0ea41a18663007e4ad430f402fa006082c01785a309ca07046df80c2805f400c2d184e511961f9c01b84d900660d241a3829503aa00bc04181a706821c5401a40378b46136427288cb200600cc17b83a706521aa42ea80670186418c1ab829501064462019c03309c219a415d803701e200cc1d485b309c2028c00285d307ee198404e83e502460a6c1ab81a9034a00e201bc5b30066138405190f9006e001415d85d307ee198416282c707ca3b1c09180af085206c414d83570073183408640379dfa00ce051880500663cd4317865f070e1bda019c8050066028c01b8d2702ca11c437b4037a10e13640d94033a4162012017c1e920c500b61cf8131005a2a1475183c71f9e2a4c345802f02b221242a2804f01f210ba017c467006237ca016c849200616c47518f3907ce131a012c06f2449007e00089e8803b0d7c7f240119b861b02005c02300520f62004c1fd0195000e0198d5b0006319c27a814d1a0e007c0d380fd031607541a581e68007000c6ca8e070016002428f8047000a0042004c00b000636540198d5b001216846cb8e071b1e007420f844b09ca36646c883b11dba1d743ab80050252341c03f80410bde1bb200ec00b000636541938d07000a02942a286ec801700cc6ad80031b2a00242d08e071b1e007c0e581d10016341c28f81411a5600740f58075003204ec1b38025095a144c14791c2804b14446c891eb08460d645ca8b3f172601bc096401d800636547038d8f0016341c28880090066356c0e585a11b2e165400f841f089636646c880211dba1d843c08547096200c2005c171000636540198d5b001216846cb8e071b1e0c9c0c1844b09b600146a48d91033a3b74751875d24aa42b437580f724ea099c005815c8013000c6ca8e070012341c193844b000a3a8c92a810301fa14b2008c129024a040c28b40098066356c00f81411a56069c7f54003803e00440198d5b000600240ea40038022000c0198d5b0352069c18f801d15ba36047618d0f2106001403881291a0d00760198d5b034e0402004c01d0b2a00440048d910932000c25f80331ab6007c0e6802518ce11e406d802d050a442423d80510992363c1d98774805b007c0198d5b002200740e68f2e804b3cbc761401d802200246c88061000600cc6ad801f03ae07640c881a5035606a41c78d491b2e363403d801d1ac20f746c4401d8066356c00f801103ae069c69581d90006319c09f8d07069a39ca008c003006606346ad400b8a9a364a004c0030066356c0048add000a026468381411a56002c92d84bf0a4e168a005c0030066356c00f800915ba)) (q (ReplayFast.packedGroup 6 0x1c1aa800d06aa0d2400c400380020d24004801b0026003486e81ad002a0f1c00191b51005002627d8519000200140888009000a3ce400080110222002a008c3491e72005c751400f800a00441a683430017001c7d2800a800707ec86e83c70bae000c1e8800e8037001400340198ec6002a008c34f2032001400840158a76005200bc05500310026003916b0011000e00180348027000c08f401180061bb2007c00313c5003600189ee8017000c4da4009800626b2003c9990007001c0048003007e00b2003c6830036002c000800d000e00744d4400b805a0004005800f000e0082007c0030016001c1a486830f2e002471f9019219100360048003005a1eb404b801f0002001479c86ab069e0254009400ba16a000e000802500060bfc01185330379000e005806f00060792005c009004a008c0fb81bc800714f401789f10006002c1a18023004a1294001800b069e001400681bd03f614840084003894a009400189a3004a400c0fd80470045000e01980230d16000c17f803906be1cf43a787ed072a427c82681b90c36159491d8f350b52092c6f481bd03f60814678800f00b22c7400b8e04804b001c29e89ea8047001400382ab2116001429e898e802343a47658010803f343c016400f8d1643a40188cf0800f001c004809a800f001c0048052800f1a0c00d801f000e170c00780270bde009401189aa804f007c0359224803f009c01440078d6e1f34003802d081a05fc00f400f801e002401583530405008e01189be806b0004502402d8a8a0052014c009003d003e004800e803b0bfc0078029002607ec00e800523e228fa014c2ff001e00743468029000a28fc166854316c600b479c811101561f7a014c2ff001e00744a08029005b14f4005402996d61a3468780150bea1a4c3e6872b1f8a001451f401d803a0bfc007802f0002281a00ec68d0d063b3c17f840d000a00a400e82a110090076326835f0bfa0bfc007868d1fce00748dd861b0e9e1cd40168289060e455c165803502b2005429c8a64805b12a431287b30f3215142fb40298d0644741af802905fe003c002802c806b15942b6402d92f244c401640318e521cac6f6874d08ee1a72014c6510445009650385ef1419008e34286950e5e391c3998fc306be3cf409e8e4a802b0cb40148015065a0094004832c802b0cb4004832d000a008c017801480470cb400285b30d0641a4011898a804b009402180ba805f00bc2d880290c7a071408a8f35206e0efc018825d0cb200ce1089002806300a4175908b005f0d84947802980121032013c009014e1032010c0051325006e3ed8006802f059c0174015804e284a005c0011375002670080078016001c0048ea3078e3ce40888fcf007a19c4336806f1cb20014727817d1511002e00380091f9e01bc72c90b5200600140fd8545008e295a004c007000a13ec28c81110091001e000800900de07cc0fd803d0ce2393c003866d1cb2400c218817d0a2227c2004c00700de3964002899a800f001c037803d2496208406c8216800f001c00a800900de39640bf92731a4a06fc27d8f390d560c1412c4007800e006c00484e505b6000c8df81ed0832433c6b8840309f63ce400586f1068a0d2400b401b802a01bc72c801b005206fa003c009000e1384851871f09e6046c1c3857f1dc6153a003c007003600540378e590012000c2268021005200c45c38bb9062600cc58940318a722f145f48245017900a6037823a80370024001806f1cb20952003c0150012000c037803d0cde3964341841f09ca08d40f680070b46159400d8bcf1bfe303200dc00900de08ec27291bf22da07b400191a3066500560048003036a0d82004c015003600040378e59140214fc4ea84fb0976106479380350012002c09c8029017e20f42c9402989f6102c20e82932341006e0378e59062d00562a180011032183a004c2290e85001e0108009000e00044fc40078052001c0278005002a00ec5254015800a011400a801b00962c8a00dc01b021e083407d401b802a49c40fd900300262fc4464853517a611140bd4015802a00dc2e681fb00260d5400d401580de00c41068014806f001402240078052001401b8007009e0104022c83f0c1d01066878041256226ca020c2cf009a010495889e7008a23d2020c355008204242064041808227cc29a89e68083176c26e8f9d07020f243e980410199013e00089f6808b14d408c85ca806f011401b8f5909ba15e48b78109078501360848030808b423c02740379136183a014c005000200a40278a4b000e400c0fd815703e500a6014816313ed00a6037804c801300044fc8021001200a44e4805113ea00dc018805907d618f40e34037a006084410281fb008a1a4c3e6872b05da04444098117006e279a028c021001217bc4e4804da44a011634689a505b60de41878309044a464438e8349211a0c82004c9f90052011400489f5136617bc00d82cf052e393c2888d0f13cd006e4ec801b052d002600489f8808b00a401dcb0702a6400c0034009a00607ec102800903e500de1f783f2801300c402c85b303ba0fac0044029800a29d45258037000a00c42f7802914e2423c0e34037800a29d401b8543015900de002922514e900a631e8030804700ec3cb4021800227ea00fc0010046005400f89a713961a342f986930f9a) (ReplayFast.packedGroup 0 0x12003c0028001000601a2000c0050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27060 : (runProg 6 (evenMask 217) (s27060,get4 s27060 0) p27060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h12 h22 h28 h30 h44 h46 h54 h61 h64 h76 h84 h94 h107 h115 h116
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u108 := (R u44 Z2242 44)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u115 (R u107 Z3058 107) 115) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u124 := (R (R (R (R (R Z3118 u108 108) u116 116) u122 122) u123 123) u128 128)
  have good : Claims4 f s27060 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4116 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5297 u22 22),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1762,(R Z5848 u124 124),Z1762,Z1762⟩,Z2738⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4420,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),Z5402,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1931,(R Z6842 u28 28),Z1931,Z1931⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z421 65),Z4938,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1353,(R Z5519 u124 124),Z1353,Z1353⟩,⟨(R u121 Z2119 121),Z7075,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3472⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5052 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1598,Z5659,Z1598,Z1598⟩,⟨(R u107 Z2433 107),Z7506,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4242 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z948 84),(R Z5325 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1819,Z6715,Z1819,Z1819⟩,Z2829⟩,⟨⟨(R u7 Z304 7),Z4488,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,Z5425,Z1182,Z1182⟩,⟨(R u7 Z1992 7),Z6884,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z485,Z4959,Z485,Z485⟩,⟨(R Z1393 u123 123),Z5550,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u107 Z2226 107),(R Z7136 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3546⟩,⟨⟨(R u7 Z723 7),(R Z5211 u22 22),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1638,Z5686,Z1638,Z1638⟩,⟨Z2489,Z7612,Z2489,Z2489⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4292,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5349,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u44 Z1836 44),(R Z6762 u116 116),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u115 Z2864 115)⟩,⟨⟨(R u71 Z327 71),Z4580,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1224,Z5451,Z1224,Z1224⟩,⟨Z2031,Z6911,Z2031,Z2031⟩,Z3351⟩,⟨⟨(R u44 (R u12 Z550 12) 44),Z4985,(R u44 (R u12 Z550 12) 44),(R u44 (R u12 Z550 12) 44)⟩,⟨(R Z1499 u125 125),Z5590,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z7298,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,Z3596⟩,⟨⟨Z772,(R (R Z5245 u22 22) u124 124),Z772,Z772⟩,⟨(R u65 Z1703 65),Z5714,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2551 121),(R Z7691 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4360,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1072,Z5374,Z1072,Z1072⟩,⟨Z1893,(R Z6791 u116 116),Z1893,Z1893⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z344 7),Z4710,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1279 121),Z5487,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2070,(R Z6996 u28 28),Z2070,Z2070⟩,Z3390⟩,⟨⟨Z629,Z5013,Z629,Z629⟩,⟨Z1562,(R Z5630 u124 124),Z1562,Z1562⟩,⟨(R (R Z2346 u110 110) u125 125),Z7428,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3647⟩,⟨⟨(R u1 Z814 1),(R Z5265 u22 22),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1741,Z5776,Z1741,Z1741⟩,⟨(R u115 Z2655 115),(R Z7796 u116 116),(R u115 Z2655 115),(R u115 Z2655 115)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4204 u22 22),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z901 84),(R Z5307 u22 22),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1788 u51 51),Z5857,(R Z1788 u51 51),(R Z1788 u51 51)⟩,Z2757⟩,⟨⟨Z247,Z4448,Z247,Z247⟩,⟨(R u7 Z1148 7),Z5407,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1957,Z6848,Z1957,Z1957⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u65 Z428 65),Z4942,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),Z5525,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2126 121),Z7101,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3498⟩,⟨⟨Z689,(R Z5193 u22 22),Z689,Z689⟩,⟨Z1603,Z5664,Z1603,Z1603⟩,⟨(R u107 Z2438 107),(R Z7578 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4252 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u115 Z961 115),Z5330,(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R u44 Z1823 44),(R Z6738 u28 28),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R Z2851 u51 51)⟩,⟨⟨(R u7 Z314 7),(R Z4506 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1205 u20 20) u22 22),Z5431,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u7 Z1997 7),Z6888,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z489 u76 76),Z4965,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1443 u76 76) u124 124),Z5568,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z7200 u116 116),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3563⟩,⟨⟨(R u71 Z739 71),(R Z5216 u22 22),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u94 Z1646 94),(R Z5691 u124 124),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R (R Z2505 u108 108) u128 128),Z7622,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4304,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5353,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1848,Z6767,Z1848,Z1848⟩,(R u115 Z2869 115)⟩,⟨⟨(R u71 Z331 71),Z4628,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1232,Z5461,Z1232,Z1232⟩,⟨Z2052,Z6925,Z2052,Z2052⟩,Z3359⟩,⟨⟨(R u12 Z557 12),Z4991,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5596 u124 124),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2295,(R Z7322 u28 28),Z2295,Z2295⟩,Z3613⟩,⟨⟨Z782,(R Z5250 u22 22),Z782,Z782⟩,⟨Z1720,Z5735,Z1720,Z1720⟩,⟨Z2576,(R Z7735 u28 28),Z2576,Z2576⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4382,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,Z5379,Z1103,Z1103⟩,⟨Z1898,Z6809,Z1898,Z1898⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨(R u71 Z364 71),(R Z4732 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5493,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2075,Z7053,Z2075,Z2075⟩,Z3441⟩,⟨⟨Z646,Z5018,Z646,Z646⟩,⟨Z1578,Z5637,Z1578,Z1578⟩,⟨Z2404,(R Z7442 u116 116),Z2404,Z2404⟩,Z3665⟩,⟨⟨(R u65 Z843 65),(R Z5270 u22 22),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1749,Z5785,Z1749,Z1749⟩,(R (R (R u115 Z2663 115) u116 116) u123 123),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4216 u22 22),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z906 84),Z5313,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u107 Z1793 107),(R Z5869 u124 124),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R Z271 u22 22),(R Z4464 u124 124),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u71 Z1163 71),(R Z5415 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6856,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u44 Z3079 44)⟩,⟨⟨Z440,Z4949,Z440,Z440⟩,⟨Z1373,(R Z5530 u124 124),Z1373,Z1373⟩,⟨(R u44 Z2151 44),(R Z7118 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3505⟩,⟨⟨Z705,(R Z5201 u22 22),Z705,Z705⟩,⟨Z1614,Z5669,Z1614,Z1614⟩,⟨(R u107 Z2446 107),(R Z7590 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3754⟩⟩,⟨⟨⟨Z35,Z4264,Z35,Z35⟩,⟨(R u84 Z1001 84),Z5337,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u44 Z1827 44),Z6752,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2855⟩,⟨⟨(R u71 Z318 71),Z4512,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1212,Z5437,Z1212,Z1212⟩,⟨(R u71 Z2013 71),Z6892,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3322⟩,⟨⟨Z493,Z4972,Z493,Z493⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5575 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R u107 Z2241 107) u123 123),Z7242,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3572⟩,⟨⟨(R u71 Z746 71),(R Z5223 u22 22),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),(R Z5696 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u115 Z2535 115) 121),(R Z7651 u28 28),(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4312,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1044 u22 22),Z5359,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1866 u108 108),Z6772,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2885⟩,⟨⟨(R u7 Z335 7),Z4646,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),Z5467,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2057,Z6937,Z2057,Z2057⟩,Z3376⟩,⟨⟨Z599,Z4996,Z599,Z599⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5609,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7356 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3617⟩,⟨⟨Z800,(R Z5255 u22 22),Z800,Z800⟩,⟨Z1729,Z5751,Z1729,Z1729⟩,⟨Z2596,(R (R Z7761 u28 28) u116 116),Z2596,Z2596⟩,Z3861⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4400,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u94 Z1116 94),Z5391,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1911,Z6820,Z1911,Z1911⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z368 71),(R Z4925 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u94 Z1319 94),Z5507,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2079,Z7059,Z2079,Z2079⟩,Z3447⟩,⟨⟨Z652,Z5036,Z652,Z652⟩,⟨Z1585,(R Z5648 u124 124),Z1585,Z1585⟩,⟨Z2417,Z7455,Z2417,Z2417⟩,Z3689⟩,⟨⟨(R u65 Z851 65),(R Z5276 u22 22),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1753,Z5817,Z1753,Z1753⟩,Z2678,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4228 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z940 u20 20) u51 51),Z5319,(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨(R u115 (R u107 Z1799 107) 115),Z6313,(R u115 (R u107 Z1799 107) 115),(R u115 (R u107 Z1799 107) 115)⟩,(R Z2771 u125 125)⟩,⟨⟨Z295,Z4476,Z295,Z295⟩,⟨(R u71 Z1171 71),Z5420,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1984 7),(R Z6867 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3231⟩,⟨⟨Z459,Z4953,Z459,Z459⟩,⟨(R Z1389 u123 123),(R Z5540 u124 124),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z7129 u28 28),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3521⟩,⟨⟨(R u7 Z716 7),(R (R Z5206 u22 22) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5681,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2461 44),(R (R Z7595 u28 28) u116 116),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4268,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1008 84),Z5342,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1831,Z6756,Z1831,Z1831⟩,Z2859⟩,⟨⟨(R u71 Z322 71),Z4544,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1220 84),Z5444,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2021 71),Z6896,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3333⟩,⟨⟨(R u107 Z538 107),Z4979,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1484,Z5585,Z1484,Z1484⟩,⟨(R u44 Z2256 44),Z7259,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3589⟩,⟨⟨Z758,(R Z5236 u22 22),Z758,Z758⟩,⟨(R u65 Z1692 65),Z5704,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u115 Z2544 115) 121),Z7667,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,Z3824⟩⟩,⟨⟨⟨Z87,Z4322,Z87,Z87⟩,⟨Z1053,Z5363,Z1053,Z1053⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z6783 u28 28),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u7 Z340 7),(R Z4666 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),Z5472,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2064,Z6965,Z2064,Z2064⟩,Z3384⟩,⟨⟨Z618,Z5002,Z618,Z618⟩,⟨Z1553,(R Z5615 u124 124),Z1553,Z1553⟩,⟨Z2336,(R Z7386 u116 116),Z2336,Z2336⟩,Z3635⟩,⟨⟨(R Z807 u76 76),(R Z5260 u22 22),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1736,Z5771,Z1736,Z1736⟩,⟨(R (R Z2611 u118 118) u122 122),Z7777,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4412,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),Z5397,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1923,Z6833,Z1923,Z1923⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u1 Z392 1),(R Z4934 u22 22),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u94 Z1326 94),Z5513,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u57 Z2089 57),Z7070,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3454⟩,⟨⟨Z663,Z5044,Z663,Z663⟩,⟨Z1592,Z5653,Z1592,Z1592⟩,⟨(R Z2427 u43 43),Z7482,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3696⟩,⟨⟨Z859,(R (R Z5290 u22 22) u124 124),Z859,Z859⟩,⟨Z1758,Z5832,Z1758,Z1758⟩,(R (R Z2691 u20 20) u51 51),Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4192 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z892 84),(R Z5300 u22 22),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1763,(R Z5850 u124 124),Z1763,Z1763⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4422,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),Z5404,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1937,(R Z6845 u28 28),Z1937,Z1937⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u65 Z422 65),Z4939,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z5521,Z1358,Z1358⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7076,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3475⟩,⟨⟨Z679,(R Z5054 u124 124),Z679,Z679⟩,⟨Z1600,Z5660,Z1600,Z1600⟩,⟨(R u107 Z2434 107),(R Z7522 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4243 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u115 (R u84 Z950 84) 115),Z5326,(R u115 (R u84 Z950 84) 115),(R u115 (R u84 Z950 84) 115)⟩,⟨(R u44 Z1820 44),Z6722,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2834⟩,⟨⟨(R u7 Z306 7),Z4492,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1191,Z5428,Z1191,Z1191⟩,⟨(R u7 Z1993 7),Z6885,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3257⟩,⟨⟨Z486,Z4960,Z486,Z486⟩,⟨(R u84 Z1422 84),Z5560,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u107 Z2228 107),(R Z7178 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3547⟩,⟨⟨(R u7 Z725 7),(R Z5212 u22 22),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1640,Z5687,Z1640,Z1640⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z7618,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4300,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5350 u124 124),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1837,Z6764,Z1837,Z1837⟩,Z2865⟩,⟨⟨(R u71 Z328 71),(R Z4584 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1225 84),(R Z5452 u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2042,Z6920,Z2042,Z2042⟩,Z3352⟩,⟨⟨(R u12 Z551 12),Z4988,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5591,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z7300,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,Z3608⟩,⟨⟨Z774,(R Z5246 u22 22),Z774,Z774⟩,⟨(R u65 Z1704 65),(R Z5715 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,Z7699,Z2560,Z2560⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4364 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1073,Z5375,Z1073,Z1073⟩,⟨Z1894,Z6797,Z1894,Z1894⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨(R u71 Z361 71),Z4712,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),Z5488,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2071,(R (R Z6999 u28 28) u116 116),Z2071,Z2071⟩,Z3425⟩,⟨⟨Z638,Z5014,Z638,Z638⟩,⟨Z1563,Z5632,Z1563,Z1563⟩,⟨(R Z2347 u125 125),(R Z7434 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3649⟩,⟨⟨(R u1 Z817 1),(R (R Z5266 u22 22) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,(R Z5777 u124 124),Z1743,Z1743⟩,⟨(R u115 Z2658 115),(R Z7825 u116 116),(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4208 u22 22),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z903 84),(R (R Z5310 u22 22) u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1789 u43 43) u51 51),(R Z5858 u124 124),(R (R Z1789 u43 43) u51 51),(R (R Z1789 u43 43) u51 51)⟩,Z2758⟩,⟨⟨(R Z268 u22 22),Z4456,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u7 Z1149 7),Z5412,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1963,Z6849,Z1963,Z1963⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z430 65),Z4944,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),Z5526,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2128 121),Z7106,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3500⟩,⟨⟨(R u94 Z690 94),(R Z5196 u22 22),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1604,Z5665,Z1604,Z1604⟩,⟨(R u107 Z2439 107),Z7582,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4256,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z997 84),Z5332,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1824,Z6739,Z1824,Z1824⟩,(R u115 Z2852 115)⟩,⟨⟨(R u7 Z315 7),(R Z4507 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1207 u20 20),Z5432,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2007 71),Z6889,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3318⟩,⟨⟨(R Z490 u76 76),Z4966,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1447,Z5569,Z1447,Z1447⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z7217 u28 28),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3564⟩,⟨⟨(R u71 Z740 71),(R Z5219 u22 22),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1649,Z5692,Z1649,Z1649⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z7637,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4305 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z5355,Z1023,Z1023⟩,⟨Z1851,Z6768,Z1851,Z1851⟩,Z2875⟩,⟨⟨(R u71 Z332 71),Z4638,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,Z5463,Z1235,Z1235⟩,⟨Z2053,Z6926,Z2053,Z2053⟩,Z3372⟩,⟨⟨(R u44 (R u12 Z559 12) 44),Z4992,(R u44 (R u12 Z559 12) 44),(R u44 (R u12 Z559 12) 44)⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5597,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨Z2308,Z7326,Z2308,Z2308⟩,Z3614⟩,⟨⟨Z788,(R Z5251 u22 22),Z788,Z788⟩,⟨Z1723,Z5737,Z1723,Z1723⟩,⟨(R Z2581 u54 54),(R (R Z7739 u28 28) u116 116),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3858⟩⟩,⟨⟨⟨Z141,Z4384,Z141,Z141⟩,⟨(R u94 Z1107 94),(R Z5380 u124 124),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1900,Z6812,Z1900,Z1900⟩,(R u57 Z2937 57)⟩,⟨⟨(R u71 Z365 71),(R Z4921 u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5497 u124 124),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2076,Z7055,Z2076,Z2076⟩,Z3443⟩,⟨⟨Z647,(R Z5019 u124 124),Z647,Z647⟩,⟨Z1579,Z5640,Z1579,Z1579⟩,⟨Z2405,Z7443,Z2405,Z2405⟩,Z3670⟩,⟨⟨(R u65 Z845 65),(R Z5271 u22 22),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1750,(R Z5786 u124 124),Z1750,Z1750⟩,(R (R (R u115 Z2664 115) u116 116) u123 123),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4224 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z915,Z5315,Z915,Z915⟩,⟨(R u115 Z1794 115),(R Z5872 u124 124),(R u115 Z1794 115),(R u115 Z1794 115)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z288,Z4469,Z288,Z288⟩,⟨(R u71 Z1165 71),Z5416,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6863,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u12 Z452 12),(R Z4950 u124 124),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1375,Z5531,Z1375,Z1375⟩,⟨(R Z2161 u46 46),Z7119,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3506⟩,⟨⟨(R u7 Z707 7),(R Z5202 u22 22),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5670 u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2451,(R Z7591 u28 28),Z2451,Z2451⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4265,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1002 84),(R Z5338 u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1828,Z6753,Z1828,Z1828⟩,(R u115 Z2856 115)⟩,⟨⟨(R u71 Z319 71),Z4541,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1213 84),Z5440,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2016 71),Z6893,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3323⟩,⟨⟨(R u12 Z496 12),Z4976,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5576,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u44 Z2253 44),(R Z7248 u28 28),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3574⟩,⟨⟨(R u71 Z748 71),(R Z5227 u22 22),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),Z5697,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2538 121),Z7654,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4313,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1046 u22 22),Z5360,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z1867 u116 116),Z6773,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z2888⟩,⟨⟨(R u7 Z336 7),Z4648,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1265 121),Z5469,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2058,Z6939,Z2058,Z2058⟩,Z3378⟩,⟨⟨Z603,Z4999,Z603,Z603⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5610,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7357 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3619⟩,⟨⟨Z804,(R (R Z5256 u22 22) u124 124),Z804,Z804⟩,⟨Z1732,Z5762,Z1732,Z1732⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7769,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3864⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4408,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u94 Z1119 94),Z5394,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1919,Z6822,Z1919,Z1919⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z369 71),(R Z4927 u22 22),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u94 Z1320 94),(R Z5508 u124 124),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2080,Z7061,Z2080,Z2080⟩,Z3449⟩,⟨⟨Z653,Z5038,Z653,Z653⟩,⟨Z1586,(R Z5650 u124 124),Z1586,Z1586⟩,⟨(R Z2423 u43 43),(R Z7472 u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3690⟩,⟨⟨(R u65 Z853 65),(R Z5285 u22 22),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1754,Z5819,Z1754,Z1754⟩,Z2680,(R Z4056 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4232 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z942 u20 20) u51 51),Z5320,(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,⟨(R u115 (R u107 Z1805 107) 115),Z6425,(R u115 (R u107 Z1805 107) 115),(R u115 (R u107 Z1805 107) 115)⟩,Z2825⟩,⟨⟨Z296,Z4484,Z296,Z296⟩,⟨(R u71 Z1172 71),Z5421,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1986 7),Z6868,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z473,Z4954,Z473,Z473⟩,⟨(R Z1390 u123 123),Z5544,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z7130 u28 28),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3522⟩,⟨⟨(R u7 Z719 7),(R Z5207 u22 22),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u94 Z1634 94),Z5683,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2463,(R Z7596 u28 28),Z2463,Z2463⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4272,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1010 84),Z5344,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u44 Z1832 44),Z6757,(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2860⟩,⟨⟨(R u71 Z324 71),(R Z4548 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1221 84),Z5447,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2022 71),Z6898,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3335⟩,⟨⟨(R Z540 u76 76),Z4981,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1485,(R Z5586 u124 124),Z1485,Z1485⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z7276 u116 116),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,Z3591⟩,⟨⟨Z761,(R Z5237 u22 22),Z761,Z761⟩,⟨(R u65 Z1694 65),(R Z5705 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u115 Z2547 115) 121),Z7673,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4332,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1058,Z5366,Z1058,Z1058⟩,⟨Z1871,Z6784,Z1871,Z1871⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u7 Z341 7),(R Z4668 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1274 121),Z5481,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2067,Z6976,Z2067,Z2067⟩,Z3385⟩,⟨⟨Z620,Z5005,Z620,Z620⟩,⟨Z1554,Z5616,Z1554,Z1554⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7413 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3642⟩,⟨⟨(R Z809 u76 76),(R Z5261 u22 22),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1738,(R Z5772 u124 124),Z1738,Z1738⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7780 u116 116),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4413 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),Z5399,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1924,Z6836,Z1924,Z1924⟩,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4935 u22 22) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u94 Z1331 94),Z5514,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7071,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3456⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5045 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1594,Z5655,Z1594,Z1594⟩,⟨(R u107 Z2428 107),(R Z7488 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3710⟩,⟨⟨Z864,(R Z5291 u22 22),Z864,Z864⟩,⟨Z1759,(R Z5837 u124 124),Z1759,Z1759⟩,(R Z2692 u20 20),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4196 u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z894 84),(R (R Z5301 u22 22) u124 124),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1764,Z5851,Z1764,Z1764⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4424,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),Z5405,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z6846 u28 28) u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z424 65),Z4940,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1360,Z5522,Z1360,Z1360⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7085 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3489⟩,⟨⟨Z680,Z5055,Z680,Z680⟩,⟨Z1601,(R Z5661 u124 124),Z1601,Z1601⟩,⟨Z2435,(R Z7568 u28 28),Z2435,Z2435⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4244 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u115 (R u84 Z952 84) 115),Z5328,(R u115 (R u84 Z952 84) 115),(R u115 (R u84 Z952 84) 115)⟩,⟨Z1821,Z6725,Z1821,Z1821⟩,(R Z2848 u51 51)⟩,⟨⟨(R u7 Z309 7),Z4504,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1202,(R Z5429 u124 124),Z1202,Z1202⟩,⟨(R u7 Z1995 7),Z6886,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z487 u76 76),Z4963,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u84 Z1425 84),(R Z5564 u124 124),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u107 Z2230 107),Z7182,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3550⟩,⟨⟨(R u71 Z733 71),(R Z5214 u22 22),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u94 Z1643 94),Z5689,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z7620,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4301,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5351,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u44 Z1838 44),Z6765,(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2866⟩,⟨⟨(R u71 Z329 71),Z4588,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1226 84),Z5453,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2044,(R Z6922 u28 28),Z2044,Z2044⟩,Z3353⟩,⟨⟨(R u44 (R u12 Z553 12) 44),(R Z4989 u124 124),(R u44 (R u12 Z553 12) 44),(R u44 (R u12 Z553 12) 44)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5592,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z7301,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,Z3609⟩,⟨⟨(R u12 Z775 12),(R Z5247 u22 22),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1706,Z5716,Z1706,Z1706⟩,⟨Z2564,(R Z7733 u28 28),Z2564,Z2564⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4374,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1074,Z5376,Z1074,Z1074⟩,⟨Z1895,Z6803,Z1895,Z1895⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨(R u71 Z362 71),(R Z4716 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1282,Z5491,Z1282,Z1282⟩,⟨Z2073,(R Z7043 u28 28),Z2073,Z2073⟩,Z3427⟩,⟨⟨Z641,Z5015,Z641,Z641⟩,⟨Z1566,Z5635,Z1566,Z1566⟩,⟨Z2401,Z7438,Z2401,Z2401⟩,Z3651⟩,⟨⟨(R u1 Z823 1),(R Z5267 u22 22),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,Z5778,Z1744,Z1744⟩,⟨(R (R (R u115 Z2660 115) u116 116) u123 123),(R Z7830 u116 116),(R (R (R u115 Z2660 115) u116 116) u123 123),(R (R (R u115 Z2660 115) u116 116) u123 123)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4210 u22 22),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z904 84),(R Z5311 u22 22),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1790 u43 43) u51 51),Z5859,(R (R Z1790 u43 43) u51 51),(R (R Z1790 u43 43) u51 51)⟩,Z2761⟩,⟨⟨Z269,Z4460,Z269,Z269⟩,⟨(R u71 Z1158 71),(R Z5413 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6850,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z431 65),Z4945,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1370,Z5528,Z1370,Z1370⟩,⟨Z2136,(R Z7108 u28 28),Z2136,Z2136⟩,Z3501⟩,⟨⟨(R u94 Z692 94),(R Z5197 u22 22),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1605,Z5666,Z1605,Z1605⟩,⟨(R u107 Z2440 107),(R Z7588 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4260,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z998 84),Z5333,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1825,Z6748,Z1825,Z1825⟩,Z2853⟩,⟨⟨(R u7 Z316 7),(R Z4508 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1208 u20 20) u22 22),Z5433,(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R u71 Z2010 71),Z6890,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3319⟩,⟨⟨Z491,Z4967,Z491,Z491⟩,⟨Z1461,(R Z5570 u124 124),Z1461,Z1461⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z7221,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3566⟩,⟨⟨(R u71 Z742 71),(R (R Z5220 u22 22) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1657 u128 128),Z5694,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2507,(R Z7646 u28 28),Z2507,Z2507⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4307 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,Z5356,Z1038,Z1038⟩,⟨Z1857,(R Z6769 u28 28),Z1857,Z1857⟩,Z2878⟩,⟨⟨(R u71 Z333 71),Z4640,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1239 57),Z5465,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2055,Z6934,Z2055,Z2055⟩,Z3373⟩,⟨⟨(R u44 (R u12 Z561 12) 44),Z4994,(R u44 (R u12 Z561 12) 44),(R u44 (R u12 Z561 12) 44)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5605,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨Z2310,Z7337,Z2310,Z2310⟩,Z3615⟩,⟨⟨Z794,(R Z5252 u22 22),Z794,Z794⟩,⟨Z1724,(R Z5741 u124 124),Z1724,Z1724⟩,⟨(R Z2582 u54 54),(R (R Z7757 u28 28) u116 116),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3859⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4392,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1108,Z5381,Z1108,Z1108⟩,⟨Z1903,Z6815,Z1903,Z1903⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z366 71),(R Z4922 u22 22),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5498,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2077,Z7056,Z2077,Z2077⟩,Z3445⟩,⟨⟨Z649,Z5020,Z649,Z649⟩,⟨Z1583,(R Z5641 u124 124),Z1583,Z1583⟩,⟨Z2411,(R Z7444 u28 28),Z2411,Z2411⟩,Z3675⟩,⟨⟨(R u65 Z847 65),(R Z5274 u22 22),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1751,Z5787,Z1751,Z1751⟩,(R (R u115 Z2665 115) u123 123),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4225 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,Z5316,Z917,Z917⟩,⟨(R u107 Z1796 107),Z6029,(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z289,Z4471,Z289,Z289⟩,⟨(R u71 Z1167 71),(R Z5417 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1977,Z6864,Z1977,Z1977⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u12 Z453 12),Z4951,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1379,Z5532,Z1379,Z1379⟩,⟨Z2171,Z7122,Z2171,Z2171⟩,Z3517⟩,⟨⟨(R u7 Z713 7),(R Z5204 u22 22),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5671,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z7592 u28 28),Z2454,Z2454⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4266,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1004 84),Z5339,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u44 Z1829 44),(R Z6754 u28 28),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u115 Z2857 115)⟩,⟨⟨(R u71 Z320 71),Z4542,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1215 84),(R Z5441 u124 124),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2018 71),Z6894,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3326⟩,⟨⟨(R Z519 u43 43),(R Z4977 u124 124),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5582 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u44 Z2254 44),(R Z7251 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3575⟩,⟨⟨(R u71 Z749 71),(R (R Z5233 u22 22) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),Z5702,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),(R Z7658 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4315,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1047 u22 22),(R Z5361 u124 124),(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6780,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z2897⟩,⟨⟨(R u7 Z337 7),Z4652,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1268 121),Z5470,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2061,Z6940,Z2061,Z2061⟩,Z3380⟩,⟨⟨Z609,(R Z5000 u124 124),Z609,Z609⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5611,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7361 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3620⟩,⟨⟨(R Z805 u76 76),(R Z5257 u22 22),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1734,Z5767,Z1734,Z1734⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7771,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3866⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4409,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1125 u118 118),(R Z5395 u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1920,Z6823,Z1920,Z1920⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z370 71),(R Z4929 u22 22),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1322,Z5509,Z1322,Z1322⟩,⟨Z2082,Z7062,Z2082,Z2082⟩,Z3451⟩,⟨⟨Z654,(R Z5040 u124 124),Z654,Z654⟩,⟨Z1588,Z5651,Z1588,Z1588⟩,⟨Z2425,Z7474,Z2425,Z2425⟩,Z3691⟩,⟨⟨(R u65 Z854 65),(R Z5286 u22 22),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1755,Z5820,Z1755,Z1755⟩,Z2683,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4240 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z943 u51 51),Z5321,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u115 (R u107 Z1808 107) 115),Z6713,(R u115 (R u107 Z1808 107) 115),(R u115 (R u107 Z1808 107) 115)⟩,Z2827⟩,⟨⟨Z297,Z4485,Z297,Z297⟩,⟨(R u71 Z1174 71),Z5423,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1987 7),Z6871,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z476,Z4955,Z476,Z476⟩,⟨(R Z1391 u123 123),Z5548,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7131 u28 28),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3524⟩,⟨⟨(R u7 Z720 7),(R Z5209 u22 22),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u94 Z1635 94),Z5684,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u44 Z2472 44),Z7599,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4276,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1013 84),Z5345,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1834,Z6758,Z1834,Z1834⟩,(R u115 Z2862 115)⟩,⟨⟨(R u71 Z325 71),Z4561,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1222,Z5448,Z1222,Z1222⟩,⟨(R u71 Z2023 71),(R Z6899 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3339⟩,⟨⟨(R u12 Z547 12),Z4983,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1487,Z5587,Z1487,Z1487⟩,⟨(R u44 (R u12 Z2258 12) 44),Z7295,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,Z3593⟩,⟨⟨(R u12 Z770 12),(R Z5240 u22 22),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1695 65),Z5706,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u115 Z2548 115) 121),Z7675,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4356,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1067,Z5370,Z1067,Z1067⟩,⟨Z1879,Z6786,Z1879,Z1879⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u7 Z342 7),Z4684,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),Z5485,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2068,Z6986,Z2068,Z2068⟩,Z3386⟩,⟨⟨Z621,Z5008,Z621,Z621⟩,⟨Z1557,Z5625,Z1557,Z1557⟩,⟨(R (R Z2344 u110 110) u125 125),Z7417,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3644⟩,⟨⟨(R Z810 u76 76),(R Z5262 u22 22),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1739,Z5773,Z1739,Z1739⟩,⟨(R u115 Z2651 115),(R Z7785 u116 116),(R u115 Z2651 115),(R u115 Z2651 115)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4414 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),Z5400,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1925,(R Z6839 u28 28),Z1925,Z1925⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z415 65),(R Z4936 u22 22),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1338 u122 122),Z5515,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2115 121),(R Z7072 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3458⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5046,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1595,Z5656,Z1595,Z1595⟩,⟨Z2430,(R Z7491 u28 28),Z2430,Z2430⟩,Z3713⟩,⟨⟨Z884,(R Z5292 u22 22),Z884,Z884⟩,⟨Z1760,Z5840,Z1760,Z1760⟩,Z2719,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4200 u22 22),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,(R Z5302 u22 22),Z897,Z897⟩,⟨(R Z1787 u43 43),(R Z5852 u124 124),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4432,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5406 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1951,(R Z6847 u28 28),Z1951,Z1951⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z427 65),Z4941,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),Z5524,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7097 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3491⟩,⟨⟨(R u94 Z681 94),(R Z5056 u124 124),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1602,Z5662,Z1602,Z1602⟩,⟨Z2437,Z7572,Z2437,Z2437⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4248 u22 22) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u115 Z958 115),Z5329,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z1822,Z6728,Z1822,Z1822⟩,(R Z2850 u51 51)⟩,⟨⟨(R u7 Z312 7),(R Z4505 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5430,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u7 Z1996 7),Z6887,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z488 u76 76),(R Z4964 u124 124),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u84 Z1431 84),Z5566,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u107 Z2233 107),(R Z7192 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3551⟩,⟨⟨(R u71 Z736 71),(R Z5215 u22 22),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u94 Z1644 94),Z5690,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7621 u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4303,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5352,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1845,Z6766,Z1845,Z1845⟩,(R u115 Z2868 115)⟩,⟨⟨(R u71 Z330 71),Z4624,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1227 84),Z5457,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2047,Z6923,Z2047,Z2047⟩,Z3357⟩,⟨⟨(R u44 (R u12 Z555 12) 44),Z4990,(R u44 (R u12 Z555 12) 44),(R u44 (R u12 Z555 12) 44)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5595,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u44 (R Z2263 u43 43) 44),Z7314,(R u44 (R Z2263 u43 43) 44),(R u44 (R Z2263 u43 43) 44)⟩,Z3610⟩,⟨⟨(R u12 Z777 12),(R Z5248 u22 22),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1712,Z5725,Z1712,Z1712⟩,⟨Z2570,(R Z7734 u28 28),Z2570,Z2570⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4376,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1075,Z5378,Z1075,Z1075⟩,⟨Z1897,(R Z6808 u28 28),Z1897,Z1897⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u71 Z363 71),(R Z4724 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1288,(R Z5492 u124 124),Z1288,Z1288⟩,⟨Z2074,Z7044,Z2074,Z2074⟩,Z3428⟩,⟨⟨Z644,Z5017,Z644,Z644⟩,⟨Z1574,(R Z5636 u124 124),Z1574,Z1574⟩,⟨Z2403,Z7439,Z2403,Z2403⟩,Z3663⟩,⟨⟨(R u65 Z840 65),(R Z5269 u22 22),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,(R Z5784 u124 124),Z1746,Z1746⟩,⟨(R (R (R u115 Z2661 115) u116 116) u123 123),(R Z7835 u116 116),(R (R (R u115 Z2661 115) u116 116) u123 123),(R (R (R u115 Z2661 115) u116 116) u123 123)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4212 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z905 84),(R (R Z5312 u22 22) u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1791 u43 43) u51 51),(R Z5862 u124 124),(R (R Z1791 u43 43) u51 51),(R (R Z1791 u43 43) u51 51)⟩,Z2764⟩,⟨⟨(R Z270 u22 22),(R Z4462 u124 124),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u71 Z1161 71),Z5414,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6851,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u57 Z3031 57)⟩,⟨⟨Z436,Z4946,Z436,Z436⟩,⟨Z1372,Z5529,Z1372,Z1372⟩,⟨(R u44 Z2140 44),Z7112,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3503⟩,⟨⟨(R Z700 u110 110),(R Z5198 u22 22),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1606,Z5668,Z1606,Z1606⟩,⟨(R u107 Z2444 107),(R Z7589 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4262,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z999 84),Z5334,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u44 Z1826 44),Z6750,(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2854⟩,⟨⟨(R u7 Z317 7),Z4510,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1209 84),Z5436,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2012 71),(R Z6891 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3321⟩,⟨⟨(R Z492 u76 76),Z4969,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1464,Z5571,Z1464,Z1464⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z7232,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3570⟩,⟨⟨(R u71 Z745 71),(R Z5221 u22 22),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,Z5695,Z1659,Z1659⟩,⟨(R u57 Z2512 57),(R (R Z7650 u28 28) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4308 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1041,Z5357,Z1041,Z1041⟩,⟨(R (R Z1865 u108 108) u116 116),Z6770,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,Z2884⟩,⟨⟨Z334,(R Z4644 u124 124),Z334,Z334⟩,⟨(R u57 Z1242 57),Z5466,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2056,(R Z6936 u28 28),Z2056,Z2056⟩,Z3375⟩,⟨⟨(R u44 (R u12 Z564 12) 44),Z4995,(R u44 (R u12 Z564 12) 44),(R u44 (R u12 Z564 12) 44)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z5606 u124 124),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7347,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3616⟩,⟨⟨Z799,(R Z5254 u22 22),Z799,Z799⟩,⟨Z1726,Z5742,Z1726,Z1726⟩,⟨(R Z2585 u54 54),(R Z7758 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3860⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4396,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1114,Z5390,Z1114,Z1114⟩,⟨Z1905,(R Z6819 u28 28),Z1905,Z1905⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z367 71),(R Z4924 u22 22),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1317,Z5505,Z1317,Z1317⟩,⟨Z2078,(R Z7058 u28 28),Z2078,Z2078⟩,Z3446⟩,⟨⟨Z651,Z5029,Z651,Z651⟩,⟨Z1584,Z5642,Z1584,Z1584⟩,⟨Z2415,(R (R Z7451 u28 28) u116 116),Z2415,Z2415⟩,Z3677⟩,⟨⟨(R u65 Z849 65),(R (R Z5275 u22 22) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1752,(R Z5788 u124 124),Z1752,Z1752⟩,Z2677,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4227 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z938 u20 20),Z5317,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u115 Z1797 115),Z6233,(R u115 Z1797 115),(R u115 Z1797 115)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z294,Z4472,Z294,Z294⟩,⟨(R u71 Z1169 71),Z5419,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1981 7),Z6866,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3211⟩,⟨⟨(R u12 Z456 12),Z4952,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1384,Z5535,Z1384,Z1384⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z7128 u28 28),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3519⟩,⟨⟨(R u7 Z714 7),(R Z5205 u22 22),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5680,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u44 Z2459 44),(R Z7594 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4267,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1007 84),Z5340,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1830,Z6755,Z1830,Z1830⟩,(R u115 Z2858 115)⟩,⟨⟨(R u71 Z321 71),Z4543,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1219 84),Z5443,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2019 71),Z6895,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3331⟩,⟨⟨(R u107 Z535 107),Z4978,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u94 Z1475 94),(R Z5584 u124 124),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z7256 u28 28),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,Z3579⟩,⟨⟨(R u71 Z751 71),(R Z5235 u22 22),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),(R Z5703 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),Z7661,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4316,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1049,Z5362,Z1049,Z1049⟩,⟨(R (R Z1869 u108 108) u116 116),Z6781,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u7 Z338 7),Z4664,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1270 121),(R Z5471 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2062,(R Z6961 u28 28),Z2062,Z2062⟩,Z3382⟩,⟨⟨Z615,Z5001,Z615,Z615⟩,⟨(R u94 Z1547 94),Z5614,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2332,Z7383,Z2332,Z2332⟩,Z3633⟩,⟨⟨(R Z806 u76 76),(R Z5258 u22 22),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1735,Z5768,Z1735,Z1735⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7774 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3868⟩⟩,⟨⟨⟨Z194,Z4411,Z194,Z194⟩,⟨Z1129,Z5396,Z1129,Z1129⟩,⟨Z1921,Z6826,Z1921,Z1921⟩,(R u57 Z2947 57)⟩,⟨⟨Z387,(R Z4930 u22 22),Z387,Z387⟩,⟨(R u94 Z1325 94),Z5511,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2083,Z7069,Z2083,Z2083⟩,Z3452⟩,⟨⟨Z657,Z5041,Z657,Z657⟩,⟨Z1589,(R Z5652 u124 124),Z1589,Z1589⟩,⟨(R Z2426 u43 43),(R Z7481 u116 116),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3694⟩,⟨⟨(R u65 Z856 65),(R Z5289 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1757,(R Z5826 u124 124),Z1757,Z1757⟩,(R (R Z2689 u20 20) u51 51),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4241 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u115 (R u84 Z947 84) 115),Z5324,(R u115 (R u84 Z947 84) 115),(R u115 (R u84 Z947 84) 115)⟩,⟨Z1818,Z6714,Z1818,Z1818⟩,Z2828⟩,⟨⟨Z298,Z4486,Z298,Z298⟩,⟨(R u71 Z1175 71),Z5424,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1990 7),(R Z6876 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z484,Z4956,Z484,Z484⟩,⟨(R Z1392 u123 123),(R Z5549 u124 124),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z7132 u28 28),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3545⟩,⟨⟨(R u7 Z722 7),(R Z5210 u22 22),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,(R Z5685 u124 124),Z1637,Z1637⟩,⟨(R (R Z2478 u46 46) u64 64),Z7606,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4284,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1017 84),Z5346,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u44 Z1835 44),Z6761,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u115 Z2863 115)⟩,⟨⟨(R u71 Z326 71),Z4568,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1223,Z5450,Z1223,Z1223⟩,⟨Z2030,Z6900,Z2030,Z2030⟩,Z3341⟩,⟨⟨(R u12 Z548 12),Z4984,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1490,Z5588,Z1490,Z1490⟩,⟨(R u44 Z2259 44),(R Z7297 u28 28),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3595⟩,⟨⟨(R u12 Z771 12),(R Z5244 u22 22),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1698 65),(R Z5707 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2550 121),(R Z7676 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4358,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1070,Z5372,Z1070,Z1070⟩,⟨Z1885,Z6787,Z1885,Z1885⟩,Z2914⟩,⟨⟨(R u7 Z343 7),(R Z4688 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),(R Z5486 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2069,(R Z6992 u28 28),Z2069,Z2069⟩,Z3388⟩,⟨⟨Z625,Z5009,Z625,Z625⟩,⟨Z1560,Z5629,Z1560,Z1560⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7424 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3645⟩,⟨⟨Z811,(R Z5264 u22 22),Z811,Z811⟩,⟨Z1740,Z5775,Z1740,Z1740⟩,⟨(R u115 Z2652 115),(R Z7789 u116 116),(R u115 Z2652 115),(R u115 Z2652 115)⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4416 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5401 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1928,(R Z6841 u28 28),Z1928,Z1928⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z418 65),Z4937,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,Z5518,Z1341,Z1341⟩,⟨(R u121 Z2117 121),Z7073,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3469⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5051,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1597,Z5657,Z1597,Z1597⟩,⟨(R u107 Z2432 107),Z7495,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3725⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R (R Z5296 u22 22) u124 124),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1761,Z5842,Z1761,Z1761⟩,Z2735,Z4112⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27060 ok27060)
