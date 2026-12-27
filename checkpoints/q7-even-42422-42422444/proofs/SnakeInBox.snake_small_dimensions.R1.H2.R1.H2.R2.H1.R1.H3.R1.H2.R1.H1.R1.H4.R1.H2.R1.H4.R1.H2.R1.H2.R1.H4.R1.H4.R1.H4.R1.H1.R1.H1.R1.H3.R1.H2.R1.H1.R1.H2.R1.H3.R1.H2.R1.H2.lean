import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s31024 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125355869536280) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 1026943874570649684) (lf 12013838499) (lf 12013838499)) (node (lf 125907571876035) (lf 134703328313412) (lf 125907571876035) (lf 125907571876035)) (lf 909361)) (node (node (lf 1400971) (lf 864793394579767354) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 137997836664840) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 828755801064947750) (lf 6375989323) (lf 6375989323)) (lf 1720444884563640382)) (node (node (lf 1466515) (lf 105565330604086) (lf 1466515) (lf 1466515)) (node (lf 12550856883) (lf 1130525562596212762) (lf 12550856883) (lf 12550856883)) (lf 8120868889) (lf 3178801)) (node (node (lf 10805797005) (lf 123158187999296) (lf 10805797005) (lf 10805797005)) (node (lf 1581245) (lf 1130534359494672422) (lf 1581245) (lf 1581245)) (lf 141302345490593) (lf 3416479))) (node (node (node (lf 1335435) (lf 112163609051160) (lf 1335435) (lf 1335435)) (node (lf 12148121765) (lf 1035953272982913110) (lf 12148121765) (lf 12148121765)) (node (lf 8412634141899923931268) (lf 134706147213382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2023603)) (node (node (lf 139275) (lf 1671340) (lf 139275) (lf 139275)) (node (lf 103915460059277) (lf 1130494775330652172) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085573321) (lf 1071957878195994672) (lf 123709085573321) (lf 123709085573321)) (lf 3449251)) (node (node (lf 117108257235077) (lf 119858981978166) (lf 117108257235077) (lf 117108257235077)) (node (lf 1396180759832092722) (lf 137999447277600) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 9224371956933029675210) (lf 3408193)) (node (node (lf 990895282853150860) (lf 1117009269243183188) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 106115691372703) (lf 1130531061228175402) (lf 106115691372703) (lf 106115691372703)) (lf 125909316706469) (lf 112162266767412))) (node (node (node (lf 4630814725) (lf 8486457120597125791768) (lf 4630814725) (lf 4630814725)) (node (lf 12282290339) (lf 15302656096) (lf 12282290339) (lf 12282290339)) (node (lf 114362699776136) (lf 1130534363252768862) (lf 114362699776136) (lf 114362699776136)) (lf 8523800663)) (node (node (lf 1695903) (lf 1117015864433901664) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 1103509461450686476) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 1044939574134489150) (lf 14295916691) (lf 14295916691)) (lf 3244303)) (node (node (lf 117659959279762) (lf 9150449853951027707962) (lf 117659959279762) (lf 117659959279762)) (node (lf 12416639129) (lf 1103486373316771876) (lf 12416639129) (lf 12416639129)) (lf 69825498701915) (lf 3195211)) (node (node (lf 1826975) (lf 15302459518) (lf 1826975) (lf 1826975)) (node (lf 141300197744825) (lf 1130525564072607792) (lf 141300197744825) (lf 141300197744825)) (lf 1071984270166999206) (lf 1116994971498381370))) (node (node (node (lf 9739988966106397196292) (lf 9150593950447406153752) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589989) (lf 1130488177992351752) (lf 12416589989) (lf 12416589989)) (node (lf 981896882577490058) (lf 1071957875780075532) (lf 981896882577490058) (lf 981896882577490058)) (lf 1121531563521933496)) (node (node (lf 11879456909) (lf 13691682868) (lf 11879456909) (lf 11879456909)) (node (lf 1369129474381430800) (lf 1130525562193559572) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 1098999269653250196) (lf 3277089)) (node (node (lf 1269787) (lf 1035930177333149754) (lf 1269787) (lf 1269787)) (node (lf 1414162721943142426) (lf 134702523793446) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 122610245099679) (lf 3277151)) (node (node (lf 10805780625) (lf 125359359623264) (lf 10805780625) (lf 10805780625)) (node (lf 5033730115) (lf 134705745166440) (lf 5033730115) (lf 5033730115)) (lf 1117020816129425608) (lf 1671307)))) (node (node (node (node (lf 155655) (lf 6863008534118911098904) (lf 155655) (lf 155655)) (node (lf 15235080355) (lf 15302557780) (lf 15235080355) (lf 15235080355)) (node (lf 117111747322053) (lf 1130525565414785092) (lf 117111747322053) (lf 117111747322053)) (lf 860209)) (node (node (lf 1206973497100812292) (lf 102266125140026) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1342104577880973322) (lf 1130517864806744072) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 7449862223) (lf 101166210400294) (lf 7449862223) (lf 7449862223)) (lf 17249018049)) (node (node (lf 1220629) (lf 125357748830262) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 1130493677161185312) (lf 12550824083) (lf 12550824083)) (lf 1549304248285167640) (lf 3309873)) (node (node (lf 10805747853) (lf 1117018064799334464) (lf 10805747853) (lf 10805747853)) (node (lf 1564735) (lf 138001058709546) (lf 1564735) (lf 1564735)) (lf 1013431976714698912) (lf 3441023))) (node (node (node (lf 1597603) (lf 1008916277895102488) (lf 1597603) (lf 1597603)) (node (lf 15369412773) (lf 9150621006130030886998) (lf 15369412773) (lf 15369412773)) (node (lf 56630687883331) (lf 1130525565817438282) (lf 56630687883331) (lf 56630687883331)) (lf 1859795)) (node (node (lf 385055) (lf 14228488276) (lf 385055) (lf 385055)) (node (lf 846773498580123788) (lf 134702523580428) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 123709085524113) (lf 1071961177267748926) (lf 123709085524113) (lf 123709085524113)) (lf 3227913)) (node (node (lf 7822230218758660702340) (lf 1008906380545622070) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819308727) (lf 1130517866417356832) (lf 12819308727) (lf 12819308727)) (lf 15101305051) (lf 3547567)) (node (node (lf 6375612447) (lf 14362935382) (lf 6375612447) (lf 6375612447)) (node (lf 864796144299262110) (lf 138001058758704) (lf 864796144299262110) (lf 864796144299262110)) (lf 9003056068993060733092) (lf 109963377729590))) (node (node (node (lf 13221568645) (lf 8043744270026546003992) (lf 13221568645) (lf 13221568645)) (node (lf 15503646887) (lf 15436906598) (lf 15503646887) (lf 15503646887)) (node (lf 1044949476249731208) (lf 7674566185375712411656) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16712130775)) (node (node (lf 1140957193) (lf 136354744074360) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 1103469879568367636) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 1071984262045827142) (lf 14698569923) (lf 14698569923)) (lf 3178773)) (node (node (lf 1677893641) (lf 125357748863034) (lf 1677893641) (lf 1677893641)) (node (lf 106115288703129) (lf 137999715713060) (lf 106115288703129) (lf 106115288703129)) (lf 69825364451407) (lf 3211601)) (node (node (lf 53330676293657) (lf 1638526) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557105825) (lf 1130534360165761072) (lf 106115557105825) (lf 106115557105825)) (lf 1908841) (lf 112163072073792))) (node (node (node (lf 10268778629) (lf 1117018062114979864) (lf 10268778629) (lf 10268778629)) (node (lf 15637880997) (lf 1130493675550572552) (lf 15637880997) (lf 15637880997)) (node (lf 112713566560397) (lf 828753601236353050) (lf 112713566560397) (lf 112713566560397)) (lf 2105595)) (node (node (lf 14026940553) (lf 1035953270701211700) (lf 14026940553) (lf 14026940553)) (node (lf 12953460909) (lf 1130534358286712852) (lf 12953460909) (lf 12953460909)) (lf 7986667591) (lf 3309861)) (node (node (lf 10404368998033136959498) (lf 125357748912192) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 102816351084699) (lf 1103489671985922086) (lf 102816351084699) (lf 102816351084699)) (lf 1008928926708908190) (lf 3514795)) (node (node (lf 15100813457) (lf 126459139686502) (lf 15100813457) (lf 15100813457)) (node (lf 14161584323) (lf 1103489673596534846) (lf 14161584323) (lf 14161584323)) (lf 8523735119) (lf 14630871130)))) (node (node (node (node (lf 548883) (lf 7084387477402337886232) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 136353669906516) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 134703730999366) (lf 117111478853765) (lf 117111478853765)) (lf 2023669)) (node (node (lf 11611021453) (lf 1116998272247857216) (lf 11611021453) (lf 11611021453)) (node (lf 6862972516324592599178) (lf 1130531058946473992) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972619) (lf 1044936279760633894) (lf 14966972619) (lf 14966972619)) (lf 3187075)) (node (node (lf 10268876947) (lf 13691699254) (lf 10268876947) (lf 10268876947)) (node (lf 101716973625493) (lf 1103478676466827296) (lf 101716973625493) (lf 101716973625493)) (lf 1558297154224275530) (lf 3408183)) (node (node (lf 14832377997) (lf 117661436018774) (lf 14832377997) (lf 14832377997)) (node (lf 69823350956087) (lf 134701583482922) (lf 69823350956087) (lf 69823350956087)) (lf 1153045214430625952) (lf 1008889888743620632))) (node (node (node (lf 1409359877) (lf 954875281389813784) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 9150593986731289870426) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504384708614) (lf 1130534361910591562) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 2040053)) (node (node (lf 1187979) (lf 1035945573582946390) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 1130511268005314572) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322190992) (lf 127555697705030) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3178765)) (node (node (lf 14429708441) (lf 126456051843126) (lf 14429708441) (lf 14429708441)) (node (lf 16577454263) (lf 1130534359092019232) (lf 16577454263) (lf 16577454263)) (lf 15101305045) (lf 3342661)) (node (node (lf 10805829787) (lf 119860190232666) (lf 10805829787) (lf 10805829787)) (node (lf 35738356162593) (lf 1130511270421233712) (lf 35738356162593) (lf 35738356162593)) (lf 57731273482279) (lf 12214255627))) (node (node (node (lf 11074183301) (lf 117657945423896) (lf 11074183301) (lf 11074183301)) (node (lf 11208532105) (lf 1867902) (lf 11208532105) (lf 11208532105)) (node (lf 12175256455500754599946) (lf 1044936277747367944) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16577650871)) (node (node (lf 2214731785) (lf 1409150) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 1130500273425743892) (lf 16040452267) (lf 16040452267)) (lf 5704933397) (lf 3162395)) (node (node (lf 12416393365) (lf 8265123232001670463546) (lf 12416393365) (lf 12416393365)) (node (lf 12953526425) (lf 1103503965503078436) (lf 12953526425) (lf 12953526425)) (lf 105785658228184424664121374) (lf 3178841)) (node (node (lf 10625756967207516225552) (lf 14228750420) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7121298999747529801888) (lf 16443179078) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 15638257893) (lf 1008911878976176192))) (node (node (node (lf 13490135177) (lf 10201579544) (lf 13490135177) (lf 13490135177)) (node (lf 15637815433) (lf 1103478674856214536) (lf 15637815433) (lf 15637815433)) (node (lf 990904631520952460) (lf 909828290536620064) (lf 990904631520952460) (lf 990904631520952460)) (lf 2105565)) (node (node (lf 7674638256168252833928) (lf 7822257256844736544822) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 864788446912544912) (lf 1103478676064174106) (lf 864788446912544912) (lf 864788446912544912)) (lf 6510272597) (lf 3309863)) (node (node (lf 12550660251) (lf 13691781184) (lf 12550660251) (lf 12550660251)) (node (lf 9224218816401005428890) (lf 1130514568285077542) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 6510338129) (lf 3252619)) (node (node (lf 123708011454609) (lf 15436709990) (lf 123708011454609) (lf 123708011454609)) (node (lf 1017928978064244931) (lf 1103492972131467326) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 16040902862) (lf 15436177510)))) (node (node (node (node (lf 1204357) (lf 8043645190834743672856) (lf 1204357) (lf 1204357)) (node (lf 12148056227) (lf 1026943874704867414) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311429) (lf 134705073340486) (lf 125907840311429) (lf 125907840311429)) (lf 2007219)) (node (node (lf 13758472325) (lf 1638572) (lf 13758472325) (lf 13758472325)) (node (lf 837765199679471754) (lf 1103469879031496716) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1712209) (lf 8781505954281794551846) (lf 1712209) (lf 1712209)) (lf 3252619)) (node (node (lf 14295408787) (lf 954863185017077814) (lf 14295408787) (lf 14295408787)) (node (lf 9002857884217955877012) (lf 1130507970812559392) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 122610245066955) (lf 3211583)) (node (node (lf 990879889287708812) (lf 963886881912307796) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 106115691405495) (lf 1130517867088445482) (lf 106115691405495) (lf 106115691405495)) (lf 15504007363) (lf 1409035))) (node (node (node (lf 2483134469) (lf 1117004867975446552) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 1035947769519194202) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455598217) (lf 1130534362313244752) (lf 114912455598217) (lf 114912455598217)) (lf 8523817079)) (node (node (lf 1302667) (lf 125358956707930) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 1130514566540247052) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 1071971072872398928) (lf 6107619411) (lf 6107619411)) (lf 3293453)) (node (node (lf 100066162573458) (lf 7822284280641524072506) (lf 100066162573458) (lf 100066162573458)) (node (lf 101717107974297) (lf 1130496975964553252) (lf 101717107974297) (lf 101717107974297)) (lf 1810645) (lf 3260743)) (node (node (lf 1302683) (lf 123158725116000) (lf 1302683) (lf 1302683)) (node (lf 106115691421873) (lf 1130514568956166192) (lf 106115691421873) (lf 106115691421873)) (lf 65428391780423) (lf 1008908580441292858))) (node (node (node (lf 73735) (lf 1026940572009185304) (lf 73735) (lf 73735)) (node (lf 15637815463) (lf 16644030584) (lf 15637815463) (lf 15637815463)) (node (lf 120410416439491) (lf 828753600296828940) (lf 120410416439491) (lf 120410416439491)) (lf 141303956185273)) (node (node (lf 5436088337) (lf 125357748813876) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715651750) (lf 134700107087892) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1098999269653364932) (lf 3293467)) (node (node (lf 88520954912905) (lf 981886981804605498) (lf 88520954912905) (lf 88520954912905)) (node (lf 1531963) (lf 1130534359360454692) (lf 1531963) (lf 1531963)) (lf 123710025195679) (lf 3359067)) (node (node (lf 12953329823) (lf 1035945575730430038) (lf 12953329823) (lf 12953329823)) (node (lf 9445602264933327044768) (lf 134704134553680) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 136904835899593) (lf 123158724870155))) (node (node (node (lf 352267) (lf 109963377999926) (lf 352267) (lf 352267)) (node (lf 1044931881714614408) (lf 1103486371437723656) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5436465223) (lf 828753601907441700) (lf 5436465223) (lf 5436465223)) (lf 1810621)) (node (node (lf 10403094675) (lf 9150422830154240180278) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 1130511268944838682) (lf 12282405043) (lf 12282405043)) (lf 6510272537) (lf 3244331)) (node (node (lf 14698373275) (lf 8265123235300205346880) (lf 14698373275) (lf 14698373275)) (node (lf 12685107373) (lf 1130525563401519142) (lf 12685107373) (lf 12685107373)) (lf 1585320401457250336) (lf 3449251)) (node (node (lf 2885984291) (lf 1026938377012428884) (lf 2885984291) (lf 2885984291)) (node (lf 1459212463387459588) (lf 1130525565012131902) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 131407076245678) (lf 109962706747416))))) (node (node (node (node (node (lf 155653) (lf 11543969816) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 123159530176596) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289283) (lf 138001863196740) (lf 117111747289283) (lf 117111747289283)) (lf 7449944145)) (node (node (lf 1663115) (lf 112162669690938) (lf 1663115) (lf 1663115)) (node (lf 32438747488291) (lf 1103492968507588616) (lf 32438747488291) (lf 32438747488291)) (node (lf 7449731147) (lf 828759099599880230) (lf 7449731147) (lf 7449731147)) (lf 1720444884563509310)) (node (node (lf 1728659) (lf 9150449851752004452406) (lf 1728659) (lf 1728659)) (node (lf 12282388643) (lf 1130531060154433562) (lf 12282388643) (lf 12282388643)) (lf 8120967193) (lf 3211569)) (node (node (lf 14832378011) (lf 1008911878103760960) (lf 14832378011) (lf 14832378011)) (node (lf 12685058221) (lf 1103478677137915946) (lf 12685058221) (lf 12685058221)) (lf 123709890896033) (lf 3359103))) (node (node (node (lf 1597579) (lf 954873082366558232) (lf 1597579) (lf 1597579)) (node (lf 11611185285) (lf 15302574166) (lf 11611185285) (lf 11611185285)) (node (lf 8412670170696942895236) (lf 138004682096710) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2056419)) (node (node (lf 253969) (lf 13691617406) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 1130496974353940492) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556937) (lf 104465953243198) (lf 123709085556937) (lf 123709085556937)) (lf 3383707)) (node (node (lf 12147925125) (lf 981884782781349942) (lf 12147925125) (lf 12147925125)) (node (lf 1396180759362289702) (lf 1103492970118201376) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 9224371956933029675162) (lf 3440961)) (node (node (lf 1302559) (lf 981902379933450326) (lf 1302559) (lf 1302559)) (node (lf 7084410014100092207262) (lf 1103512761998884906) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 128108474179749) (lf 954862086377865268))) (node (node (node (lf 9463472261) (lf 116558433779736) (lf 9463472261) (lf 9463472261)) (node (lf 15503515811) (lf 1117018066946818144) (lf 15503515811) (lf 15503515811)) (node (lf 1044949476249731208) (lf 1103512766159634536) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 8523800631)) (node (node (lf 1695919) (lf 123156846067808) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 1103512759985618956) (lf 7449600047) (lf 7449600047)) (node (lf 14698602707) (lf 1071961172301365310) (lf 14698602707) (lf 14698602707)) (lf 3260687)) (node (node (lf 1253401) (lf 954873084648259642) (lf 1253401) (lf 1253401)) (node (lf 16711622839) (lf 1130507971080994852) (lf 16711622839) (lf 16711622839)) (lf 69825498701911) (lf 3293515)) (node (node (lf 14966841503) (lf 15436677222) (lf 14966841503) (lf 14966841503)) (node (lf 106115691323553) (lf 1103509463866605616) (lf 106115691323553) (lf 106115691323553)) (lf 1108013067185963174) (lf 102263910547514))) (node (node (node (lf 1188959098322862084) (lf 1008889887871205400) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879620745) (lf 1103469878763061256) (lf 11879620745) (lf 11879620745)) (node (lf 981897982089117834) (lf 8781695091172493295628) (lf 981897982089117834) (lf 981897982089117834)) (lf 1153058410180968632)) (node (node (lf 14026940557) (lf 9150548929844295155764) (lf 14026940557) (lf 14026940557)) (node (lf 11879702701) (lf 1103509461987557396) (lf 11879702701) (lf 11879702701)) (lf 1761367) (lf 3326241)) (node (node (lf 50031738740763) (lf 12483280954) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276715) (lf 138001058676774) (lf 105015911276715) (lf 105015911276715)) (lf 1008928926708973774) (lf 3293535)) (node (node (lf 12953329817) (lf 15034056800) (lf 12953329817) (lf 12953329817)) (node (lf 5033746499) (lf 138004280049768) (lf 5033746499) (lf 5033746499)) (lf 1957999) (lf 136353133191288)))) (node (node (node (node (lf 155659) (lf 7084369463003828371480) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 1117018066141511764) (lf 12013887651) (lf 12013887651)) (node (lf 125907840344261) (lf 1103509465208782916) (lf 125907840344261) (lf 125907840344261)) (lf 663601)) (node (node (lf 1206973497100812292) (lf 109964049088576) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 10994520702000933650442) (lf 1103503963624030216) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027448523) (lf 909828290939273254) (lf 14027448523) (lf 14027448523)) (lf 17248821441)) (node (node (lf 46732801155093) (lf 13423263798) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 1103473178908606496) (lf 1482805) (lf 1482805)) (lf 1549304248956272664) (lf 3375413)) (node (node (lf 12684894357) (lf 126456722931776) (lf 12684894357) (lf 12684894357)) (node (lf 35738356244535) (lf 1130507971483648042) (lf 35738356244535) (lf 35738356244535)) (lf 1153045214564941984) (lf 3539327))) (node (node (node (lf 873787397950750852) (lf 125357748584472) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 15369281669) (lf 136353804124246) (lf 15369281669) (lf 15369281669)) (node (lf 56630687948871) (lf 1103509465611436106) (lf 56630687948871) (lf 56630687948871)) (lf 1859763)) (node (node (lf 647199) (lf 1117009267364134996) (lf 647199) (lf 647199)) (node (lf 846771849111306380) (lf 1103486371706159116) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1008921229322191048) (lf 1044942878038360132) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3260681)) (node (node (lf 12282175635) (lf 1035953270835429430) (lf 12282175635) (lf 12282175635)) (node (lf 12416639143) (lf 1130525562998865952) (lf 12416639143) (lf 12416639143)) (lf 14832853205) (lf 3178821)) (node (node (lf 4228112411) (lf 1117010368754810966) (lf 4228112411) (lf 4228112411)) (node (lf 864796144030826654) (lf 1103486374122078256) (lf 864796144030826654) (lf 864796144030826654)) (lf 1099004218327990436) (lf 112162400985142))) (node (node (node (lf 10000375941) (lf 8265105198911463276568) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981531652258) (lf 1117019166726881382) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663051) (lf 828753600028393480) (lf 1663051) (lf 1663051)) (lf 16712130743)) (node (node (lf 2214731789) (lf 15302230142) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 1103472078591655956) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 8781695128555888640080) (lf 14698569875) (lf 14698569875)) (lf 3195157)) (node (node (lf 2214797321) (lf 13691732026) (lf 2214797321) (lf 2214797321)) (node (lf 136902151184565) (lf 1103492970386636836) (lf 136902151184565) (lf 136902151184565)) (lf 69825364451359) (lf 3244369)) (node (node (lf 10625612834976808763408) (lf 963886882180743252) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115288670369) (lf 134702926594110) (lf 106115288670369) (lf 106115288670369)) (lf 8121032807) (lf 954868683447631936))) (node (node (node (lf 13490004101) (lf 125354527146008) (lf 13490004101) (lf 13490004101)) (node (lf 15637717129) (lf 1103473177297993736) (lf 15637717129) (lf 15637717129)) (node (lf 114912724033677) (lf 828753601639006240) (lf 114912724033677) (lf 114912724033677)) (lf 2056413)) (node (node (lf 11879587985) (lf 15302295604) (lf 11879587985) (lf 11879587985)) (node (lf 11879686289) (lf 1130491477735243802) (lf 11879686289) (lf 11879686289)) (lf 14967038163) (lf 3162407)) (node (node (lf 10404369013426501148682) (lf 13423345728) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 9224227824150620029098) (lf 134701315047462) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1008928926440472734) (lf 3285391)) (node (node (lf 15101075617) (lf 1867980) (lf 15101075617) (lf 15101075617)) (node (lf 15235326147) (lf 1130511271360757822) (lf 15235326147) (lf 15235326147)) (lf 8523735087) (lf 119856096591962)))) (node (node (node (node (lf 548899) (lf 8043618169236979400728) (lf 548899) (lf 548899)) (node (lf 160531180961796) (lf 14228111444) (lf 160531180961796) (lf 160531180961796)) (node (lf 125907571875973) (lf 138002265882694) (lf 125907571875973) (lf 125907571875973)) (lf 2056437)) (node (node (lf 13758505101) (lf 13691846828) (lf 13758505101) (lf 13758505101)) (node (lf 783720904639398026) (lf 1103512759717183496) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 1071957877524906022) (lf 16040714443) (lf 16040714443)) (lf 3195139)) (node (node (lf 99516071190675) (lf 1026937275487518774) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 1130500274231050272) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1558297154224275482) (lf 3424567)) (node (node (lf 12684796045) (lf 15302492360) (lf 12684796045) (lf 12684796045)) (node (lf 69823216705591) (lf 138000118366250) (lf 69823216705591) (lf 69823216705591)) (lf 15504023779) (lf 10201686040))) (node (node (node (lf 2483101701) (lf 963882480644571160) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 1008926171754922074) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504854511622) (lf 1130525566220091472) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 2007269)) (node (node (lf 1302673) (lf 14362706006) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 134699570216972) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322158224) (lf 130854232637510) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3195149)) (node (node (lf 14429905049) (lf 1035927978309894198) (lf 14429905049) (lf 14429905049)) (node (lf 9076653869361651925158) (lf 1103473179177041956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101305037) (lf 3162439)) (node (node (lf 1319071) (lf 125359359590496) (lf 1319071) (lf 1319071)) (node (lf 175926223028272) (lf 134701986136112) (lf 175926223028272) (lf 175926223028272)) (lf 61029942616135) (lf 864793392365174842))) (node (node (node (lf 13221666949) (lf 9150548914451132366872) (lf 13221666949) (lf 13221666949)) (node (lf 15637733541) (lf 136354743697528) (lf 15637733541) (lf 15637733541)) (node (lf 113813212455107) (lf 1071957875511640072) (lf 113813212455107) (lf 113813212455107)) (lf 1117028512710705334)) (node (node (lf 3288473609) (lf 8486322028001467220020) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 134702523645972) (lf 12819226791) (lf 12819226791)) (lf 5704818709) (lf 3195163)) (node (node (lf 10805780617) (lf 1026940574290886714) (lf 10805780617) (lf 10805780617)) (node (lf 16711688377) (lf 1130525563267301412) (lf 16711688377) (lf 16711688377)) (lf 105785658223678075989245982) (lf 3227993)) (node (node (lf 87046201075363972919787536) (lf 1117009269511618644) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9445602264933595545776) (lf 16845832262) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 136904835915977) (lf 12885426187))) (node (node (node (lf 900803498022609028) (lf 109963243782196) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 15637880969) (lf 1130500272620437512) (lf 15637880969) (lf 15637880969)) (node (lf 990906280989720716) (lf 936849888300892192) (lf 990906280989720716) (lf 990906280989720716)) (lf 2105533)) (node (node (lf 1204243) (lf 8043618185729653817398) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 1130500273828397082) (lf 3691421747) (lf 3691421747)) (lf 8120885333) (lf 3326247)) (node (node (lf 14698143899) (lf 116561118134336) (lf 14698143899) (lf 14698143899)) (node (lf 9224227823600260169882) (lf 1103496269055787046) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 6510338081) (lf 3375481)) (node (node (lf 8265006124671624741008) (lf 16644669560) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1613893) (lf 1130514569895690302) (lf 1613893) (lf 1613893)) (lf 16040902830) (lf 16644137080)))) (node (node (node (node (lf 1335429) (lf 1026926278357811224) (lf 1335429) (lf 1335429)) (node (lf 15369281699) (lf 8486511197877514797142) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182341) (lf 138003608223814) (lf 125908377182341) (lf 125908377182341)) (lf 2056439)) (node (node (lf 112711552835717) (lf 136352865026168) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 1130491476795719692) (lf 97318390292645) (lf 97318390292645)) (node (lf 1513262256791076880) (lf 1044936280029069354) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 3285391)) (node (node (lf 10268876933) (lf 8265105215404137693238) (lf 10268876933) (lf 10268876933)) (node (lf 9002857885867424645268) (lf 1103489671583268896) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 122610245066907) (lf 3277119)) (node (node (lf 990895282853200020) (lf 1008922878186094676) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 106115691405487) (lf 1103503965905731626) (lf 106115691405487) (lf 106115691405487)) (lf 15504007331) (lf 1409163))) (node (node (node (lf 4630618117) (lf 7896161310237346398232) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 14630764634) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595131529) (lf 1103509466953613406) (lf 128106595131529) (lf 128106595131529)) (lf 8121147495)) (node (node (lf 1433739) (lf 14631141466) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 1103496267310956556) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 1044957171689521246) (lf 14430150867) (lf 14430150867)) (lf 3326221)) (node (node (lf 117658348617874) (lf 8043645209526441345082) (lf 117658348617874) (lf 117658348617874)) (node (lf 12953526455) (lf 1103478676735262756) (lf 12953526455) (lf 12953526455)) (lf 1810637) (lf 3293511)) (node (node (lf 12819095707) (lf 126459139653734) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421857) (lf 1103496269726875696) (lf 106115691421857) (lf 106115691421857)) (lf 61029808136231) (lf 12482723847))) (node (node (node (lf 319495) (lf 981868290106933272) (lf 319495) (lf 319495)) (node (lf 12416508041) (lf 1103458883646619656) (lf 12416508041) (lf 12416508041)) (node (lf 8043708269824413548682) (lf 101164465569804) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1153058410315284712)) (node (node (lf 5436219409) (lf 13423247412) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 1130514567077117972) (lf 1450033) (lf 1450033)) (lf 1098999269653364884) (lf 3178785)) (node (node (lf 101715631349909) (lf 1008908579568877626) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638576050203) (lf 1130496976098770982) (lf 34638576050203) (lf 34638576050203)) (lf 123710025162959) (lf 3391835)) (node (node (lf 15100813471) (lf 14362968150) (lf 15100813471) (lf 15100813471)) (node (lf 9445602263833815416992) (lf 138002669437008) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16712016101) (lf 123158725222496))) (node (node (node (lf 614411) (lf 954863188104085558) (lf 614411) (lf 614411)) (node (lf 1044936279761125512) (lf 1130507969201946632) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 6376005711) (lf 101166076182564) (lf 6376005711) (lf 6376005711)) (lf 1153058959936684220)) (node (node (lf 12013707411) (lf 7822284278442500816950) (lf 12013707411) (lf 12013707411)) (node (lf 12550840499) (lf 137999044624410) (lf 12550840499) (lf 12550840499)) (lf 8120885273) (lf 3260715)) (node (node (lf 120409073868947) (lf 119859653066816) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548475) (lf 1103509463195516966) (lf 1548475) (lf 1548475)) (lf 123710025212113) (lf 3539321)) (node (node (lf 2886000675) (lf 8486466160781729382484) (lf 2886000675) (lf 2886000675)) (node (lf 178126521409540) (lf 1103509464806129726) (lf 178126521409540) (lf 178126521409540)) (lf 131407076245678) (lf 954857689203769368))))) (node (node (node (node (node (lf 286725) (lf 1116987275789402136) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 9150593983432754987092) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 1103492972534120516) (lf 125907840311491) (lf 125907840311491)) (lf 7449944113)) (node (node (lf 1155085) (lf 981886984891613242) (lf 1155085) (lf 1155085)) (node (lf 10994520702000933650442) (lf 1130514566271811592) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6375989319) (lf 855785095410728998) (lf 6375989319) (lf 6375989319)) (lf 1720444884026638398)) (node (node (lf 12013756563) (lf 112163609296950) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 1130534358689366042) (lf 12282388627) (lf 12282388627)) (lf 1549304248956272724) (lf 3244337)) (node (node (lf 10403094669) (lf 1035953271506518080) (lf 10403094669) (lf 10403094669)) (node (lf 1548469) (lf 1130500274902138922) (lf 1548469) (lf 1548469)) (lf 141302345375905) (lf 3383707))) (node (node (node (lf 1335443) (lf 963880281621315608) (lf 1335443) (lf 1335443)) (node (lf 15369347237) (lf 1117018066275729494) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172895966150788) (lf 1103496271471706186) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2056403)) (node (node (lf 385041) (lf 963886880033259604) (lf 385041) (lf 385041)) (node (lf 846773498580123812) (lf 1103478675124649996) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912724066449) (lf 936853188446388286) (lf 114912724066449) (lf 114912724066449)) (lf 3178761)) (node (node (lf 14295408773) (lf 1026943872557383734) (lf 14295408773) (lf 14295408773)) (node (lf 12416639155) (lf 1130514567882424352) (lf 12416639155) (lf 12416639155)) (lf 9224371956933029609626) (lf 3506497)) (node (node (lf 2214846491) (lf 1008923977697722454) (lf 2214846491) (lf 2214846491)) (node (lf 864796144299327662) (lf 1130534359763107882) (lf 864796144299327662) (lf 864796144299327662)) (lf 1099005867797004484) (lf 1008905281906409524))) (node (node (node (lf 10000343173) (lf 9150539907251877609496) (lf 10000343173) (lf 10000343173)) (node (lf 12282355879) (lf 125359358984288) (lf 12282355879) (lf 12282355879)) (node (lf 127556839309448) (lf 1130534363923857512) (lf 127556839309448) (lf 127556839309448)) (lf 7986667575)) (node (node (lf 927837191354318986) (lf 126459139424358) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11879702699) (lf 1130534357749841932) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 8781695118660283990078) (lf 14430134467) (lf 14430134467)) (lf 3293455)) (node (node (lf 18143619751945) (lf 981894682412531770) (lf 18143619751945) (lf 18143619751945)) (node (lf 136901614297241) (lf 1103489671851704356) (lf 136901614297241) (lf 136901614297241)) (lf 69825498701903) (lf 3342667)) (node (node (lf 1318945) (lf 126457259999334) (lf 1318945) (lf 1318945)) (node (lf 141300197744817) (lf 1130531061630828592) (lf 141300197744817) (lf 141300197744817)) (lf 1108016365787996326) (lf 109964048203783))) (node (node (node (lf 1188963496369373188) (lf 1035953268822163480) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15637815461) (lf 1130491476527284232) (lf 15637815461) (lf 15637815461)) (node (lf 114912724082885) (lf 828753600833699860) (lf 114912724082885) (lf 114912724082885)) (lf 2056411)) (node (node (lf 10805715081) (lf 9150566944242804670516) (lf 10805715081) (lf 10805715081)) (node (lf 106114751783085) (lf 1130531059751780372) (lf 106114751783085) (lf 106114751783085)) (lf 5839151175) (lf 3195173)) (node (node (lf 50031738707987) (lf 1116994970625966138) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911276699) (lf 1103486373450989606) (lf 105015911276699) (lf 105015911276699)) (lf 8265145767599913156766) (lf 3318163)) (node (node (lf 15100813465) (lf 1117015866581385312) (lf 15100813465) (lf 15100813465)) (node (lf 5570617411) (lf 134706147819630) (lf 5570617411) (lf 5570617411)) (lf 8523735143) (lf 14362435670)))) (node (node (node (node (lf 548875) (lf 100065759117336) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 125358553677908) (lf 15235113123) (lf 15235113123)) (node (lf 112713432342661) (lf 1103512763743715396) (lf 112713432342661) (lf 112713432342661)) (lf 7047094321)) (node (node (lf 147335631970314) (lf 1008911881190768704) (lf 147335631970314) (lf 147335631970314)) (node (lf 102815948431523) (lf 1130525561388253192) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966989007) (lf 936849888703545382) (lf 14966989007) (lf 14966989007)) (lf 141303889002688)) (node (node (lf 10182836929063844724740) (lf 954875283403079734) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 169328347856932) (lf 1130494776672829472) (lf 169328347856932) (lf 169328347856932)) (lf 1794139) (lf 3391797)) (node (node (lf 14832378005) (lf 12885934144) (lf 14832378005) (lf 14832378005)) (node (lf 35738356244511) (lf 1103489672254357546) (lf 35738356244511) (lf 35738356244511)) (lf 9445746397716005126304) (lf 864774695634010119))) (node (node (node (lf 1089541) (lf 13423018008) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 1117010363788755030) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027664488512300269574) (lf 1130531063375659082) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1728691)) (node (node (lf 647215) (lf 1008923975818674262) (lf 647215) (lf 647215)) (node (lf 846773498580074636) (lf 1130507969470382092) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8265082710607389065360) (lf 111063023042630) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3293449)) (node (node (lf 14429659283) (lf 15302311990) (lf 14429659283) (lf 14429659283)) (node (lf 12819292339) (lf 1103509462792863776) (lf 12819292339) (lf 12819292339)) (lf 14832853197) (lf 3195205)) (node (node (lf 6375596059) (lf 117661166977110) (lf 6375596059) (lf 6375596059)) (node (lf 860289795624386718) (lf 1130507971886301232) (lf 860289795624386718) (lf 860289795624386718)) (lf 1099005867796758692) (lf 954863185889493046))) (node (node (node (lf 11074117765) (lf 1026938372985896984) (lf 11074117765) (lf 11074117765)) (node (lf 11879637157) (lf 126459139047526) (lf 11879637157) (lf 11879637157)) (node (lf 12175256455500754599946) (lf 101164197134344) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16577781975)) (node (node (lf 3288473613) (lf 15436447846) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 1130494775867523092) (lf 11745452199) (lf 11745452199)) (lf 8043744303020015894674) (lf 3227925)) (node (node (lf 10805780629) (lf 954865384040333370) (lf 10805780629) (lf 10805780629)) (node (lf 12416622745) (lf 1130514568150859812) (lf 12416622745) (lf 12416622745)) (lf 105785658228184424664186958) (lf 3342673)) (node (node (lf 10625756950164884619280) (lf 981901280690258004) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 141300197695649) (lf 138001461477438) (lf 141300197695649) (lf 141300197695649)) (lf 136904835916005) (lf 981890277923356679))) (node (node (node (lf 110511187435657) (lf 9150620972045170425880) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416589961) (lf 1130494775062216712) (lf 12416589961) (lf 12416589961)) (node (lf 990906280989769924) (lf 7674593220167616217120) (lf 990906280989769924) (lf 990906280989769924)) (lf 2056381)) (node (node (lf 14027071633) (lf 1117018063994028084) (lf 14027071633) (lf 14027071633)) (node (lf 106114751766673) (lf 1130494776270176282) (lf 106114751766673) (lf 106114751766673)) (lf 16577716439) (lf 3211559)) (node (node (lf 85232590957989897410068490) (lf 1008918479602712640) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9224227824150620029082) (lf 137999849930790) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1004422578034032798) (lf 3309935)) (node (node (lf 106113677861009) (lf 136354744336504) (lf 106113677861009) (lf 106113677861009)) (node (lf 14161633475) (lf 134702925660222) (lf 14161633475) (lf 14161633475)) (lf 69826438291535) (lf 1867787)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026922979822878744) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1315079680977813508) (lf 8265123247394833252438) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 125908377247941) (lf 134704133701702) (lf 125908377247941) (lf 125908377247941)) (lf 2007267)) (node (node (lf 112711552868493) (lf 116561655726164) (lf 112711552868493) (lf 112711552868493)) (node (lf 837765199746654346) (lf 1130534357481406472) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16040845519) (lf 855775193363628070) (lf 16040845519) (lf 16040845519)) (lf 3219847)) (node (node (lf 117108257235091) (lf 8486457137089800208438) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759956) (lf 134702523744288) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1558295504352788506) (lf 3359035)) (node (node (lf 14832279693) (lf 1671368) (lf 14832279693) (lf 14832279693)) (node (lf 96111964126363120197550110) (lf 1103492970789290026) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15369789635) (lf 98967590363188))) (node (node (node (lf 4630585349) (lf 1035940074682630168) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 15302606938) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 1103509466014089296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2007253)) (node (node (lf 1433745) (lf 1117010366875762774) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 137998105100300) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229187940496) (lf 936859785516154954) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3244301)) (node (node (lf 14429905043) (lf 12214845494) (lf 14429905043) (lf 14429905043)) (node (lf 106115288719541) (lf 1130494776941264932) (lf 106115288719541) (lf 106115288719541)) (lf 1843421) (lf 3211591)) (node (node (lf 12819112095) (lf 15034024032) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028256) (lf 138000521019440) (lf 175926223028256) (lf 175926223028256)) (lf 61029942616103) (lf 954865384912748602))) (node (node (node (lf 13221798021) (lf 963853891597418520) (lf 13221798021) (lf 13221798021)) (node (lf 12416589991) (lf 136354877866086) (lf 12416589991) (lf 12416589991)) (node (lf 120410416455883) (lf 8781695088973470040072) (lf 120410416455883) (lf 120410416455883)) (lf 2039929)) (node (node (lf 5435957257) (lf 954873084245606452) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 138001058529300) (lf 16040452263) (lf 16040452263)) (lf 1531270608053633044) (lf 3244315)) (node (node (lf 12416458905) (lf 8486484160886587736122) (lf 12416458905) (lf 12416458905)) (node (lf 16711622809) (lf 1103509463061299236) (lf 16711622809) (lf 16711622809)) (lf 123710025195735) (lf 3277145)) (node (node (lf 10625756967207516176400) (lf 1008923977966157910) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 9445602264933595545760) (lf 134703731900490) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16712016103) (lf 12886040640))) (node (node (node (lf 106507) (lf 12081004596) (lf 106507) (lf 106507)) (node (lf 828759099600830600) (lf 134702523547656) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1695823) (lf 1044936279357980704) (lf 1695823) (lf 1695823)) (lf 2007261)) (node (node (lf 1812111379) (lf 8264979114614571089974) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 138001058578458) (lf 3959857203) (lf 3959857203)) (lf 5839167513) (lf 3162411)) (node (node (lf 12550627475) (lf 954868682575216704) (lf 12550627475) (lf 12550627475)) (node (lf 12953559227) (lf 1130517866820010022) (lf 12953559227) (lf 12953559227)) (lf 53332689952801) (lf 3408249)) (node (node (lf 1335331) (lf 1671294) (lf 1335331) (lf 1335331)) (node (lf 1459212463387459588) (lf 1103496270666399806) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 131407076245678) (lf 1032203)))) (node (node (node (node (lf 1597573) (lf 105563317338136) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 123159664394326) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167502018) (lf 134705744511046) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2023651)) (node (node (lf 13758734477) (lf 119860459044954) (lf 13758734477) (lf 13758734477)) (node (lf 97318390292621) (lf 1103472078054785036) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858317001) (lf 936849889374634032) (lf 114912858317001) (lf 114912858317001)) (lf 3318163)) (node (node (lf 12147957909) (lf 117659958689846) (lf 12147957909) (lf 12147957909)) (node (lf 1499191) (lf 1130511269347491872) (lf 1499191) (lf 1499191)) (lf 122610245001371) (lf 3350935)) (node (node (lf 990895282853200012) (lf 125358554284116) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 106115691405471) (lf 1130525563669954602) (lf 106115691405471) (lf 106115691405471)) (lf 1035953273856082082) (lf 136350985707640))) (node (node (node (lf 2483200005) (lf 8265096191712208519192) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912193109417990) (lf 1117012562812010586) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 128107132035209) (lf 1130531064717836382) (lf 128107132035209) (lf 128107132035209)) (lf 8121147447)) (node (node (lf 1695883) (lf 125359359361120) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 1130517865075179532) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 1071978769453793374) (lf 14698586323) (lf 14698586323)) (lf 3162383)) (node (node (lf 117659959230610) (lf 8265006138411358617658) (lf 117659959230610) (lf 117659959230610)) (node (lf 106115288719513) (lf 1130500274499485732) (lf 106115288719513) (lf 106115288719513)) (lf 1826911) (lf 3342663)) (node (node (lf 14966579355) (lf 1867976) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389105) (lf 1130517867491098672) (lf 106115691389105) (lf 106115691389105)) (lf 1108016365787996386) (lf 12482723851))) (node (node (node (lf 581639) (lf 1026943870544117784) (lf 581639) (lf 581639)) (node (lf 15637880999) (lf 1130480481410842632) (lf 15637880999) (lf 15637880999)) (node (lf 927853687049044106) (lf 936849886958714892) (lf 927853687049044106) (lf 927853687049044106)) (lf 9445854497302812360888)) (node (node (lf 9731940489) (lf 1117002670831239220) (lf 9731940489) (lf 9731940489)) (node (lf 4362477615) (lf 1103496267847827476) (lf 4362477615) (lf 4362477615)) (lf 1098995421161226388) (lf 3211553)) (node (node (lf 101715631349897) (lf 15302344762) (lf 101715631349897) (lf 101715631349897)) (node (lf 1414164371814629418) (lf 1103478676869480486) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 123710025162911) (lf 3162463)) (node (node (lf 106113677910169) (lf 117661435412566) (lf 106113677910169) (lf 106113677910169)) (node (lf 1597507) (lf 134705074077790) (lf 1597507) (lf 1597507)) (lf 15638241481) (lf 1671175))) (node (node (node (lf 1155211) (lf 963870387358842934) (lf 1155211) (lf 1155211)) (node (lf 1044936280432230536) (lf 1103489669972656136) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 7449747535) (lf 936849888569327652) (lf 7449747535) (lf 7449747535)) (lf 69826438225983)) (node (node (lf 14161191059) (lf 8043645207327418089526) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 1130514567479771162) (lf 12148170915) (lf 12148170915)) (lf 8120967253) (lf 3309867)) (node (node (lf 8043618172539877081226) (lf 981890280339488832) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559221) (lf 1130531060959739942) (lf 12953559221) (lf 12953559221)) (lf 141302345490641) (lf 3187075)) (node (node (lf 11208532131) (lf 117661971955796) (lf 11208532131) (lf 11208532131)) (node (lf 112713432342723) (lf 1130531062570352702) (lf 112713432342723) (lf 112713432342723)) (lf 909417) (lf 963864888458526744))))) (node (node (node (node (node (lf 548869) (lf 1026919681287946264) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 1035953272848695380) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182403) (lf 1130517868833275972) (lf 125908377182403) (lf 125908377182403)) (lf 7449747505)) (node (node (lf 1206973497100812292) (lf 12483657786) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1342097980609806346) (lf 1103496267042521096) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 7449731143) (lf 882806693175001126) (lf 7449731143) (lf 7449731143)) (lf 17249018081)) (node (node (lf 14161240211) (lf 954873084379824182) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 1103472079396962336) (lf 12550824099) (lf 12550824099)) (lf 1549291054145634328) (lf 3260721)) (node (node (lf 14832328853) (lf 15302393920) (lf 14832328853) (lf 14832328853)) (node (lf 1548461) (lf 134702523826218) (lf 1548461) (lf 1548461)) (lf 1153045214564942032) (lf 3408255))) (node (node (node (lf 1597587) (lf 981894680130830360) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 125358687895638) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172896167501956) (lf 1130517869235929162) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 2056371)) (node (node (lf 647185) (lf 125358554054740) (lf 647185) (lf 647185)) (node (lf 792728653582860428) (lf 1130500272888872972) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085556881) (lf 1044939579503476798) (lf 123709085556881) (lf 123709085556881)) (lf 3211529)) (node (node (lf 14295670933) (lf 123157516910646) (lf 14295670933) (lf 14295670933)) (node (lf 105015777091751) (lf 1103496268653133856) (lf 105015777091751) (lf 105015777091751)) (lf 9224362949183415074970) (lf 3522881)) (node (node (lf 4228128799) (lf 125358688501846) (lf 4228128799) (lf 4228128799)) (node (lf 864796144299327646) (lf 134702523875376) (lf 864796144299327646) (lf 864796144299327646)) (lf 1099005867797004452) (lf 837769595577647158))) (node (node (node (lf 11074084997) (lf 954846692342661144) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 1117015861346893920) (lf 15503581351) (lf 15503581351)) (node (lf 127557309112456) (lf 828750301493461000) (lf 127557309112456) (lf 127557309112456)) (lf 16712130791)) (node (node (lf 1187857) (lf 1867948) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 1130488178797658132) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 8781695121958818873412) (lf 14430134419) (lf 14430134419)) (lf 3326223)) (node (node (lf 2214797333) (lf 1008916280176803898) (lf 2214797333) (lf 2214797333)) (node (lf 12953526453) (lf 134701180829732) (lf 12953526453) (lf 12953526453)) (lf 69825364451415) (lf 3178833)) (node (node (lf 35736342700049) (lf 16644636792) (lf 35736342700049) (lf 35736342700049)) (node (lf 141300197744801) (lf 1103512762401538096) (lf 141300197744801) (lf 141300197744801)) (lf 1108016365720846502) (lf 109964048818240))) (node (node (node (lf 1188963496839159814) (lf 15302066200) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12416491657) (lf 1103472077786349576) (lf 12416491657) (lf 12416491657)) (node (lf 114912724082829) (lf 936849887495585812) (lf 114912724082829) (lf 114912724082829)) (lf 2056379)) (node (node (lf 11879456905) (lf 123157382692916) (lf 11879456905) (lf 11879456905)) (node (lf 12953460911) (lf 1103512760522489876) (lf 12953460911) (lf 12953460911)) (lf 6376054855) (lf 3227941)) (node (node (lf 10404224882845061103626) (lf 112163609378880) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105015911211163) (lf 1130507971215212582) (lf 105015911211163) (lf 105015911211163)) (lf 1008928926708973726) (lf 3490145)) (node (node (lf 12953329809) (lf 123158993551456) (lf 12953329809) (lf 12953329809)) (node (lf 13624713411) (lf 138004682702958) (lf 13624713411) (lf 13624713411)) (lf 7449927727) (lf 1035947770391609434)))) (node (node (node (node (lf 286739) (lf 819738703521300504) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 9150621005030519259220) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377215173) (lf 1130534361507938372) (lf 125908377215173) (lf 125908377215173)) (lf 1666396739890462770)) (node (node (lf 147335430619140) (lf 12886310976) (lf 147335430619140) (lf 147335430619140)) (node (lf 102816082649251) (lf 1103509461182251016) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040730831) (lf 999900283486847014) (lf 16040730831) (lf 16040730831)) (lf 3162371)) (node (node (lf 10182981044251920580612) (lf 125358017265718) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 169328347856916) (lf 1130496975696117792) (lf 169328347856916) (lf 169328347856916)) (lf 52232909840411) (lf 3359031)) (node (node (lf 12684894349) (lf 1116998269160849472) (lf 12684894349) (lf 12684894349)) (node (lf 69823350956091) (lf 1130511270018580522) (lf 69823350956091) (lf 69823350956091)) (lf 1153045214564843680) (lf 109961364463640))) (node (node (node (lf 872488965) (lf 1117002668952191000) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 123159932829786) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736546106338197510) (lf 1103512764146368586) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9224480056518695862450)) (node (node (lf 81605370723245044590002182) (lf 125358688272470) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 1103489670241091596) (lf 1433647) (lf 1433647)) (node (lf 941365585509941392) (lf 114361557975110) (lf 941365585509941392) (lf 941365585509941392)) (lf 3326217)) (node (node (lf 12282224793) (lf 1117018064128245814) (lf 12282224793) (lf 12282224793)) (node (lf 12819292327) (lf 1130531060557086752) (lf 12819292327) (lf 12819292327)) (lf 1810651) (lf 3227973)) (node (node (lf 6375858207) (lf 1008926176720978010) (lf 6375858207) (lf 6375858207)) (node (lf 1581121) (lf 1103489672657010736) (lf 1581121) (lf 1581121)) (lf 1892455) (lf 1008906381418037302))) (node (node (node (lf 13221601413) (lf 8486466127796380549144) (lf 13221601413) (lf 13221601413)) (node (lf 12416508069) (lf 16644866168) (lf 12416508069) (lf 12416508069)) (node (lf 1486230763019452426) (lf 936849886690279432) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 16577781943)) (node (node (lf 5435957261) (lf 16644407416) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 1103478675661520916) (lf 12819226795) (lf 12819226795)) (lf 1744981) (lf 3326229)) (node (node (lf 10268876937) (lf 8043744288718243676218) (lf 10268876937) (lf 10268876937)) (node (lf 16711622837) (lf 1103496268921569316) (lf 16711622837) (lf 16711622837)) (lf 105784551419033653416149022) (lf 3375445)) (node (node (lf 10625756967207516225560) (lf 1008922878454530132) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 141300197630113) (lf 134703329247300) (lf 141300197630113) (lf 141300197630113)) (lf 128108608659657) (lf 1008911876090232839))) (node (node (node (lf 13490069641) (lf 136349643374616) (lf 13490069641) (lf 13490069641)) (node (lf 15637881009) (lf 1130496974085505032) (lf 15637881009) (lf 15637881009)) (node (lf 990906280989769868) (lf 101165807747104) (lf 990906280989769868) (lf 990906280989769868)) (lf 2105589)) (node (node (lf 14027202705) (lf 12080627764) (lf 14027202705) (lf 14027202705)) (node (lf 12953460881) (lf 1130496975293464602) (lf 12953460881) (lf 12953460881)) (lf 135254830145746) (lf 3227943)) (node (node (lf 10671579283) (lf 125358017347648) (lf 10671579283) (lf 10671579283)) (node (lf 9224227824150619963546) (lf 1103492970520854566) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1843297) (lf 3391859)) (node (node (lf 123705863905425) (lf 15302492286) (lf 123705863905425) (lf 123705863905425)) (node (lf 15235375299) (lf 138001460543550) (lf 15235375299) (lf 15235375299)) (lf 13503584176538181550126) (lf 1867915)))) (node (node (node (node (lf 1138821) (lf 837753102030815256) (lf 1138821) (lf 1138821)) (node (lf 11611185315) (lf 9150566962934502342742) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289221) (lf 138002668585030) (lf 117111747289221) (lf 117111747289221)) (lf 2007251)) (node (node (lf 11610988677) (lf 15302459564) (lf 11610988677) (lf 11610988677)) (node (lf 837764100167843978) (lf 1130488178260787212) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1071978771065200842) (lf 8560145025396877279270) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 3227907)) (node (node (lf 12147925139) (lf 116560447045686) (lf 12147925139) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 138001058627616) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 12765570287405265141786) (lf 3391803)) (node (node (lf 846764701211852940) (lf 136353133691000) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 96114251522628260181950494) (lf 1130514568553513002) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 15369789603) (lf 13691617419))) (node (node (node (lf 1409392645) (lf 13691453464) (lf 1409392645) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 126458467762266) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 128107132035269) (lf 1130531063778312272) (lf 128107132035269) (lf 128107132035269)) (lf 2007221)) (node (node (lf 1695889) (lf 117659287928918) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 1103492968776024076) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 999913478834339920) (lf 6107603027) (lf 6107603027)) (lf 3260685)) (node (node (lf 14429905055) (lf 1116992771602710582) (lf 14429905055) (lf 14429905055)) (node (lf 12416639157) (lf 1103475378200330276) (lf 12416639157) (lf 12416639157)) (lf 14832804045) (lf 3227975)) (node (node (lf 14966595743) (lf 1117015866312949856) (lf 14966595743) (lf 14966595743)) (node (lf 175926222913568) (lf 1103492971191943216) (lf 175926222913568) (lf 175926222913568)) (lf 57731273252903) (lf 981886982677020730))) (node (node (node (lf 7231862348606289805445) (lf 8265123213309972791320) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879637129) (lf 15436071014) (lf 11879637129) (lf 11879637129)) (node (lf 120410282221763) (lf 828750301761896460) (lf 120410282221763) (lf 120410282221763)) (lf 206716307161192)) (node (node (lf 3288604689) (lf 1008916279774150708) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 1103486372243030036) (lf 16040583343) (lf 16040583343)) (lf 117112149942421) (lf 3277083)) (node (node (lf 12416393353) (lf 119859250413626) (lf 12416393353) (lf 12416393353)) (node (lf 9150449853405433594008) (lf 1103512761596231716) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 123710025195727) (lf 3342681)) (node (node (lf 10805829785) (lf 125358688534614) (lf 10805829785) (lf 10805829785)) (node (lf 9445602264933595480224) (lf 138002266783818) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 15638257865) (lf 105561572507659))) (node (node (node (lf 221195) (lf 1116991675178090548) (lf 221195) (lf 221195)) (node (lf 1044936280432230564) (lf 138001058430984) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5436465227) (lf 1071957877122252832) (lf 5436465227) (lf 5436465227)) (lf 2007229)) (node (node (lf 1220755) (lf 102266795671606) (lf 1220755) (lf 1220755)) (node (lf 3959873587) (lf 1130507970409906202) (lf 3959873587) (lf 3959873587)) (lf 8120967255) (lf 3195179)) (node (node (lf 14698111123) (lf 117660629778496) (lf 14698111123) (lf 14698111123)) (node (lf 12685107381) (lf 1103503965637296166) (lf 12685107381) (lf 12685107381)) (lf 6510223393) (lf 3424633)) (node (node (lf 2617548835) (lf 8265105231896812109908) (lf 2617548835) (lf 2617548835)) (node (lf 178125514752004) (lf 1130517868430622782) (lf 178125514752004) (lf 178125514752004)) (lf 16040706222) (lf 1138814)))) (node (node (node (node (lf 1204363) (lf 864774699795087384) (lf 1204363) (lf 1204363)) (node (lf 125906229436579) (lf 9150593984532266614870) (lf 125906229436579) (lf 125906229436579)) (node (lf 7822338331541218279556) (lf 138004279394374) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2023635)) (node (node (lf 7527046280383705464964) (lf 15302492332) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 1130493675819008012) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573325) (lf 1044936280431722544) (lf 123709085573325) (lf 123709085573325)) (lf 3326211)) (node (node (lf 14295441557) (lf 963870384271835190) (lf 14295441557) (lf 14295441557)) (node (lf 11437512784544503578662) (lf 134700912394272) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 120410684874907) (lf 3375425)) (node (node (lf 990895282450497676) (lf 14228717652) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 106115691372719) (lf 1103509463463952426) (lf 106115691372719) (lf 106115691372719)) (lf 128108474425541) (lf 837768496066019380))) (node (node (node (lf 4630683653) (lf 1026937273474252824) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 1035953273654001760) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127557309112516) (lf 1103512765488545886) (lf 127557309112516) (lf 127557309112516)) (lf 8523800679)) (node (node (lf 1433759) (lf 15033794656) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 1130525561656688652) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 1071984267011932264) (lf 14295916739) (lf 14295916739)) (lf 3211535)) (node (node (lf 117659959279768) (lf 105565599039546) (lf 117659959279768) (lf 117659959279768)) (node (lf 136902151184567) (lf 134702523777060) (lf 136902151184567) (lf 136902151184567)) (lf 53332690034775) (lf 3162443)) (node (node (lf 1564831) (lf 136354744303736) (lf 1564831) (lf 1564831)) (node (lf 106115691389089) (lf 1103503966308384816) (lf 106115691389089) (lf 106115691389089)) (lf 9076870068535266394278) (lf 12483387450))) (node (node (node (lf 9739988966106397196292) (lf 123155503644696) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637733513) (lf 1103463281693196296) (lf 15637733513) (lf 15637733513)) (node (lf 981897982156300426) (lf 1044936278015803404) (lf 981897982156300426) (lf 981897982156300426)) (lf 1153058410315284664)) (node (node (lf 10805715085) (lf 125358017249332) (lf 10805715085) (lf 10805715085)) (node (lf 4362477585) (lf 1130517865612050452) (lf 4362477585) (lf 4362477585)) (lf 9003002017000365523092) (lf 3244321)) (node (node (lf 828750302635262088) (lf 126456320278586) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1414164371814629402) (lf 1130500274633703462) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 122610245099727) (lf 3211615)) (node (node (lf 123705863954585) (lf 14631403610) (lf 123705863954585) (lf 123705863954585)) (node (lf 4765294659) (lf 138003608961118) (lf 4765294659) (lf 4765294659)) (lf 16712016073) (lf 1671179))) (node (node (node (lf 1269899) (lf 12215222326) (lf 1269899) (lf 1269899)) (node (lf 1044936280432214152) (lf 134699301781512) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 5302214727) (lf 1044936279626416164) (lf 5302214727) (lf 5302214727)) (lf 1720444884563640414)) (node (node (lf 1269907) (lf 8265006136212335362102) (lf 1269907) (lf 1269907)) (node (lf 12148170899) (lf 1130517866014703642) (lf 12148170899) (lf 12148170899)) (lf 6510256153) (lf 3326251)) (node (node (lf 10805797013) (lf 1026943873228472384) (lf 10805797013) (lf 10805797013)) (node (lf 12953559213) (lf 1103512761730449446) (lf 12953559213) (lf 12953559213)) (lf 123710025113761) (lf 3219847)) (node (node (lf 11476967587) (lf 9150548947436481200212) (lf 11476967587) (lf 11476967587)) (node (lf 117111478853827) (lf 1130534361105285182) (lf 117111478853827) (lf 117111478853827)) (lf 909393) (lf 1008900884732313624))))))
set_option maxRecDepth 524288 in
private def p31024 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb0437786990d82033c05781a30de21a7439d86ed0d2a1d046e1849117722ed41f1844e9b8711f402d86650ada138c5da85bb0865370619783a49b7f121c60d4dbd810e0b84381c6b30efe1c0a6ddc0831b73122c0624db78ee21b026dac6671b551c2634e87089b67001c2174db180ee01e45774daf81b6034c5444dad85a6199c0df8dab865e0eb26aec0af1aba1a926b5c76b0dad354633686690cce02cc06f8d508d37199c6d643a78cda199c34d8d6b00fa0e9c04a82d31b560a946d6c205053136ae04a8d6717cd361e6cb86da9acf199c1de8327074902561d38b59170207dc02d869b0cda199c04a80a30152068c6b38b311b222f2415282cf075a0ea418e83af1a29025634d8095179206fc164866705d20ea204ac3a716b22e040fb8d6b00fa1a6c336866705b60a941678299004a36045828077012a35f406b8b311b0e2f9a6d3c4ef027502561678d6b00fa025423a8d57018a070c6204d7d8566016c33380af1abe1b041d78699074a1bbc18e8236874f06fc1d34d7b9aca0ebc18e83a49adb35ec37543a7874e35f459886671ada0e926becd7d1b562a526becd6b0d36369c1698b8105462f2433383a7074a0ebc6be4dab84ce2f9a68ac2e11a2a08da6d4c77d0dd5369e0e28d6b0d360a8c33686690cce0eb41d48da586760f6a6d1c77f0da535ae34d8d9f0592199c6b58da1837e0ea26b5c69b1ad6367e336866705520ab404082cf1b35025634d866d0cce02c405980b507520bb404a82a91b3b0ab46cdc1ff0531025634d8667016602d41d482ed17920ebc6aa80b7016219b43348665012a038c06f80dd08be30e459883db152a30c46b3832700b201ec5c082b31ab53666332846908ce308c6078c3900ba11e41ef8d95188212442b4856d0ade138c6764d978efa1cca6cac47900ba06b405786bd0d821a4434c87470e6e126c29f842c9b271b4c3bf86be9b2306d433382c91b1f0f0c1d44d8d8db607326c5cd5d0db536261d682c907b5361e33381b5077e0ea26c2c1bf1b07199c19483ac9b0306ec6a64d7d9afa050c0a28ae91aff03dc09c4d7d81ae359c02d81cb0dbe1a6435480669af71df43524d798dba35de3bf86ca8d37199434d88ba9ae713bc09f4d6d877e2f9a34dcd630d362e926b5c3bd17cd358e33380811ad91a6e6b183af037e35ac33280791ae631046bb80c3055e0b4c1648b811792016c34d4d7780f20ebc6b58667075a0c74194832f1702016c0fd82b9046e1bac37786910d321c043608d79179235dc1704d799ad60bbc1e18b311af2031423a848d015e036461c4d798cda19ac03e807f033935ce03c8d63075e06fc6b586671aae35cc1d6831d06520cbc5c0805b03f60ae411b86ef0d321b0405780c71aee0f0c59880cb01b22b1461c807d1ac20314582848b0a1e30c26bbc0c7075e19b43348bc907b6356c06680d318722b1454a807d0086054c03980c5093a027a6b9cd570cca02ec06182af05a60b246b08b8117922c1402d8d5f0a1e356c0668d73186135d6233845e9ae7117c61c846715891a6e34d8d5b1662339461c4d05810634126b8c69d0de135be37880af0d3a1b126b1c6671ac535b616782949ad7359c5988be71ad3199c19483bf0749359e0d186670cca0694582817d80fe05f26b2c1fb046d358e1d383a49ac3199c332817d81fe05f26afc2e1015e1c046aec77d0d79356e06d82e10e021a4435e80af08f2308a34dc66501ae0b8438087070d221a6c35e86e1015e355c62085691ab315bc0e84d57890a308a6aac6671aa702cc05a83ac9aa30f6c1d44d4f845234626a6c6670cca352e03f817c99a718e466943a786522f9a1d2c3a7017e0e926a4c66705ae17ec06083a89a8f18d4204853709b134ae69587149a8b18d432f4207840e08243174d1f870214ec68f45d38c62174c32d4d43812611ca6a0c6390d0534fe1878d3d8eea1c363c0870c9a7718dc69d46a18eee1a8439183b29a770be418a4d398c9618c4344833f0cbd1a8e3c186a30e160c3a69bcd07005534d632186829a6707241da4d31876a0c8438f870f8f0a1c3a697c635097614e408f84da9a5b1e0c695c7850e1534a6179830e9a4f01c422347598eb21e143b94d2583d61642691c6a10e260c82690c66706da0dbc18382929a3f079c049819c99b7188c30a8cda9a3b0e0433d44b5859a0a4a255c4ab016e12d22d2c6330b49080610081ff1a21346e1b68d11010207fc16782929a3318dc1a3837d0625345e4f685cb13d1198e34386629a2b1bac689c77d0e010dc6333837906e1344633383709a1f0dfc33d4d0d81ca05640394d0b86ee0bec1894d09817a00aa683c201040618ba682c49108c5340e32485629a0312540624cff8a6611ba67ec48d036e159267dc6890cc533e632386608ebb1df43ae4cf78a6611ca67ac6310cc533ce2bf8cf1891a12ca677c66712c533b62168ceb89361ccc3be874699d30b2c2fc457d8b0a160c33d457b8afa15ec33d4ce7891a12cc059856899c32a142878a8c8acf020c1f38ce08ac7159c060856299cb06dc2bf848d0ad1338e074843900e53386232848b08b5087e118821f0055337e312861719bb14ec1c3867a99b70e0466cc53b0cf5145e2a48517090619fa66bc0fd020e066a66ac4a109520312669c6570d021dcc668c7850f05333e25f84c10055333610282cd0495) (ReplayFast.packedGroup 6 0x26346af854903822c02348cb030cce392c05086911c620ea2348cb031c8e2bcc6a48aed0566016c3a18d9f00fa0284725866d0cd2199c1d78e331aa20f6c0da83ad018a0c74249848f15fa2bfc03d80db0d220b84577870505321dc40fa86ef046d35263a18d9f00fa392c336869b1a92093c1524b039b8e261e4c3866716060e941de8af4960735ec4c38e4b0c26186c3348e6105d20ef46b18aef1c060964124865d160623342e588ce9c072bb415c8e030b5e17942f980949cc3261c6d0ce4b0cce36826bdc9871c96199c46882e91b41261e73086130c4e188c30d8dc715ee39941748901130e0e3c7338333049a09646bd4e678c26188c130826f1af7169c52849879cc2371c57b8e6505d2240417186270c3635ec1248987066535ee2f98d7b160939966e38af71cc2184c31386230c3623441c78393111e21fc19d8333049a09642d388c69cc723441c9887e920324041c583931319240649a838f1201261e311861304c209bc2d3898705d2231a730cdc70c26188c3338af504c209bc2d3895c91ef0e4447b4e5f849a0cca72ec1eb07ad396e14586f90ee21bbc72ccd611caf16bc2f84e558c82150c3414e5385ea0c32728c6671c96393e0dd83ac9c9b00d40314dc78372371a725c2d71c930b240504e478376371a722c2d71a83123c2fb47838f0a1e0c6a046cb8d961dfc3534e4385ea0d7c38a87850ee6195a670cce114c138ee23a8493091e125471d8d5f01b630cc613850f15fd38ee0b1854b160138be24a85f68e8738bc16d866d0cd2199c05082d70e860e941d681b507b51d0e6b18e2f1a920b6c05082d70cce0c740df83a9075e371c6d88e3f1bbe38ec06380a7019a036c72185f70926123c24a8b7515fe30cc6138c171aca0f8c28786f10eca1d0c2264e4395462e6403e8e41891e031271fc2b105662d6a71dcdc71c752ce66ef8b5b172608f411b85b703ee2e841358b389c770b8438287710dde377c6d88e3b047a38f62d785f29c77377c57685f708ea12546af81ad16f1352616d80a105ae19b433486671a920f6c0da83ad049217ca71cc3e30029352633383a50492352271bc48516d938d607c8d809c5f38bc719c2d71b0638c606085f69c5b06fc7164e2f85b60282716c329027134ae17a8d2a9c571df437a4d7d81020b3c333829903ea35f2714c02f0111389e0fd85bb047d38966db8d649c471dc43774e218dbe1aa63b886a89c3f036c0574d2b861a34ac1af4e1d8f0a1c5270dc6070c0a30da70cc5b50b76307a70bc6650106117c55a8467182d38562438b6c9c27035c0698a649af7262c34ac5e513191a460fd805b0cce0a1c37a86f70d221a5438086ed1af60b82708cd3d0cad34360228d0c9a7f34fc32b4e0f96e216ec60947038e06022a706c77f0d65382e5ba8d751541382618e8d6481430e9c30080a09c0701e402d8e029b6f36dc3774e0783d60f6a702c05b1ac1380e0fd8dcb1ac138060d28dff815e02246fec6bd0efa1ac26fdc0e91bed37e6333895e9bef19b43358df500e6054c0a7819a9beb19b43358043008a067a6f9c605174135d62458d749b67120c2438c128d3b1bac37886910d3a1a9439d8db28d331a646f8c6c1015d37be3038b989bdb02bc35e86c10d221a6435287371b6736cc0314deb815e10bc3608de98ee21cda6f3c29f05293796061856909dd378e37887650e7537863038b749bbf016c02e8b6c965f18145974ddd847237160fa82989ad32cac6b48bde9ac307ec11c40a19b5a0e9c6e280a11ac1376e1f1842e9b971bb434a8dca9bb312346e9805b0cca35d45dc8dd78ada138c5da8bb18b760f8c21a40a196be06fc5d88b8503f60284160805b1b961a543768dd69b971bdc1434d7580fa19946ba4d61837e371403e8dad16be0e9c6e58bb1170a376406181fb0582016c6b08dd69b87179451d4d619b8e2bcc6e982c100b6199437786f10d321a74360873b015e35840d68b13178233946e18bbc9bb336b45af83a71b8a2ec45c281fb00fa372c6e982c100b6199c33286230c360eb418e82371b8e1bbc57986990d8202bc2e38bb50b76257c0b18a36976301f46e98b5f0582016c33686690cce0b3c14a829f07520eb414c833b063a006c0fa8d5107b609d413b823702a61bc4039869d08761cec5d88bb507be37462dd842e9b97199c03b807915e62e146a682cf004a0a626e4c05b0cce08dc6b281f5170a0b3c14c4dc5874e374c6d68b5f0582016c3338d9f154e358c03a8b851b9237446ec8dcb015e0eb405d8d61162607ec160805b0cca371c5798bb5035a16ec5e0823919ca37145de4d61834a35845794dd983f60b0402d86c10d321bbc6ebc2391bab16ec5da4dd19b92199c1d28aa701962c4c1df8ba89b9336b45af8d9f1ac62e140fd8aa7074e374c160805b063a08dc37786990d8237246e5c075034606d405780cb162537266e48bbd16be367c6b18b8503f60b0402d831d046e1bbc34c86c1154e01d46e98dcb015e032c6e88b129ba7121c5da4dd1954e01d43328ce51782122405780c914e6054c3328ce51b8e19b433586250c36067c07b8da69b9f0f8c6e6c50f08a1372e3328dc715e606b40d28bc119ca2c4a6e4cb5f1b3e358c5c281fb0582016c18e82370dde1a643608aa700ea033c23e80af0346371c57981ad1b8a2f026e3c07f1ac1371602d807508fa)) (q (ReplayFast.packedGroup 6 0x6fc0e08dc70bda2de45fc8b010d2a2e741ad8dbf0d2a2e740fd8dc7160201dc0d18af380b21f5e05786bf0efe1bdc14546959b8e2c0403b81a3018202fc05c80590cca199c14c802903ea118c61484831ade16ec60d45ed9cfe06cc0df81a300b219b4332866909122c241eb8e830fae01dc05786c10ee21cdc74485ed161a2d9c5b88b5f0cfa2bca2f6c6950cd219b40df81b307ae02fc05c86650cce07d40fb85ed0532366c33e8b0f172e2bce1d8850f12f91a5624481a300b201dc05786c10ee21bbc334866d037e06cc1eb8d6f046e16ec18e8bef0cfa2bcc34a8b250a1e23ca579c67d0d2a0ec457988f28d2b01dc244866512fa1a54579c50f17711f5e334866d037e06cc1eb84891b8e068c05f80b90cce2bb457b8aeb15e62bbc33e83b105321f5c0fa86949d0719a433681bf03662c241eb84891b8e068c03c8e8315da2bdc5758af303f60ec434a4b0996120912732c737085d2c262448e7f036606fc0d180bf017201643338077015e1af436086c30efa1dc43b586a50e6e1bbc3b08e831d123a345868b19164a2c3c584867d0a1e0a647398553004a39940a184e3063a04f2746c4891cfe068c02c8077015e1b043b887371d063a24361876b0ec21af43be86b1037e02fc748867d1d1a143c5cb8d931c522ae2748c077017e2e2c6c98e8f9c522ab2746c1a30ae61542745c66517162e5c33e850f14713a2606080bf01720164332866708c600a41ee829916b637445c94e83891239fc0d1805900ee02bc35f877f0dee06fc7414e878b763582742c57509353a0e03b8e8116ce17b41434e818cce19f41ad89629cfb19943338e7d163139fe0d981bf0382371c05f86650cce034406980c901aa2bac58c8b2b16262a6c5948d931aea2c3c73ecb2506b6143c4ab4d6f9ade08e273dc48716411a56160805901a602bc36087710dde1a5411c4781818202fc2fb476f8bc60282307c7810ede183a479c6650cce23cc1c5839112b123f6332866711fa25f41c9893a9ce70164739439586b60e522f6c0bf0172199c0fa81fb0bd939e60688e7780b2019a73ac4e30ade158a739c03300bd39c62d785fa9cdf2e945818b589cdb17ec5e44e6b810e2a82734c2bb05622eb2733c2c31749399605f80b90cce359411b8dc5161d36de2448d56924736dc11e48f38cca199c491838f11e52c265878b031611362e0578d8b03a5398e24080ae871b0e3449f4e618eca1bf26cdc667167a2e140408d9a9c7738ec5824b0383fe2c0a723c737085938ee1ad8ba49c67118c5dc472f8ee21cba701c2c516b537f607b8e2c9b971c7439e4d9380fa199c14e82949af70b2c2fb4d639bfa02ba6a6c35b015e364c0b34d49970a0d6c5d64d1381021efa581c66701020a6c14b4afb9c42072a563c6230c36170a54bc0590192021c030897b8d521ad249ac35b050924860dd82c90751240603c828491ef353407c81a091df0e3c1d947f7858a0a623dfc6670f7d1c5e3c087168feb1d343eac71d0d751ae637e87650d711f4e3bb87228f7f081416682988f7b1dac36147b18c72195a3c2c7870eb71e043ad47778ef21dda38acd911b3d1bd617a830e848b371c122469b979a181412e8bfc8d2309cc5fe45ed85322e2a1c6c3af0cce17b2122c6910cce2bdc122838d075e17b648088f719dd0e363488af7048a1ef45818af3056a19b433485ed07a60e345778db10fea0a94576826703f6298414380d30dea344c170438d8cd219b4581869115ee09142f683d707a60d441a3838d017e2bcc33586130c4a0b44582871511de21c409c80f70d362b1a38ac6650f0917b633387be848b0e345818af30d222bdc15a86270c360c741228aed0666016c19d8337068217b414082d1160a1c5457581a70762035c3e98d5f090e2bea38acb0515e619943d887150f0a26323d8cb0515e6199467787858cfa2c04672860715fd1c5633586130c4a0e3c477887105ea0d8438a87850e160c3c084869b8216136c50945ed80b62bbc6d881fb1b9635921c6c691160619b4334869b15da0e342f681b307ad1a6e57b87b10cda19a4333869b0fea1f5444388d1071e223c19d83d28fab19b43ea47f595ee19b43de87d5854a093c57a47bf920224fa3dec6671cc6221a2f6cb030f621a443368669046a0e341d783d307ae0cec1a885ec8f6319b4040807d05521e6a2f6c05b16062bcc3488af7056a19942f687bd126a1ec44908afd0dd61df438082e1018e036c0628aff1c763394582867d16011ef62f68b030d222bdc33686670726234409c802505320a941128a508bdb2c0c3368667110e04e40128299054a08944ae438d95da2c0c579869115ee0ad43368667071a33bc44387bf0f7a24fc1c88afd0dde1dc437c828915de0a640ff82ad013a252a1c6c5ed15d625ec3488aed16062bcc57b86270c3624041998341071a031c06980db019a07cc5308aff152e37dc03e8cd4871b240418e805b056a1f541c7838d0fee2bf437887650d8a35243fa80ae9a9311d406285f701da2c1423e8afe95fb016c3338afc8fab016c33387d505c21c143b886ef15fb359411b8dc515dd17b63488aed00b62c0c5798af7056a199c0d383b101ae24fc3e9898d05c2357c1c9870508ea1dc4377823d0bee17b4582497b92f606cc575497b83462bb402d8b0315e61a4457b82b50cca0ec406b87d312f6) (ReplayFast.packedGroup 6 0xa0c6148c330d3238e45fc4e5b9aca38f434e4e01877a2f7a34cc28318360f8c05e847701aa01dc02c81ab0d322e7415d8b53815e1b043b887371c7a10ba34cc0590cce1efc14c8b7903fe0afc58e8b5285070a0c24c8e0105a20b5416582af018602ec28781ad02ca01dc3328e5b1aea118c1ee8e9d1d3e01642f885af0d322c245b6469980b2121434c8e649d3f034c0648aa69ccb01647324e9d835a01dc02c869b1726032401784851b99396e16882d5055e030c02c8b9716e22c260fd8e5a8507380416b82af018602ec287866505062fbc5f98bf708c60f746ca42839c020b5416582af018602ec28781ad00ee19941418e9d08c60f7472b81ad00ee2c245de8c1701a612144c64b09835a01dc02c80d508f636545848b6c9d3b01646138b7101aa11ec0fd8e899cae35ba700c5f71c02143c2498e9e9c0335047004e858cda199c0408295053203140ff8e9c9c03059414182bb1d4601dc2878c2701aa06b402c847b015e1b043b887370d7e1dfc36986bd0efa1a942f68c1302ce35460798011000610b403084e3028604ea141c50f035a01dc1418e9b17263a147004283984e11ec5a6416582ca058c1418d5117f20b5c71ccd8517bd354603b866706b62e7404087bf05a23a6c14c8b79185207d40ff82bf16a600cc6a88d411865354602c80d508ee02bc35f877f0d2638e460d42839d120a0c5f782d71d490a0e744850f02ca058c03b80590cca12146a88ea70932123c7228dbf17e60324017808308c60f7404486b50d661dc43bf86970d7e005414180ae9d4f143c744866b0cca3a7c041849308be118c1ee83e708e6021475282af05ae36546df4ea58a1e3a7c751c4930bed3a7e5f982d71d3d35466a8848f1d2a2e2c750c2d70bed35462f6866b0cca3a84041849308be3a6c2318b8b07ce0b5c6c28473018a03846a84ea1972e2fcc1678e9f9b0a2f5a744c50f06b63a245c98e9b18253a7607182ac9d37199c04082d1053200a4332849308c53a662d78d6e9d130d6c287816300ee17b402c84851c023a1424c80ed091e3a545cb869b0106032401780c501120abc6b14e85890a143c03b85ed0cd619945a680830926117c231802907ba0f9c2398e8901be365406282d117312d3602c8667172e309c04087bf05a203545a64e01890a01dc02c8e850932123c74a8b0f0d3603440178e011d2f0abc2fb4e95891e3a4e16885f69d0b121428780770bda19ac33286671d0a020c249845f08c600a41ee83e708e602147448d950d360b4414c4d9580ee03546ca4e898cce0abc15a80c5053203845c24e8580b2199c5928b9701a202043df82d1169b0a645b881ff057e2d3458ec0af00662c722f6c245036617b273ecabf1aea30ca733cac51aea30e26dfcbf917ee2ab42878dbe8d372e745518b990a1e35d45cb45ed8d36034c06885ed1626399c6b38b169ccf1a6c06880c9153603545948d750bda344c5878e7d03822caa558c35b02d91b1e36380ae8d372ac434d8e670bd93a0e1ad82889ccf09545e94dcf95f2373a558cab10489373e5c582bd17fd2ac65588e890f02371c2f68d131b62068c02c81bf1d062e2c5ff82bd015e1afc3bf87411cce373c5f94e679b8e17b46898db11d12068c02c8ab10f022ffc5c582bd015e030405c866517d7118c74883e717d52ac612281b3156137360578b1d8d7a1df4352806295632c745588dc70bda344c6d88e89034601643c08af9015e1af43be874717322c3c0e08e8517392ac66e385ed1a2636c474481a300b21e0457c80af0d7e1dfc3a08ab1048a399c5cb83e3038237345ce4e67848a2c761ad8dc70bda344c6d88e89034601643c08af9015e1afc3bf86d30d7a1df435280630006059a57cc2bb1ccd2ac674487811b8e17b46898db10346030405c80590cca117c2328d7515622e945c782c31d2202ba558ce891b8e17b46898db10346016415d80af1d222be4558802f1c0206cc58e4e918d7a1df435280591c993a36336866b03393a263c08487090a07046204ded8d521d2a34dc69b1bda06fc5d64ded8d36030405f8ded1ba617dc5e44ded8d3637b45da4e6d85760d6c719c013051537b66e385ed1a2636c434d8b850576068c02c80af0d821dc439b80c1017219946f68bc51cda10bc1ee83e31c6539b606080bf0b5e16cc7364ded8d3617b412e8ba88d37030405f85f70d35263602c8dec8d371a6c4c681b31661263602c8dc70bda1a6c6d68d131aae26346d882451d1206cc5874e8983460d6c677867d05121bdc3bf86bf015e39ec24381b7183526360d98b188d3717b406080bf0bee36b44c683b10d362ffa4c6c5ed018202fc2fb8dad0cd219b40e283d71a26355c6e386671d12263471d893e931b371c2f68d131b62068c02c898c9d13371c2f68d131b62068c02c8bff131b357c2f4c5e9131936ce6d98c2308fe30c2741c1c117f139fe35e80ae9b7f35d45f9488187620d6c4404d579cd20ad45c545ed818202fc2fb85ec961307ec6b74b0586b625422f6c1bf0bda1a5634a82c105862d9a34acb81057e2ffa2f6ce7f036606fc0e08dc7034602fc05c80590cce17b45828b3117fe31046ab8077015e1af43be86a50d2a2e9414c81ff16b2052c73946959b8e2c1403b81a300b2355c05786bf0efe1b4c1ad816702d60044001850f1862308c7008ac51aea365461c45ed9cfe))) (q (q (ReplayFast.packedGroup 6 0x2de416085bb1b0a1c6c5fc81ab157d36161418b9d0bde034c75582c517812afe4c68c1a8bdf05941418c410c46186c33385ef01a2034c0648b2b17822afc6c88bf914ae2e741ad8c1b1b0a16f461e85b312bd36161378bde9acf2de462086230c36199c60d8cef8b8e30de2dd895e94af0b146c945ef850630a42f78a5717f12ffe6d68b7894af059414180a112c317b433382c91c020ea238dc0770bda016433380810f7e0b3c5bc8299075a0ea416081f5063a0ebc11b86f10dd61d943be86c50e0202bc17081a51782364459545ef82ca0a0c620848300ee01640d582c3015e1afc3bf86f70bde344c7418b9c8bdf05941418c41090601dc0d58059058602bc35f877f0dee2de42f78b9d05170d6c0fd828a8bdf0a0c0b28c41090601dc0d58059058602bc2f78601178117be35e877d0d620a0c03b82c51b260e5e7148abe850705941418a570bde0e5c38d80c901aa36b46df471b94ae059414185ef072e2e3c15e8db7035a01dc02c80af0d7a1df4358871b1b5a2eb43038e291b7d1c6e0b28a57050617bc1cb8b8f0bda0b1c74e85ff17ee359c5ed4397835a01dc1ad8397058e3ad41cb82c70e350e5e04185ed072e031c06980c901aa0314733848b0cfa2ef44b080d50bda020c06380c50916305c0698bbd161316cc12c8c3692c3188c30d866712c209642de439785760e5c38dccef1b6e0aec02c80af0d7a1df43588bc90e3618345f3825d18891c6e7148e66872f33bc2f68e9d1b6e016405786c30ed61c6c35e877d0e8e1a946118c3916120e5c18e898d0b5e092c0fe8b5915e700cc03145ef94ae0a0c0b285ef15e62ffc06980c901aa36fc1648eb297ff05941418a570bde2bcc04186650186118c1ee82af1b6e06b403b8059015e1b043b887371c9205945c7805917de37445b34af381061994061846307ba0abc30d86230b8e0a046db81ad00ee0164333838906b60b6457980af0192035470b8e670cfa25842dd8e0a95e7199c75386c10ee21cdc30d86230b8e36dc02c8b8118462ffc2a3842c8bdf0a0c2f68af30bde034406980c901aa36fc7598e9d1b222ca22f7ca5702ca2bcc2f78d851b6e01dc0d68b8f057a016405786c10ee21bbc74380a116cd36160508bee8bdf05946db8077035a295c5798b8f057a016405786c10ee21bbc35e877d0e8e0a0c2f68e9d1b0a2c2403b81ad057a016405785ef0ed93ac61d483bd17a5361675b8c168bdf1af43be86db0bda17bc5f78eb11b2215d4590476d8bda199c5b38d85075117be36287650eda0af42dd85ee9d3b020c74e4eb7857a17b402c866716ea2fdc0fd85bb075a0c7411f4eb18cce2fbc1d48d91075e07445904af382ca0a0c52b81ad00ee199c1ad8af31d4f19f44b14af395e6032406a8e6695e72e040fd82bb1b6e2bca74ec48b1b2b03bc0624bff8cce25842db8c4504de2f9a584c5410935295e52b8b091a2636b45c54b0982ca295c5c78db7035a01dc5848bff055e0b3c1628bef16ce2eb42dd80d313192ffe584816514ae2e3c14185ed0cce3aac5ff8695056e0b041d48b5f1b0b0ef45b14bff8cca020c33382990052118414a8db7035a01dc7534b8f874e2ffa584ca5717162c240b28ba516b60b045c9828301061994061846307ba365474e4b099b0a2e2252bc283010605946db81ad00ee01643328b0901860abc23183e714ae344c1638b8f170a00d40698dcc94af0a0c04186651612030c2318029055e199c52b82c5052e3ac475ac0d301aa3ace74f8d7517793ac60b286650506020c23183e708be36dc0d6807700b202bc35e877d0d4a39347588d7500ee016405786bd0efa1ac40468601154d3ac63358e91813a11ca726c0591c9a303a52bc16514ae2e92584c28302ca36dc0d6807700b219947558b091a262e4c57c80af1d5e159c7488b8e9d5f344c5cc8db700ee06b402c8af9015e1b143b2876d174a19f42f785b317420964756c60717093aae04185ed018e034c06480d50d3603142458bbd1b262af2584c16507121a543328283010636dc0d6807700b2199c05786bd0efa1ac45848a57052a0a6401484611d4f016405786bd0efa1ac4046809d15422ad4740c5bb1319295e33e81650c36188c2e38b9316b616ec52b4b09810601dc2f686650cce2e9414c802903fe11845ac8d990066022c56242838a1e2c24753850f1d022e5c0b282829d53138c09f4e8182ca2c2428782c5177218046184b0982ca143c6188b09172e0af46db81ad00ee016475480af01a2034c5928bb91b223a045f94ea982ca143c6188b09172e0af42f686670d821dc4377828317e60eb418e86991b5a2dc2677c67d19dd302661886230c36199c6044b0982ca143c6188db7035a01dc58480d301922ee46c98ab89d4f392c5f94c098b8e383c4b04b0980b2199c04087bf05322dc40fa82c11c1e35ba34cc0591ac90a0e7408c3082cb01dc02c866502ca0a0c34c808309263a6c2318c1b173a0f9c6048035161230cc6ba8abf01923a8c15782d516f207ec752c28500c6399635486f8961301dc02c80d508f217dc15782d717f206ac6e646998506059403b80590d32123c73282af05aa0b445bc8b0917393a2602c8e889ccb350434cc283185201dc02c8c3301aa11dc34c80c3055e0b5416b82d116f22fe45ce81fb03563a2234cc6990bed376e23b80591bb538e602c842e8d33) (ReplayFast.packedGroup 6 0x15b427180591bf20f741f18ecd1c1e10ca766c6651d97020c2314e49855e0af41608b5b16ea02046ca4df9890e39223b6c7031d7635ec5c784870cca05942f685690ade01dc02c8ecb1d921db42dd8ecd16ce0af46c880af034a2c323b6c0591d76059433285ed0ad215bc3818d7b171e3b24243861b0c46171c03b876d1bf13b3633286671c1e16ec041846316b600a43fb4ec9890e3b2435e4ecb8e063aec6bd8b8f090e19940b285ed0ad215bc2b684e300b233b61f18cec9d931df43a3849a8edb058c05782af05821db2763c6671d813aee3818165092a123475d8bf7014217b406186670e0605942468ebb17ee0ea41de8bda9d8b36b4761c60717593b066fc85e512c53a9636087710e6e3a946ed4ebf9b562fca75dc70302ca12542ff8b8e9d6f37e4752c5bb0c0e2d7a5a4ce7d1692181c5dc4e7d856e0b045af4abd9c1e37e2359c02f07c6022435a86b30ee21dfc39b87490e351c0e0b286650e06034406a8abd1cf939d62468c16957b059438180d10192035454d807d01a633bc603835b018e17b455e8d9915f30b1c0624abd82ca124457c4a9b8cca2af46728a9a9b331994311861b0cce35ec2e38adf19ca2cc461b8b0c95bf2b7c61c4cef8cca2c4c6728bbc980f19945848ce5161e295c54d4b09957a295c5cc4ac5974a295c5624af98e06035406480d3014e059402c848d092a2a7c6138bbd157a0f8c52b8b9906b62b7c70b877f0e6a2c242174adf8c46186c3338cef16e91c0e0b285ed0cca1c0c15d835b1d7612442b48e7515be2be475e8eb7180711f47008c2295f3020c33281650922118c1f38c0300ee2db40fd803500b23a9256fce7502ca3aec24887030576121c23c8af91c021bae04186650922118c1f383dd004e1bac6ba8ce50cda19ac0b0819c8dd70aec03b85ed00b22dd460381fb006a018c352877d0d1e1bac00a8d6501ea0c7456f813902a22f6a57cc0830cca059424885ed08be01dc0b0866d0cd6366457c8c389d7b020c332846307ce117c1638e9d018a038467b4ebb82ca39d47598c1302ca1c0c73a8eb306b611dc23a8eb71d7335ec6d94eb7871219b433286690cce305c5da8ce516420f5c75ac3b1127d3ace33285ed08ea15a42b781ab00b211fc23c8db3184e33946a08b250596052c5dc83b11d5b019c71081d29d570b1c2fb4e9980b23a62753c0591d07001c0314e758e060aec03b81ab00b202bc733c6bf0efe385e37b835b057601dc1444c0f892a380254fc48d092a30e238dc0590cca10b473a849a8e0706ac0b280770cca199c38d80830922118c01483e7153e3a8c74d8299058a303c6118bb5180611f401a8e170e063a0a607c48708f2303c7338e4d006a25ec0454ea38cca0584336866b172611e45cc8e339aea2be6672819c953f19942f684910ada138c041846307ce0f74014838900b2199c54f87bf1d360a6434a82c5015e1af4360877d0ee21a9439b8e4d1d4e01642164a9f8cca1244041846307ba01645c98e490e6e1dc436080af055e3a8c57c471b82ca1c6c6d98e33058606ac0b2807700b202bc36087710e6e2a7c6898b9717262afe68983e31c92123455f8e6b9d5a2e62724c5ed00b219947354abf9a2612345cc8ddb0b6609645d04a9f9c660b0c0d581651c922a7c55f8165035601dc1618059015e3a9e35e877d0e022ed4741c2c30cca0b841d886071cfb2c846728c16957f0b0c03b81ab00b202bc36087710dde1cdc35e877d0d4a17b45a48b711c1e08e411e8013000a0c7455f8434969301dc02c80af0d821dc439b85ed0cca0f8c5a48af3018639ae2b684e308592bce04086bd0efa1a9402c8667053207fc5798b3496930f8c0408059015e1b043b887370bda199433385bb086a138c2b680c3053207d46b74a9f810201dc02c80af0cce0b145818a57053207d454f86bd0efa1ac403b8b49156a00cc0434a9f80ee016405786bd0efa1ac454f80331cd639be02c8d92953f1af43be86b100ee38a454f4e49858601dc0d58059015e1b043b88737172e2d6c5c985ed00b219941f185bb086a376c2718b99091a15b2719c1650e3630c46d98ba501021efc1c48695035601dc02c80af0d7a1b043be87710d4a1cdc6118de787c602042f680590cca199c216806309c600bc019856d158a2d640618de69c171b043b886ef0d7a1df43528ba501021efc5c083890d2a17b402c86671cde0b140fb8e73053208dc0a18025063a04e238dc4950e36380616a85f68e370a0c6c2871b1bbb37446098b9308ee3a5460b4dd188fe11e45cb8e95184d361615a82bf16bd1c6e24a81ab00ee016405786c10ee21cdc377871b17262ffc6b4c2d11ce12ffe02c866716da2e4c04082d11bb91c6e33285ed092a15b427180590bde0f8c21645ef972e3a545a64283892a35ea0b2c165050617bc60d871b1b0a0e5c5fc8bff034a35a25ffcc4117fe0af4243807700b236fe0fd8d938b7635ba1cbcd8500ee06ac1ad83969b0b032406a8e7c872f310415e8c1b090e016405786bd0efa1ac46c28bc10c0e30cc6ba83969b0b310460d8487057a016405786bd0efa1a9436087710e6e1bbc6c286bf0efe1bdc6c98e390b66096461e4d93857a38ca6c2cc41057a306c24385ed00b22de40fd85bb047e10bc219831d000e2afe2718061028604fa38dc165050631042f78c1b090e020c03b8b9d0f7e)) (q (ReplayFast.packedGroup 6 0x19940b0866d0cd636cc7198c1688bf199423a85ed0ad205940b08667090e36cc61c808308be3a7425182c51c762512214c4291b6e310424387d4885311d46bd423f847e022c21481ab00ee01642f68d7b0d2a02bc36087710e6e380c6fc86bd0efa1b6c33285690ade305c6728b211c1f052c0e64e038cca17b42b684e300b23aec611442982ca1994311861b091a125454f8e751daa2dd211fc08b02ca17b43328667047e35ec2148b7916ea2e0433e80ef12b21fac062835b1c0510a60d5807700b208fc6bd8695015e059433286230c36171c3ea8ecf1c1d08fe2148695147606ac03b8059015e1b0c3b5876102ca188c30d85c7047e2de45c08dc589ce154a11fc1ab00ee016405786c10ee21bbc06180bd02ca19943338e830b76255451c835b072619f45ce8dc5047d3a0e0d5807700b2383c0574b5386b6255a214c0c30356022c03b80590926123c6138b75182e0f8c15f8b5281173a0c2148b670116059476f8d7b171e2fbc770c6650c46186c76a4edf82ca01dc24a849117de2e3c5f985bb07c62a6c6ed4edd8e6a3b6e3bf8740885310a4741c47508f211f46bd8c228853022c2148d7b0d2a3a0a753c081058a0312741c6650bda01dc0d58059015e1af43be87471d0615a2740c08308bd1c6e02c8eba885306ac045807700b212542488695015e1af4360877d0ee21d1c39b842916da2dc41f1871a885301dc0d58059015e1afc3bf87410d7a1df43528495092205942148c131d4e1132214c0770356016405786c10ee21cdc35f877f0da61af43be86a502ca17b4214835b1aa335440b6442980ee06ac02c80af1d02382a045c42901162fba76cc47b1835022e045842902ca35ec3ea4e6d80b202bc35e877d0d4a018c0028d6e811710a45f7842900b205940458a3a9c1f1afc3bf86d30356059403b8e0b156b0d6c0b545538cfa154a51dc1650fab199460d8c230bdf19f451d408b835611d403b849318262db415f80af0d7a1afc3be877f0d621bdc3a0844d000e39b45c98a5701162ad2214c1650cca188c30d85ef1af6171c214846396ce3b3c5c744298bde35ec34a847900ee17b402c86650c4e186c0d580af0d821dc439b8ebb09c61f54214808308c6009c0a0813b02aa0cca214c6c10ee21cdc35f877f0e82186c31185c708f2059403b84291c72383c76c4aa196b6295c5504ed989ce3102214c66507c610a46148c310cfa28e23eac4791af61b043b887370d7e1dfc3a086d3035605943328b050faa020c23183dd1b8638e23eac47902ca01dc3ea8e391c1f11447074b05893219a4335858d02ca19943338c411662382c2ba8b048fab059403b87d49d7710b421983dd07c63b347078c308bdf059433286230c3617bc5b38ebb1daf2e3c76ac5c71d9f16ec51b4ebb818611e40b2807709262fcc1f18a9b159b38f46ed4a9b8e6a1db63bf874108991cf65568a57171517be23c80770bda01640d585ef0d2a02bc35e86bf0d821df43bf87710d4a1d1c36987371536138c3b6873d028605340308007006238e457485bb15991cf639e8e838ade126a3b6c16502c217b4336866b0c4e186c3b6814102760ccc0a8819a95371b043b887370d7e1dfc36981ab08f2059403b8059085a1f5600881688bdf06ac23c807700b217bc54d80af057e139c5bc473d816e189c30d813f03e60f2c19945ef892606ac23c807700b23a0c05782bb057e17bc5ad83e314ae10b4550873d0faa38a2741c0590d7e1b043bf87710da61cdc381842c9537124c06184790d7e1b043bf87710da61cdc3818e3d1c711db60d5807701e605a2381c1ab02ca01dc00883e302da0d6c2f741658bda0594381876d018e034406980c901aa3afc6778a9b0592364403e8b290edf1234062476d9d9e1db43b7876d1d0605942f68ebb0e060584336866b1b323adc16480ef1da7031403e819c9d9f3aec3818b8f1d421db2741c49902ca17b475d8e830eda028475bc6650ad219ac3348d910b211db63b6870317dd3a0e3818ebb0eda3a845f7476d82ca19942f68ebb0ada138c381807700b21db475b8e831c022e3c6d68487175a3afc15b81a502963b2605786bd0d821df43b886a50e6e0184003842c9d073adc3b68ebb0e06059403b80591d062e3c2438df91cfa1cdc3b886c1015e06940508ebf8cca3afa741cebb1d6e3a5c741847f02ca199438181610cda19ac2fb82d717ee3b167198bf29d073adc0b286650bda3aec2b684e300ee016476280af0d7a1b043be87710d4a1cdc741842c9d8b1c0c0b28665034a17dc16b8ebf97ee339458c4eb78eda3aec3818eb71c023b145c74eb788f21db433281650bda3aec2b4856f0ada138c381807700b239245c78e7d1d6e058c76480ae9d6f186c31185c71d6d392623c80590bee0abc16b82d117162d9c0fd8ced085a0f741f18ecd17e533b639d87650de2395c11c476d8cca05942f68ebb0ad215b4381807700b2199c3b68ebd058e33b46cc8eab171e36cc72482bd1da202bc7678ebe9da3199c0d28dab16313b3e1f184e300b21b043b88e469c93344c3338dab171533b63b682c70bda19940b28ebb0ad23af438186671d7e016475d81650cca17b42b684e30ad215bc23c8cec9b3319946728d9117ed1db63818ebb1af62e3c24380770bda1db4724805902ca37e439b87710d8202bc0b181a51b3137e624386650bda) (ReplayFast.packedGroup 6 0x16435984930152344c061808b00ee01645c58b85056a0ef2054c08b01521a641d381ab171e181c5d6805916be2ac42dd869c874f022c05480a1011602a434c83a7050201dc02c80af0c36188c2e38acd157e2de45b38b8109220d6c7528abc959b0a04045869902ca2afc5b38a9b17012afe03b8059015e1afc3bf86d30d7a1df4352816502c239b403185bb00062e3c71d816c8e672eb454d8bc88d331a5473e8094874f19b404580c3017a199c24c80a908be0a5414c81ff055a00a403b8059015e1af4360877d0ee21a9439b83a70d32125c5a48de718611a66332846108d2181c726445f9cd62e921d3cb5f1b362f240fb8e6e8153030c04585ed00b2199c24a83a7015206b43818b7917820ea41d683af063a117c72d8b9c88bf030c05e8667053207d468a43a7892a022c03b845f074e2de45e082b3157d0e9e04583a705021a6471f82b916bd1a661d385ed0186199c22f83ad063a124c03b8059015e1b043b886ef0e661a645b8473380ee016405786c10ee21cdc56643a78cce030c22f8493017a022c03b8059074e0a640ff8abf160a0acc5b88b350066018c352877d0e662b32582c0c3011601645dc8d9b07c600cc03186a50efa1ccc273842c957f030c33385ed07520ebc02c80af0d821dc43778d5f156317b40618667075a0c7405e8dc916bd0e9e5c28b5b05660e9a22fc493018602f4045807700b2199c558845f053207fc3b68b67175a2d0c1598b1c8edb1264045816500ee01646c28b4d015e0f8c3b686be9563124c061808b00ee0164359ce69077b0ef4057445f8186022c03b8b8517162d6c15a83a79c7a39b2045c5ed01160b1c1d3847508be1acc2fb8db70fcf1f5460d46b388be11d4163847f090a1acc74e8eb88d6719946198c271d7a15a222fc4750cca11e423b8ed90ad23af460943a781160b1c2f683a708be06ac7688d911b321c0a22fc08b058e17b43338dab0d660e9c04582c71a2605942f687b70fce2fdc077845f01891fae3328ba517162e6433e80ef0fd603123dbce7517261edc5f78c1b15371994333835b0cfa25623dbcc23091e305a359c08b058e17b43338dab074e022c1638d1302ca01dc2f680590d6617dc6e780af0d7e1dfc3a08abf156201dc02c808b1a260b1c1d386b30bee373c05781650bda19943338a9b06b625643db867d018a03bc61c46b3874e022c689807700b21acc5568dcf015e2c145fb848d17f12c1635f877f0e820e9c556808b1a26059403b8397091a12442268c26955b12542478c328d670e9c04582c71a26059403b85ed00b21acc6e780af0d7e1dfc3a08aad157f2fdc74e8eae955b01dc02c80af02ca19943338b531537059433285ef1c151ace3328667091e2fdc5a98b98874f022c16380770bda0e9c54d81ab1da236440758703018a01f40418bef155a1acc5f94a9b9536022c55f8bef0fcf344c3f34abf874e022c689816500ee17b402c8665160a36546e780af0d7e1dfc3a08ab117f211342b48ebd17e52ac636087710e6e1afc3bf87410da6022c689816500ee17b402c8665072e15b42b484e31d7a10b455f801115610e5e0b28077173a0e5c2268c28960b0e9c0458d1302ca01dc02c86651b6a373c05786bf0efe1d04582844d17e6020c5f54b05874e022c1638d1302ca05842f686650cce2c1407580c50f6e1fac33e8e3a960b1b0c3b587610a7a022c68981650cca199c582867d12b215441ad8575161d36d61d38d959d56022a1d3c3a71537022c2f682c71b69253e332866712b225442a1894e92c306ac5f743a7874e2fbc0458d13074e1f9e0b286650cce1f9a1d3c08b074e06ac54d43a78116344c1d38dcf02ca01dc02c80af12c21afc3bf87411b2a2fe42488eaf97e611361f1844c9b2b022c68983a71b9e01dc02c80af0d7e1dfc36986bd0efa1a944b081651b2a0d6c741c16d0006018a6cacd13173a124455fc6c10ee21cdc6898e0b157e2e5a4b0c3a70116258454dc2551799258603b8059015e1afc3bf86d302ca2ad424c8eaf01150e9e0458d1302ca199433384950e060e9c3f4cbef0fcf2d4c5c94703835606b45fc43a780ee016438180af074e1f9c15d8bcc8fcf022c68983a717111c0e249808b058e0ef671e823e874f0954045423f8d821dc439b86bf0efe1b4c6ed8e390e062fca045c5ed011608fc23a83bd1af60b241d38487182e3a746d943bd88ea126423c8eb71db108fe04582c90bda0594332823f12c20ef45ba80ef0fd203121dec08b0cce0b242f683a9077a2f4c4b0823f0116199c16485ed07520ef40b286650c46186c6bd83a70b8e16ec5ed87e71b29258611f808b0bda126475b8960847f08fc0458667059217b475849619c6612646c8866b0cd2163454d89609c6717b4164866707520ef46c88b16953705943328a2f8aea28ba11fc08b0bda0b2433383a9077a364411f81a5162d08fe11f808b074e199c16485ed07520ef45b185ed01160b2433383ad063a01dc02c82c10b76248a11fc5ed01160b2433383a9077a123c11f8bda9247248c057423f8116199c16485ed07520ef45e9808b0926199c16485ed07520ef471e8bd707c6376c0b280771535022e11f8165011635ec701c42917dd117e33287e888532e3c7708b668117022c11f8bf716ce059433286230c36123c76b8bee847f022c0b2823f08ea10a46bd845f0fab)))) (q (q (q (ReplayFast.packedGroup 6 0x19b4334871b0d2a0f4c1a88813027203dc0a48ae08e370d6c0b2871b16f115161d3835b0cce05943328959012a15144a88e37011619b433487d51cba1a523eac1650e3702ac056816b80ee016418e8d650de21d9436c816a8dd71c041d3809502c219b4335866508fe12143758ec517f11bae04a848508fe019c045816506b61c6c3758eb28e370a0433686650cce30a46ba82a911091c061d3806717ee305c04a84751c02019c23f8485184e1bac6194553812a11d4700808b175a0e9c2a98bb48d2b23cc47e4553812a019c045847f090a2ee43758bc0874f0254033808b02ca0e9c6db83bd0aa61a5424387e68d670ec447e46958cda1994313861b0cd22e3c5d28c4101021efc67283d716620ec40a588fd10320d041994553812a36dc0338c391866118e24387d4877b374c5e443a7812a0e5c5c984851ba23a8c5ce439788ea3a4a11fcbbd170a0b447424095811608fc050823f05ae019c2f68667075a02546a0832f16e9025604a8397056217b411f866705ae0eb418e806700ee01646b286f10eca1b1405781ad155a17da1cbc09500ce08fc16b8e450bda199c1d6831d07520ebc02c8b9901021efc14c8b7503ea0acc68a423f812a019c045816500ee01641d3823f1a26355c05786bf0efe1b4c1cb83bd17de0e9c34a43bd80ce0e9c03b8059012a022c11f8d131aae02bc35f877f0e821af43be86b102ca0ef45fb844d17e635d474743bd872e019c1d3807700b20254045823f1a26355c1de4397847e344c5c48b93047e344c0338b991716118c5d283a700ee016404a808b1aae02bc361876b0ec21afc3bf874102ca17b433686650cd20cac47988fd07ae33941cb81551d52154a231c067074e01dc02c8095011608fc6898d57015e1afc3bf86d305aa118c3598bf7091e17ec2d7898d17dd1ace0b2869580ee2ad2231c2d51a262e6424785fb0b5e26345c9423f88c62fbc2318b6d08c6019c1d3807700b208fc34a809502ca199434c8dc318451a6605786bd0efa1c04491831d11e60b82231c067074e01dc02c823f0d2a02bc36087710dde1afc3bf86d308c61a641ad8b671d0e2e3a34cc16500ee05aa231c61b047e188c2e381650cca118c0b28067047e0e9c03b80590d2a02bc361876b0ec21b043b887370d322e045ad86b31bf237145bc46b381862bca34cc067047e0e9c34a861b0c46171c0b286651d9e0594033869900ee016405786bf0efe1d0435e877d0d4a19947268567089a30c234cc61b0c46171c3328b751d9e30e211fc067074e08fa1dec0af0d7e1dfc369816515690e9e0d581a51d7e1c0a11fc23f074e022c734816500ee016405786bf0efe1b4c1de8ab516cd0ef636087710dde123c02c8e58874f022c734809500ce2dd45fb81fb03560ef211fc23f091e3a5474b8b8b03561a6211fc09500ce199c5ba8b9917ee0afc04082d1053206ac0fa83bc812b022c04a80a1012a019c0458e45177902560458095176902a62df8a38812b022c5d681ab00ee01640548bc9058602bc36087710e6e019c0b2823f1a26025211fcbc9177a2afc2468df88153022c5da808b175a06ac0338bbd1d2a02561d38b8480cf019c23a847908fa308c6018ea108f211f461184750bee0b445c985f102ca1994311861b0cce2fbc2e1835b0bae2512033c0a9012a019c11f43bd80ee016405786c10ee21bbc0b28d5f046e0c74479423f8c0e308a054c08b00ce2ed204ac0670bda199c04a82d7075a02a41938bd28153022c5da8ea10bda199c16b83ad063a01dc02c849516da306c15981ad1afa02bc7128b92812b019c0b286650cce025468987e8812b019c4b08067015208fc03b83bd16ce3a4c159809517150ef603b805900ce02a415a80af0d7e1dfc369823f02ca17c41de835b02da003c74c8b6c877b019c11f85f10b5e01dc02c80af0d821dc43778bfe847f01dc02c80c3092a1c0c5b68bef057e02bc36087710dde38f45b680591ac22ffa054c08b176902560fd8e8880cf022c0b286650c46186c11f80671b5a02542e386071d9e2d7a033c08b047e05940338d130d662af411f80671a26059404586b3156208fc0338d131b9e01dc02c80af0d7e1dfc36986bd0efa1a940b2808b0d660ef41ad895680cf022c11f80a902ca01dc02c869500ce02bc0d58ec3171d019e34a85ed0cca1af4360877d0ee21a9439b86ef0e36138c2b68abf0c0e138c2f680591702018c0338005028608dc18e813e957f186c31185c70cca2eb45af8bc917821db633e85bb147108fe0548ea1015238042f68665047e06ac381856d09c6392211fc08b00ee17b402c823f1cd202bc35e86bf0d821df43bf87710d4a1b4c39b86ef12ae0d6c5b38d6500c6019c18e800702863aa421643a780ee01640458e69015e1b043b887370d7e1dfc36986bd0efa1a9414081650bda35246a8423f81160e9c11f8d8505662d9a11fc0a900ee016405786991d360b44738823e8d3301dc5ad8e571cd90e9e0458bad170a3a6c3b640a9811605940548d13074e36b43598699157b06ac558469982ca022c0548d13074e36b43598dcf00ee016405786bd0d7e1df43bf86a50da61a644ab835b1563181c5c7495782ca01dc02c8e828d6719943338d4912ad1a665c283bd8c0e2e921d3c0a9018617b43338495074e36ac38143a78152030c2f686671b56124c061808b00ee) (ReplayFast.packedGroup 6 0x2a6c2268a6e82d719a4335858d00ce19943338ce1151a2a24532857512a1022e04580670795022e045816b018235ec618866d0cd606cc0e08c290cfa30241ad8b97089b295c0ce416b8c36022c0608d7b0cda189c33481b303820a0c136833307aa058e39e86948117261c045861b00ce29ec0b1866701020b1414c802514ae19b433586270e05022e0d580770c36022c6d98ddf0cce058c04082c50532009452b8b030cda19ac313844d0dd605ac381c26d066604e40a7819e8dd703bc3b7444d8116199c0b18081058a0a6422682838c36188c2e380670cca29b454a8a8119c21db4546408b8cce058c04082c50532019c141849501161134530408b82c60a0c24a866701020b1414c80670116113453d4283858a17da045c077011602540b18081058a199c14c8a5716060a046ef82831bba05ac226c0250c4e186c312826d066613bc0a0416b80ce29b45448a6914ba0afc01c80cf1bfd058e311861b0cce05ac045824503562d9c5c785c717de380c2dd816312bd022e2268af70506022a226c2830e050f2e53d826d179905ae6d8871b089a09140b583ca8bdb2fe458c866b0cca19a42c68a2f17ed0f2e2f686650c4e186c31283cb038a054c3ea84e309de33941368271066604e407986eb06b62e3c3df8ebe8dd736cc6ef87b702ce1b543b887371d76307c3018c2288530b9c06243cb8c36188c2e385ed01ce19b433586650cd20f2c5f98b6717de2e3c21485bb0a1e1fc45fc80c50ad216446fa8df70dd606721e5c35b0c36188c2e3866704e20f2c4af8e1916da16cc5be43cb8c36188c2e386671702308c62285b712bd05ae226871b02d617b43ea8153016e19943998ce50ab607cc1e582710c36188c2e3874117ee2e3c3dfc60317f91d06333835b1d822f9a0b5c71b089a17b423a816b1b621ccc2468ddf0e822dc460987e71b7e30c23a0c44d1b621c6c2f687331bbe123423a816b0e822d9c5f787bf171e0f8c2dd8dea8e830d6c3a087b795be305a3a0c35b0c36188c2e38ddf08ea199c3a08e1712be1dfc35f80af01b22c342dd8b208e8311d4313861b1662036405786bf0efe1b4c0b380f301ea2ba40a7874102711cce24b849904e21ccc5f98c2918620d6c33e8c088e671ccc5fc835b1acd1cce30d86230b8e143c3db8e030cca199c1ad8a9b12aa2e042db8c448bdb019c311861b0cce29b453d8a9506b6171c61b8a80889b35ec16580670c46186c2268a6104e21fa2226c4950bda019c30d86250e6611343f58a8c8e67019c30d86250fd62a12226c4950bda1c6c0b58db10c361894226877f0e6a1ccc3f5c4ef0fa91fa62e185f28fab054c313861b027e1d0613683328e67143c6ef849508ea0254033866b0cca19a43338a7b15020d6c1f189590e66161c4a847338a8610b2226c50f08ea1d04399844d17dd1cce24a86f70da60d6c399428b8dee019c536828b14f517b604a816b0faa2bfc57580d90bda35ea3eacd7b012a1c6c0b584950bda1efc3f387d51656036455647e7984e036459247d586b619a4335858d0c36189428784ef129d1efe5fb80d916311c6e0338a6f04da2e22375c4a305c6027a0b5c16b05760ae45b3416b82d62e2a2f6cddf092a11d404a8db100ce02bc2f6871b0dd61efc530826d15e91efe23a8ddf015e1b043b886ef092a019c3df8a7b16ce2fbc1388d610b6e2ff23dfc31d00ce1a54670826d17ae1cf62878bde8dd711d46ef80af0d821dc437780bd05961bac57e8aec8dd711d46ef80af0d821dc437784950c4e186c37583331aca2d9c5b88b790a1e1a52399c73305091bae23a8ddf015e1b043b886ef0d7e1dfc369849500ce1bac1ad873304da08dc5364733801e07ec0b68b710a1e2de238dc6690cda0f54165826f0e032b1c2f946eb80ce09b453d45ed8d861dac3b08475172e2bbc5c98b99173a2c3c287857509ce153a2a9c2d31b55151623f8bee874f0ec40e5423f99da10b2033c067048905ae15f8b5a82cb365c3524095891e35ea045c1af1b8e2c02033c5ed00ce031c06980d50116025474f8bbd00fa0284052c2d71c810256045806701a238ca045c06701aa034c0688165011602540528cef0e662f02052c16501161994311861b02d602945c78bef04b22ff42de85b3146d05ae0b2808b1c060296333866502ca2d4c04ac06701a6025404580d501a233bc0b28e9f00fa2e143df8abf176902562f6816500ce034c06480d50116025406886230c362b14603873d014a344c1638b9d1d3a1fac3db8259174216f42d98e8a814b019c0648aa101a20354603808b158a059404586230c36171c51d85bb0cca28da04ac6650cce2ef45fb8b531611022e03380d501a605942f6866d0cca19a4333808b091e35ec11f8bad06b6025434a83d306a2204c09c80f702922b4204ac5ed0116123c6bd806701aa034c11f8bad06b605940638e9f00fa031416a8b5f014602940b5408b80ce035406480d302ca2ef45fb8b0906b6022c12a8bda81170b2c33286230c36199c71e89550b8609bc5ed40678116019c0508067012a11d4750406782ca199433383a716a6019a231c3b11275019e04a85451b6e019c5c7846317f1151604a854505aa11d42fb45458dd62fbc37587010aa60e9c04581650cda1994334866706b6151467283d712760ec459045458a8a199c3328165074e0d6c04a808b0bda)) (q (ReplayFast.packedGroup 6 0x71a2a8cb311656143c3f38273165d0b66334866d07ae0b6402d84830cd219b41eb81c70762188c30d85c7183615262dd898a85b3035c02d8d85035601dc6208db70a1e02bc3f386b30d820c743b886ef04ce08dc0fb8b58852f019c3328a9514ca338454683b10cfa25f214ac6690cda0f5c6c281ab00ee019c335866514e62d7c58983bd1792016c0e38bc1052a0b642b48591052e2ed42dd8dd908c7378c11c42978102199c0fa81f7052e0a7c59e423980b608e216cc05b1626020433380c3091a0a645de8bb503ea03646c9429580b606ac03b8665154e032c05786c10ee21cdc14580c31bad0a2e040866d0cce367414a41c79b0a06ac03b86650a1e19f43f3897d02ae216c0e481c70aa202bc3de8760850b19a4336808b07ae05b46c281ab00ee0b64142828b072e3a3403e80dd018a12346ef846306b61edc733892288c737bc5d2439780ce199c53786f914c90a2e04586690cda0f5c3b68462850b36143338b5f170a35245e487bb12c624fc1c88e170efe1bb47138bb482db019c0b682d105160a143808a85072b09cc5eb428b82da0b4471842858cda022c0b6808105a2199c14a829903fe0ab414280df1b0a06ac03b8397018a123c24a8ddf0e020a2c1ca82730e7a1f9a1cac2d100ce29b46708daf1c7a1a62145c06714e60e545e0428582da022c6c281ab00ee0a145b88bb9164a016c1d880d7072e357a142c08b02da0b44718866d01020b443338295053207fc15681f51b0a06ac03b8067072e0a1424a80c501ba0a2c53942858cd219b41eb8d85035601dc3358665050a0a2c06e80c5091e16346ef854916ea2c343a08b788a9301dc0d58d850f7e1b043b886ef1c7a08e21cac50f04e61f9a145c06714da2994709805b0762357a142c0670cd61994334866714e62c4c5e080dd0a1e0314247858d177a15d44bc8951071e28ca0b6c781011636140d5807700ce19b4332816d150a2dc45cb805b03f60d6c1ca8285051612542b48ce511fa0a941338bd68517019c542804306b62dc402d8bb91b0a06ac03b8c290a921dfc35f869b184e0a2c0ae8bd68517123c072828b00e51a6e06d847b015d152603b86d303121c6c56d4285972e2ee433686650cce0aa455c80cd110a0a1444486f70efe1afc057854918523394613847918250e565cb835b177219b4334866707ae3ad4592428b8c46186c381416d8116188c30d86c5091e1a6c07686b10fae05b4021828b0fce0574399428b86b619946728d85035619b4333850f16f2016c145877f0dda1c641ca86d717be20646b246d786b6204a1cac66519ca36140d5866d0c3619a431283af07a60e540ae831d1ae50a2e03b87ea82db1994672808b1b0a01dc0338a6d19c2016c0fd87e7051605543bf86ed0e3205b4704869482db0d6c0d58077075e0e5418e813901e605b436b876b0df60a123ebc35b011619b433382a9110d1f5615288848d6303b43328ce5091e36140d580670c46186c5378b8516b62e7402d84810a1e1f9c0ae86b100861cce0398703887a23ca358c0771546033405786bd0d7e1df43bf86b10da6033403b81690006021a34dc08b0cda19a433383d70d362d6c5af8b0d0df30d6c75a469b8cd219b404583d70d8a361403b866700b61a6c381835b03f61ccc3ea87d710262c5c14286f90ee21bbc11b88198722222413382a49027199c49f47d78cce3ad23eac0670cce3ad4532473381161b1434d866d091e19942b48e8d01c601f40338a7300862ea40ab807304ce128c152809e8e07199424785690ade36145c28b0f0762035c0d5807703a21b843b586c31bba02ba37ec6c3015d1a6e02d86690cda022c1eb866708c63a3434d835b0e061bf42878eb516551bf602186130cca188c33386fc8e07010c30986650c46199c5e0850f0dfb1f9c0ab8ce304ce16ac4a9469b810a19a433683d7093236140d58077170a2c3c5ce869b01ae1acc24080af063a1b043b886ef1671118e03386650cce29bc5398a6519c20d6c23146c5811619b433287330d8a2d6c1ad87030dfa12542b487d511fa0a941338b628fab19b43358667055211bc44146fd96b60d6c40c8b788d8b022c3998d85035601dc336866500b61c0c3ea84950ad2204c3eb835b03f623f4152889d050a099c37e87650d8a2f6c491c4771c3d23f6021807d01ca19ac311861b013e07942368073087623ce2e185f0913b19b4152826717511f5e24a86650ada138c6c281ab00ee2e145cc80db0fad204e02d866d0cce0aa4409835b110d204e24a86650ada138c6c281ab00ee2e145518b99019a1f5e23b80af0d822e4c3b883e31c8d1f5602d8d8503561f543eb835b103230cc23b8812903319ac30d86690c4a143c2778587129d204e03b8bc101b602bc35f877f0fd71b4c0c4871b15c11f5e5c28b9d1732143c3f382730c1a2e823eac66d0cd60aa423787d506b61f5a3f4c50f11091f9e33686270c3619a419983d30d291f5e33388828fab19b41548665173a143c44e470381161ccc33586650cd21c0c3b647bf8f7e2ef45948c3301ae398a3dfc477015e036c06c8b128edb19b4335861b0c4a066c07b814f1b4d1d061d8850f0aea25e2399cd85035601dc0338a6d151229bc539805b01b611dc1ad81fb0fad1c6e07a81668e0712542c885688117022c122444d9a2e31121e5c0670cda19ac54a8ce1151a) (ReplayFast.packedGroup 6 0x1a3e347801480bf034402c805e87b306941ec46919c96360a33ec6491a8912d604084b48cc718c433146618c6233e232fc63119f519760768cf288b7020c22d409f80fa027a2d3c6330b4d0c5e31b8316863318dc18c445d81061172230c08308c10a66040829885230204148429381020a4a1b6c66706d9196e318865a89b718d426d45238cca148a292c6650a49149e33285268a43199429045ad8c6616b22d4c6330b5116ae31985aa89c318d427044dd8c6a137226cc63509b1137e31a84de862b18dc18a431b8c6e0c6a189c63706251896318865c8bdf18c433045ed8c62197a1b9c66706e50dbe333836e86d7199c1b540af810202ba2f4c1511bf9171e31b8d0a80cf019c54a455180ce29ca2a4c06714f515160338a9088bf06cc0aa813880bf2bec02f444d836605346bf43d980ee1c6a1e8c5771d590f2e23584ae877b1a3433d41998366054c09c4197833219e40cb439787060a921cac6490cb50e3615a80d707620b8216fc57f19f90b662b4856b0986149a14bc6710cf20f4a142c3d90ce60f42141c71d0e8909163be86d0810f01d40668039010d08fe013842482c701fc0de86ea8117371c04540af8cce1fda054c06714ed022e033808b0152298412d8af48153022c03380af015207140458d130cda058c11f824504be096c12882a517ae0a0c60782850cca33941c68be6850b2f145e4860319dd0a0e1ad86650cce1fa45ef4245847e0d6c0b180a90116344c033824505060a141278a76850b19b433286670fa90a0e0338c0f19c109160338a730cca2a5416f8ce5050508fe0458d1300ce29bc12d8b8882c7022c12b816282db06cc062416b805210920b1c06704aa29da054c0a90116019c057ca7b04b62f32054c6690cda02a41eb808b1a26199c0578bb9164a1be45cb40af811602a4334866d07ae02bc0b1816b047e37d40748d130cd6184c3138625048a01f412d825106260a9404f846b03360a1403884d902d90a16336808b015219a41eb80af1bf605aa122c35b1a26188c30d825f0b7a3b1c33682a90cce2f244408b30847f344c5c28ba504be37ca0b5c163011602a4334866d07ae02bc689845f06b6097c12d82510c4e19b43098313054a19a430d865d1bea188c2de816b01ba01f4336866b013e11b40cd8df700e210240b6c0f7025105ae31186130b4e19ac2378ec70899058e04582d5015219a433683d7015e380424a85f30492096c0b140af9a26019c1cb8a728153022c03380af0152022c12b8067152a019c6898a6f06b619b43348ec704aa09241ea82d88153022c1638e2f0116019c05480af84ae29ea054c08b0152095c1e540a98116344c04a825700ce29bc1ad816a8117091404580a917e602bc0b681c516ce2eb40338a7b050a06dc75f823f1686099c5e6423f8cca12542b684e308ee0acc02d81f717de0f8c11f428597f2143c5e6806714f6184c311815d04ce0a1414a85ab1d2a19b433282a511710a560248ce2850b2fdc5d6806714f6183434840af8152022c5f980af02db019c53d816d04e62f320b6cb8f175a18145fe40af979a2eb458c8b6702da15140338a7b04ce2d0c0fb849501ae0694159805b00ee35bc6b480ae838f0b442fd40af9716035c0d282b300b601dc05786c10ee21bbc24a81c682db2c640d2807717f212040b68e95091e2eb406b805b056602bc36087710dde2e2c0e3c2b300b639620b6cbf90a1e17b2054c16d011619940e380a919ca0a5c1428295071b181c5ed4295811605b40e386650152339414a8296850b0a145d442d98cce0d6c1c64297979230e45f38067152a09cc3068c44852b0a1414182731c350a160e2806714e633bc139860317890a0e0338607151102a60b6808b00ce02a4542839518620a145dc40a98506071c0b6808b00ce0b640548295151a0a5c1398bde85bf019c5378ce115362a32054cbc10a1e02a43f342d99b0a06ac03b8067152a2e0462080e500b636dc28787e70d2a0574133831d16b206cc0fb81f3046e15bc37887650db21d8c0b4854f01e6138c09d428382da022c033866d0cd20f4c1418a85177230c413982858c0a30b2141c669011619b41e981c702da0a14054828304e60a5414bc60518790a56332850f0bdd0a160338a9502ba0cec0d9861b0c4a35ca054cbc91782143c33e806714e62f245af86650c46186c1398dd50151071e0b6808b1b0a0a140e38b7117722c9402d83b101ae0a540e08c28838f0a140e086690cda022c1eb816d00ce0a5c5398b5f16260ef45e48bc100b6071a142c6690cda022c1eb816d1b0a06ac03b8665050a2dc45dc8c31164a016c1d880d7052a30a416c85691ab21b843b586c30bd202ba16cc4750d310a5659281ab00ee36dc05786bd0efa1b6c2b981d0850b19a4336808b07ae05b46c28665050a0a5414b8551161a2cc42a485c70ada138c16f82d88b8f12343038b288a932cc458686230c36171c2a48b2085b3016c73d81ab00ee0b622a8cd85035601dc33283b101ae15445c08e150d3615a46ac86e10ed61b0c6ef80ae8d372e042468de08aa3035c1d881ab00ee1544241869980b6357a2a8c05b01ae0ec40d580770cca15442b48d590dc21dac36180af08fe308a2a8c05b1ab62a7a16cc0af0d821dc439b8bb116410a5e334866d01160f5c0b68665052e15441d882d9170238545bc850f0f9a))) (q (q (ReplayFast.packedGroup 6 0x1c843868e530f411c4669787950f521f0438887ad8f5a13f43d747c18f9613f43e847a980fa01fc29a81e503391e5669786790f521c443e584fd0fa21f1c0f2859109461f22388c63d05ee01f403f838b0f660c840e28711032e1c34084830f0f291ea633c8d2f0f5a13f43d787a903ca164425187aa8f731ee427e87cb07161eb23dcc7d107161eba3d9c63d05ee0e2c69847a7803e02e409c87b502821e9c33983870f651ed603e807f02aa05440cb47b397321e723d3c01f0172050403e807f0f66113422f87a7033d1ece00f80b90272050403e807f032e06740a887a78ce214ec5cc87e28f3f007c05c8139028201f403f8b9d02a211343cf87c1173219c4339819c8f3f007c05c8139173a11340a08d2f0f6a01f403f879f033a14d427e87b88f3f007c05c8139173a04743cf87a70c7a0bcc0848381061e1ecc385870f0f860c825cec01f017204e40a08d2f0f6a01f403f819708be07943dc8ba10ce62e725d0c07d00fe067c3388b9d89fa1f045ccc6490bd92c261bf8b088f870e443e14b97809e027a5c9c66f0cd22e3e105820d0c5d2e2e1c38ae8971315ac05984b0970b016c0fb868e853b038414e809e970318fc3404b7d81d606d40624b7981d62dd60db80c496e3011c03947838f061dca598cb7106ae2cc40da83a516ea030c1d54b75870a06d45a48d1102ea117a550c4c3154129ee25d8a7a96e306d40f985350c621a1c1d2866706f619ea517ca2f08592db63c2851296cf142c36086ae96bf11e452b843296b701440944b5981121ae44804b538d0e19ea5a6c1b516851db601f876c9693020416780c48d97134c365806096870b241d546cb8d96043a59ec1051a952ce634986a6966b01540154b3185f60e92597c2b103f20a1a595c4870b6610ba594c1b901fe0502592c2f9070a0c52590c1bb06ce0b3c1d14b1d81c2027a58cc39906020daa58bc53b013a0682589c2c907592c3658683da961f12546744b0d8dd61642584c2e907b52c1608e8314960708841894b018d1219ea57fc53109b12bf6261852295f7102c2d24af789b22bd631485a495e712f46a34aef859e0eaa576c4bd09b12bae07184b0884f0274156441d883a00742134ae981c6027a570c04f08d22b7e1f3841e95b714ac25e84da95a30bec6884acd897a137a563c2d50bf52b1625d84dc957f103c2704abd86fa08a418d4ab985e60e441904ab58c52169c2d2805507d2107a558c4bb09b52ab620a85aa954f07ac1ea4aa38a5e2a860bc8522953f103c2d24a9b8b2e00aa54bc53909b111260388448952b1a643a44a918b2e16540154a8d8c6619ea3e9c7d307692a260f481db01892a1609383189503047c26d4a7b824e136a53bc2cf06ce393a539c07b09061b4a537c07d01be0312536c53b1a3e0e047694a699d023b2c1f38cf694cb383439a4a6187c629762178a5782ca018a3b7c1b701da1dba51dc0351473034c0314a378a6a0682519c035085e28be0b280608b1f123c2fa455f8abe130c29045898b1e19c42c4498d82a204e24c3c3b1034e017a4bec4c30a5215542904979819e00ec04449638d4a018a4b0c1b3078607ca4afc18f0cf52566019806292af167431749558c6a0f224a9c5390cf5254603c82bb1a990f3e1c2831287930f3c1e4867a929f04a429c819c928b12ec26c493f8c3a189249dc2f9062524d623d86d2924715fc0f948fd805e0184479c97b011122e60e0813891030ea41d5837b11012276064802f00c1222615e8df0910f14dc33d488581c20a8c178488386b606ac0b348818602344240cc3870555204e1ce80c48dd70b240e186ea8fef070c3e647eb8976351a3f4c57709351f9e1ef842c8faf03dc0a040a5837e02923eac4950bf10cc6198832d0c5d1f3616b8d008f7f1b3435a473f81ae00dc39f435d85ea0d723dec53709b51eee186870d0e420eca3dbc57703991dfe05a80b307511df62bb8e770d561a6c0e6410d9a5604323b5c0d90ed51de601282328ee3045c10c802a8edb134c087476b8aee1da63698d8c8ecf034c37347658a1a05a23b1cd0704651d8635480628eaf168c13e47558c6e18c41ab45f985ae17e23a9c1bf1afd1d3616b83a88e8b102c66d85a48e83038c235809e8e7f022435c82868e7b139c21647379cca018a399c6c507691cc61f583e90c5d1cb60d686d28e531c3c3854703819a00e4381472781da12b238ec71902751c6e06682b3007207dc11b86ed1c1a022238cc65106651c4e6f1842e87a301641e8470380ea36f2380c05b1add1bee31e8e428d3b017434e46f980f224d237bc0d509351bc603a8a968ddf199c68d46e988f238e2373c0751c51018e02c806280cb0164032406180b201820b3c07702cd08de02d8236811f01d4047428780f20a1a0b4c07702d110c602e8430885f0174217444f80f6113a216c05d085910d602e843488670174219423b80b608ea11ec05b0479022603a8088811b01d4046445180f61142144c07905110e5631883948dcb1de438946958ee21a52370c7710ea51b5e3b886e68d9b1dc436646d38efa39fa347c77d0d1d1b463be873e8d8b1ca439346c38ed21d9a360c71d0ead1afe38e874c8d7b1c7439846b38eca1ba2358c76b0ec11a7e3b587548d371dac37046938efe1a4a34cc77f0e591a5e3bf86e4802b1a7c00a46958d2e0052349c6930029) (ReplayFast.packedGroup 6 0x2a6a049c37b0a5a379c22a81791a02148c314862d0dde0db42d58469083206740498a609bf318ac3774df78b2636ce3278dee8127024c0ce8db3033d0ede0e283b69beb0d0c312430d85e60c32680c52f06f634025dcc3ed1771345627984fd1431343e6878d1506f605e4550819d176a067a6f9c37506020e641b64d0f804a009c6874def8492170a6f3c4cb02f6148a6f0c48b08b9377e32685bc8e671ccc3c54ddd844a0a926ecc4f31439375e24584b29b1b0dfc6c64dd58106333c26c84db07ce374e08c802a9ba305d40cf4dcf9d96122c2394dc98a0620aa3acc0c1075514563ac85149b6302fc0608db09b8f06ec1d44dc5804e00740944dc3881634c2252c4a5018936fe1c3809d1acd36f60e283b496a718c45a94db78c860e443404db583ae03126d9c1e1025134f637a8d3d0f61083610681ff0b4d36c614c80291d9536be6cd87778eee1e226d6c4fd136936ae314861d09dd173e20585ce9b4f03b42594d9d8c120eca60dc5cd1835359e1748d668a23150428887851b3718fc2f2867e9b33191c2de498b8bca262a6abc4ff1aad365627b89988a2312dc28842ed85da0ab2580c6311601364e05f81f29b2307fc2d54d8d85d20ab26c2c5d10b4d360e20c8d7d845e16aa3bbc7770f612e062f28b809af710642394d75844a16aa6b9c2250b5935be27e89be9ad713f44e34d69844a169a6b3c225055935962eb85c09ac317742d64d5b840a0b3414c4d5989fa13c44d54d5789e220926a8c4f71075353627e88dc8ec303543b04ba98a6a2ea2001c2b500051dc6113877092a306ac4a8477d81aa1df21e8c0d507a12f6e06a8bda9a9303447074b89891a2e225afc0d516bd1cfe158873e8f9b01f43e6496181d62582613c0f5184d07ee02d81fa974318d45d04b7d85922df26a2c0cf11f91be615d86f89a1714bc6854c4188ee310261ec1bd18792c161c28b04985b00dc6164d318a763a425dac1b31769154e0df85529a570e4469a4aa18a5e2a8255ec3471579041e0de81068f830e0c3e04d238d0e2e6219cc11d0671345667e8d15013d346e02682329a2b006c00e8d0f8526030c22e469d8b761a72685c1790a4934060bc85230c5a344267ec0b5016e0a4c014845c99f7125416880c48b1b07ac2c64cf986020cca598c7d1089928be7648001001a28ba1dfc3bf166133de0a28031130d33ce17d837706d933be1ef843099db04fc3eb815e94bb124c0e3469d94ba1a72672c5cb1491338e29884da99c327242f289c2937726fc2e589ba82cf00bc3784107820e059a3e6c0dd0f9908de0fb82bf046d336e25e8522988b166c0154c4187c211421d6c3ad07560dd468844b5840a12d261ec4910a3a15a25dec0ff1c59263600e83e7177a0be45e2432581ee0c944c645f383fa092a2f8c5f1018617ca54ac03b019e11e41ef8a950fce1cd46f486990e960fd427f849a952b00ec06784f509f20fd454a849a940b13d427c84fb140930e6024843b00e52f262dd8bc8986f14ec0d04c338a6e137a618c50d0ac91a4e232856715b6107a0fdc07903f61a4a616c0cb011130a629c8ab0984f00dc08747bf806e032c3df4c238c52137a60fc64d0b85306e2c985a4982f07dc11b4c138bca0e445c042b9857238123c1c7830f61303e7088d2897cf164c2d345c58c6e2f9a2e0c5c50c3a1702604c6390cfd301e1f184508f7f02243df810e94bb004c0028a5c98071a643534bff8d4a365c2164a6594ca022219fc64b067e1f0a5fec5df088d1eee17987ba94670f7c5194bf98bbe17ba5fbc38103e52fce1c88d3517df0ecc5f5c6c50f152c5e1c38b1697cf0e1466c4bdf8a5e19ea5edc6ab0e7210b400380608d3b1a7411c4bd78c5218b41074bd386f20db25e6c1f717930b0411c4bc5952e04a25acc42f015a08e23b0c49b0ec21d2a36cc04301ba01ca2fdc0b7016a17ea35bc4690a370f9c22d41678a36352a001c35b0d6e059c001800f16b11ade36c8d6b1cc21adc37c800501112f061bd8cd896b30ac45ac4bbd898a2ee61f7862e976b053409d4bb180a6111c210455f8a5a11542af4bad99aa161a5d4c387033a28dc07c8d4a96330dd458c4ba58cce0dd433d4ba189762e76328862e95bf1a2c687458d8a6a163219cc339164929860da8b48929f0d4c3e145cf8b26173a3f1c5a70b4a015456f47d18ca213ba288c5410a211f2e1c3809d05511f262008413005508fe00c823e8f8f191c3e1c6890c491f0603e8081045a0aaa3dcc2210635173e2e785a48f6b0df418947b3810601fc29785248a2702f4058808300fa144a3d7c6890bbe18923d6c4a30b211eae29d846e8f4f08941534645870201f403f86448f4b14c455846458a6a07ac0ce43218c8a0c823d1c07d003e005c03f894f032d1e8603e808105551ca61c187288f3f00bc3cac47f14c11ca611082aa8e23348c3c44513896611ba1d1c5410a250c3e3cf801f017204e40a0807d00fe1ed43d3830f0e2219c43398794861f1e9c00f80b902720504697879f017a02ec03e807f07120e8c1c081e314da1ea40cb8109023a1eac18787a309fa1e92187c63d05ee0c3c39483208e231c441c081e307a91e560ce844d033d1c46697807d00fe1c441c2811d0f52065c0e287ad0f661f02388c083011634bc03e80810e220e1c15482ab0f520b6c10887b90f822f2c33d83b30a76)) (q (ReplayFast.packedGroup 6 0x19861a986608cff14e44a240938126231a32cc3550bdd194e2a08543109112962048e1487831274252430b8bbe0e52183c19b033a0a3e02581288127024c1474293933213e44114093860e024c18588e68127024c0bc837b05f61bbc2e382931a1e19fc32c8cf307821a32149c29301250ef64d284f510510a4e1bd8aed05f605e437785c719e614bc3198667105a0a4c1de4307917e0c1a149c37b05f60a4c2ec8652917f2284049817906f60bec37785c709fa343c33f8659119d20b629783c117491f8e081813c873b03042584093873a228420582010fc6024c2ee867e8fc70dec2ec8df91a9a16923c2c2290b510e761ce809305f6353c1ce8e31114119fe1bd82fb0ca605d41188cd71a1616942d38405043d13366bb8734873b176c1ce429385f60dec149439d9126080429d8513073a1014266830b10e51336732837b05f634440ba821f153508c6091823106310c2e185830781260c1c3448e16868b013c0cf430795da0dec60d83450a5e05e455a8e29099a19fc46b862d0a4e020c183467f82f20dec3f143a3868617ba1cec20110590d1660d88bf01260d1445085930a7608042e785a50a260e721a2c34511422bb426681611152234445d854107461e1433f434591420dec1808cd704020d14205882d9a1616921a2c64b15da22a427f85ef068a20b246bcd1115de0db233fc8d70c8634ac4c5867e91af366c49847e38602194a183c8d7060e1f8a60dc5db0125133629d837b1bf2102c20c851309992c66248845c852734441b682cf05252ad60bc852f183614923f1c7e3156a149a183c6531bf20c1c18487c89543090c2e14a118c9e170a483c35102bd0a4e6c8829311ab006c014841e8ca7235c37785a68127024c45043a3896e0e8a2e8c22b0b590e76202839c8abf10142d5439d8ba22c642d3428f95da22a20b8c28f105d024e1bd817111ae024c2058e38812738c40b88d1f0a76024c289839d1542130c2af85610a4e12cc22b809911aa0e6c062439d8a7638c4289817101262bb410084cd0b9217444cf839d080a23541c488cf09fa338466989b8873b14ec28982011a3e0dec46b85ab0dde18b43108e45073a348405f8de4873b0e6c1ce80c508a60fc2266c37b11ae16942d384051c8a1bba04cc53b013235ea0b8c07f02f208046a681710b4e16942028b18840314ec00e80990832373a0b8ce3115da35340b882010816233c6d6899e851f13fc4db420180fe14ec2d585dd04d2099410d82851c92060432984cc82e335342e48e3115da05c4202840b0b461744147839906ca0d9c1c482011b5a233a100ca1100fe24cc32b8e490ee6083c483870f046a0bcc31e831e82e338c41cd80931a9a05c40bc807f0b56177410d8e49098a350c673820107e1350e29d8d4308da114c0624d4d80fe342e2cb85951c91235e31585971c0923561bd836d1b2a0c1c724428f91ae353446a409386f60a3c0bc8aed012638a429d856b1c66342a714c0b91c51342e246845508d9024e0498d0a9ccf12442b5428f95da0a3c719c40b1ab1365603f8e589ab338cc6ac8d95134139961068e489cc739141b54e33933638cc4db4e5d9652066a719c4f3134938c63468d0e99af01fc0108e049633086c724465381da350a266ce631cba11ca147cd0f0a762bb466b85cf0d1a38c46e7807d01320a3c58c8653099938c62ca8e38899b14ec6e784cd00fa02647198e4899af2bb466b8e311ab2393c4d04e638a760dec238846d030212cc0618d20926718e431e863b126538c666b8e47136d38962cb821b0b550a3e6c8828f1c9113361bd86290c5a13342d581750ddd335e687868d03c6335c2ca85a50b5609a4132826b050a057c1cc839d0fad335e687868d03c62bb429d837b19ae14ec6e78e31013201f472485971c6616942e8865299af335c2664aed9c4a2bb270bcd0f11412bb629c8aed1c2d39862e185bd048e17da72ec4530965396e29c84e09c630cf47184e5986da0dbc0408e449caf201427c88b49ca701fc040836e9c9f140c27b88249c9b02c405c81f30f4539261bd8e45005605d47024e47905213ec4d24e45860e0c240154e4380fe01f40cf4e3f83e6067270bc5391c2e136271ec19b033e037c0f94e17914212fc316862906f614e455686ef1c2e373e6e784709c770b141494e398bba169271bc3e708b938ce3198667060e165c3174e158a7238526fdc11f1bf52fbe5f786809bf316946fc85ac9c6337cc58c83990302364416282849c5302fc0e18d209a1f18cc5e047c78baa1892330c5d50f8d14462ea8660840308042888c1b8a5e34040498d0e8a23080471488a1117e0dec31986670a7619ec45485110d12233a288c8d10d1a306c22588bb0a222332714c2011c4f22fc27e88a88403231c1008e25882a2282100c2011c3f14ac5764201918e080420a8e1b87ce1182100c201114138662a08d9a840314dc26c8537010618a425f85ab1d96122c239804d199e0dec1008e17830a138270ac11f09c1384e1c88e549c1f095c2e04e0b8c9e166c3174e098a8e150450f4e059a220db416782929c0734bc4d34e018b2e086c2d34dff80aa014426f4d919b220a4a350c6a10cad37f618083728f770e443dd43b785b60eda6a1c53b1a8537ee0f181a09b23165c6c84bc18cce2f02492c4fd1249379e30886150b792a6e2d685a70832) (q (ReplayFast.packedGroup 6 0x37d2743c1bd1d0d31260698c489e5b19b41528e849893035c06d8c4883a315d40e84f2b80b2034c15886fc9e530ec415a87029ddb14e47764eab80863aaa793ce6f07ce022a792c7a50a623ae602984d89d4312547504a2981f203f4291493b866e24ea168c08105a23ae2507c6770cea066a436ca2910da13d45074a2f8c3e28ba791c64d126221240154f21890e1a7278fc0c900c51b1e0d380d90d8d3c7616882989e3714dc2704713890e0f7c3894f1986fa0c441ed4f1783a21c1e34d87069e2b0e040ce4f1385620b82788c2bf0da53c3e1f1847f085d3c3605980c1095d3c2e08181409c6f122c71b435f85ee0d7a784c465095d3c1e35e86ba97f3192c1a18bf89e0b03940d981f28f6f1a1c2c845cd81b21eda2c9c5930b9a169a55ccab91c7939fe07f8e7e9e0701140944a4b947e281c27e8a4a9e033bbc29385230b522c661f38b189b0b164c6c24eff8db209d277ec1511df703dc09e4ef986ea148c293849107ce204c72c4ef780aa08ca77ac68707293bce32485ee97e718245f9493f869e08a477983130ce624fc2d34ef38c56169a778c12716493bbe31485230a4e0fbc58c48b58922116a3fdc7fb11691d7e2a781691b461d7a776cccf09b107760ee8eeb87420a12772c37d1dc93ba61be82291dc93b9e19e81e3050934ee19a8d3a9dcb0cd449d4ee39a0a13ba6dcc055128d2bae2338aea9a6b1a1c32d47118c861c4469a4d8f8ede13ba0d8c1b100fe03b46dc495f8322257a0dac1b51b1d373602c8dcc9d5300c407a80d102d23aa40304ee1890a1f9a76fc081059a031276cc47f07c610b276bc57303523522365c0310d950eee1e383bb0cf53b561ef84d307e93b1e763872099b714ac66d4ed3870218d44a94ed188122e5a767c37b06d93b2624381f70e253b1e38b82f506bd3b1629b84d8970b312c2dd8c4c92c700cc5c289629cfb308c2d54d6786fe359a5edc47917b5347e04e8d1e9af70e146bd4a818a722a0245fc5d7117d08c61c282308b1b1a2c2c647cd83861f3257ec52915f9342e2978d0a97930ddc73e4bb581ee2ed24c6c3ed13191c4e2dd871317913b0e01a80609d830e1c5a94ebf808a01ca581c38316053af62d28e010f913aee029841e9d7303b472047d38fa6195a75bc2cb16f13ad6173828485cb0ab415582e505310bb604882ec9d67013c02981969c7f01fc03e8e3e9d6301f404184709d5f01fc04185269d5b12042878c069b2b0dec03f8081017202ec4408d94825b04b40154eab81ba027a001c0cd00051f6e3ed85030f1d083e120820e9d53368c3534ea5870207ac51b4809871e2022751c4bd0982352a74fc5391c86047c7264e9d8b2e08742d3420d841a0a6274dc7150115364e05a8d929d3306c46a54a3180a604a250bc1770222067a4c7ce09142e28c249bc937131d3a5e01581751cb13a5626283f09d27047c0f2858b032e041c26d48d7836a235a72bc3850342067408b8e8e939f140c4e74afd8aaa2bf23a1ce57118115463a1855095b7047c56d4e91880e12fc26f4e8f80fe00aa746c1b50efe07ca745c07f01023442744c673034138fe05880b91c7d251e04189469d0f070c1b64b9d8cca37945ce4e858aa21d0c0454e83891a15aa685c1771a152e762618b9c91ef19ec47b819c8a4b0b642924e7f837204ea73ec2fb062939ee0dc80ff027138d60dd8d4a9b0306740d0807f1b0203e471a80530116251e1f3802a9287251c27e89429ceb11842ca83e70b5539c616782989b0300a401286651a9636040608e6f9d9a022a736c3ed08b539ae19981bf027515b6059856c9ccf399c2934e69963213ba0b7c16f157306cc0cd49658c862ae249bc965071624da732c33905f21c72727c2f91739343e29784cb02ee343c724cb190a4d343e2978d0f0a4611740bb8d089c8f05cc29149038c9e379431748f991f2240a71cc2c70b7d38ce01880609c63393c7234e29820618ba70bc5a70c5616542cb83191c0b045c0154df985fa0bfc0154de5860637923a0c04f0e813796182802a9b6b123425649419282208c281899a9283140427e88288efb052c3be490392820e4c4814a178a86285a0b8c171134136b629c8ccf0056046426d4d91813a1eaa6bdc11d0635355e3e88651145f18b4199485783ca162240bc38b102d194e32988570a8e212a149cd570525216e42d88558a7e215249cc05d145d23ee49c839311f523e61c8838f11f12d4e29a8b529a9b02dc06081f29a8706dc2b54d2183c236d268fc53b08e1343e29785209a17132c2914c09870e027411282aa8eef1ddc60448138736204a421c84309e614044284cf3934220bc27a89aa9837007c60d47fb8ff613cc28087fc8ff7229427d87fa908727f427d884299cf267c27989a888db2bcc23648b5915622d427a880488e722e4277446d8a6a10242518d4709c212fc239846d031234142c44cd7816a02cc1d54cd387220eca622c0d100c5306e00b81291c85174e32386870ba515b605b856c96db0dec29a866716a5129e253849f01892bb65768a190fd626ca576c4fb15d92bbe29c84da95db26cc252885c89730e4425c4ab589ee27e2550c64d0c5e262e2cc8c449263166c55048e78432089c01548bf8c9e0924424c5990b8520b603884448ef31404279884a8d631bf4358854e8973190425c854716da1a0a377c0510ef1) (ReplayFast.packedGroup 6 0x1c4e20d8d7c8de7165c10e8aac8ddb03945b844758c2a18446f744318b9623a2211c0d501a62eea123caf90b7d01be31e8e11061901a66cb8750800b18cc3088617000a01bc211810b00d213bc426406980de091c0028423021610c4319853d08ea21340858daf0c6620ac034886488eb01bc0028423021618cc435446380ca10d60b28ed8886318c43198868884718cc318863711da18dc3198501100d01be46e86330c6a27e4319863500de283211cc787036607a401e41cb83d6162a037c6350c6218cc505800500d2091c31986350f62281c3b98cd10c22185c6cd853d09dd01a62eb806e807b19d433789070189001600281cb00d200f431a863308460f9c0ab83dd0c6210c42f0826b04be09c42d78b3f16c22e9c5e88bd503ee0acc23f82391bc610d2218c247000a055c5f0403d800a091c2318c0b04e62f3a009c2c105662f1a002c1cb007a11d43768005028618cc31880650d4a1a9c6cb8da90d321bcc2f0825d04d209bc2d7801316d62d1c5d980ad83ee0acc11c401399de10cc2188b69015a004c11c46f3848e302c76a8c1c8ddb1bb40aa86770c6a18cc20e846b17591bb631a814302aa3cf45708c251e7d11d601e81cb000a050c12384630c6618c431a8be1179e178420e85af17a22d7c0328bd90d4a11944d04463839618cc31a84d3133900f60e58463007a29d453386330c62091c54785e10b5e09741378a6b14e20acc0fb82390de6372c53e8cef14fd00f62318a67039618cc3188247151e17842d78a7504ba09bc5358a71056607dc11c86ed0de638346e5808714b6013c01e8a7e88c7091c547826914e900f6319863519de10c453e83dd0845001612386330c6218d40028031006e00fc01e8a8f14fa296c53385e115c2094c13285af14fe2a0c5358a7108fe0acc231843283970424038898902be348475a8269039600c401e8a66839701c40a189890212057c1a08f391a423ad412e826904de072c22086330c6a013c62484251e7e11d42bb8c15150e3b0c360c16500c911d60388143131204240af83411e72348475a825d04d209bc0e586750cde16443198a408397038c21b8475007e072a23aca7d16362da45d78c0101a20acc7908cf7181a02945f441cb89a6072c53f8b1f00ca034435386cb0d3200441fa41cb89a6038c1ef81cb08ce0fd4602872b00ca365c76c8a82839711d40328a6314d6299c53881f70e26035c54980a5091e29e425881a7076215bc0e585070d821b8a23ac6a50d56365c34f87e70a0e11d47a4c56f096133ae6cb872a980b1a943538d970d3233ac6008ed9180933ae2698ed507ea0f846084c039daa300c0324c499e7e11a46128a71150e2a0c53f8c490aee11e46758ed8984b00c403286a51b2e309476c8c150aee11dc3b04c25982230942bb84790ec13cfe02786330c6a2c7c531803100ca1a946cb8ed91d862c8c79bc46908493ad60a1824700e22a3c01880650d561a6c3528d9702123cdc79f8f43183a11142238ed908d63ad46154f3f82123cfa79ec67717593cde61d8ed71659348633b8989175b042433a81a0931301c40a1810903ca26240aa8bd114ea00c403286a51b2e3b645ea8bad09222bac690844094cb033c5328ed8975b19dc33a8bac9d873b641ee83e7085a11e46124d218d4a365c76c81091a422f5475ac6750c6619dc31a83e70a36109428e83449a4319d433b89a108d22eb661e819e9343365c76c8bd493132624308861709dd2626319863513f2079431889890c6613f451249898c6628622aec0d51d85077e33a866f03be15742c547d38c7a1f4a191c9b31ade2672123cf3d048e0c8c4c2c6310c6626fa191c8dd0646050c08486750c6619dc33784fd13663cdc0f2855b0b2228dc07184af08ce11ac68f8896864718cc19188dd125f140441548dd8c6618d44ce43238c6218d446e89a102160c8a46ec631105d0c8e318863711b9091e79e85c90c6618c431b824700de183c191892b8c6618c431a8a0a920f156c5d647878cea19bc2c585910aba3352307c6331e8e14042e58864864723b43198631021621a2037c6330c2a184431a86170b7a170c277824905aa070424a81391e72006401380c500de111c22283c10849091e2e486150c22348419182470b850c8e79e8323021204cc30780710cea18cc33786310c6a292c26881e5130a162c526853d17e5183e319892a86473cf40998d210b960c8a2d8c2a5118d13460f18906864718cc3188635141613443188633125e294c2f2863f0c6218cc31b88ed05e6262434087870f12183c37285b106452626319863107120e444c481e306a23ad27a3c6330c6a3d162e58a069e87184430b84ef091a111a690cd211e793d060848f409a4301c42e481090c22185c2778447026212346904f398c3219dc79c4f418cea19dc7214f399d160c3a690c6750cee390c69086750cee390c0d08f3901893cf63198631144a18cc4d381091e7a140433a86330cee21340388f4102be0d0472e4f418c663cf4280884d03ca345279fca0f02be0d045944f3d8c6618d44fc4f3b8a02213279cc0e301ba111a79bc6750c6619bc41589b303ca162a79ac6750cde12a40f7859090b700fc76a46538ca6216c43149538c6a0e1c4a94f338c6a0ccc0df8e29174204ea798c5d71bbd374e0258dd29e5f14dc20a84d89d6f125475b4df58c96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x74e06b82e10e0e074a792c4bb15fd0d7e1c5835e939f14044e74f1f86862e62789c5db1ad10aee15f82bb19013c1631086190c4e18b471b4a3d820237da090c98f1479045608a812100553aa60d28ea89c4300d471044758bae11d2066c0cd1e253b8603c8f2a924706dc4914d0f804a343a176c38105d93a7e3cd8e9e9b03199c6c040038356000a603c47f180d2666077899883971a2c0e54d9f88f21f9a50fc64d143d35b60418d6c8aa3367c2a847878a521e1a474c34d11d124ae7a3892a9d2f00bc78f4e9382a63c120dac2c903692126326884895d7122c5754e4f89ce3b820eec33d03b9005e01180169c5312ec792417d837205f249fc5db127d385e30d86230b8617c24c6c6511319382e1c28e169bab0dec74b4d95860a38a2172c37f05c9343e00c8d0e9b0319b46c04d378a6a3a4a679c5391ba926c6069879487a3052c1e84017802e36523d6c6371c9d0ef61de8cf28a6714cc3d649af8606382a4d1c9a31362150c4d745f38be609f220ec0511a6d0f160248439052a11ac3a08225084210741f48a8087730ee41e2867a9a0b14746824f61824a04644c54f518d123d4218fc6e5063d35ce1c081e785de079c1ed4d25882213725f5c5db0cb123be34385ec8c8319041c788ef17d61a0a586c68b0a6a0e045868aa68ba317742e848e18a6a349243ac87511c123ae20588db8bba35ca43ac8eb10ea089446d8f5f8bba120a7aecaad0c523cba6e1c4a31b853d6e25d84ee839714d40e54ddd86fe0ba46ee4cf78bca2952296c52d08ae10142384999891e12ca412ce0d010d208e38e81388ac3158467b43bd877a13ec2808998877b208c279882485270a4c1de899a9eb303ac0f94f5781ee11ca5efc66517bd3d562ed833e86b732041ad8c849ea70b4c1254f5186fa0d2c18986210bd90c9625d8ab109b2014c210802707d60f9c27781c102a238b409c832501162e8244dc1ed1e99225644a84fd1ea2226c2ee88c89ea3177c2ed8896912b22542ee88a69e0f00ec1fa8f0701113d3e29c81a1032e0dec7514f4d85de0f6a7a5c1470b993cfe0a3876c9d5305147544483881616b2227c483089d2e961888b5a81571a2c5d240a78a0e1d443708d970dbe10b405580a7039901a6242857309ce10b4034850688b7122c22d4e219dae38846224d79828e17346bc876c9e7b03d43654bff9afa11e45ff4f39833a012c0cd4a5794ae3b620e3c1c70bf20daa79bc4930d6d3af64c78a468ab3156467b4e5f80e2175c13f4d7b869a35ea2d4ca910b51174675e8e0115221f242e84d2d861a34b46db4d65870637e418c4c33882e30ca69dc37d1dca014469d4d51870e066a5bac2491ac9287e2cc85bc93ef0e0c110893a866b0df417c8ee5066a397c1e9483d940a20f4280850313ed218624584671d01214e041849116e920f65028a1f140a13fc4ff47798ef2218442284f110a51de66a887791079354627e8d50954f1a2c1c08aa68e070adc3814e4b89763cba1d4c6671c960ea278dc4091e352a7e30e8a9e950b0e145424f21838615aa78bc62b0c3a0cca784c2251b09204623d81af0da5203e2348e1a9013202440783910726204276ac38107ad3a263388e88926b036449a4ec386fa34ea75ac04f128d3a2e01a8d7c9cb3122c21b8f088d671acc3564d6d89260b2c6b64a7794ee0a12723c1a70762074a707c0ef1c1d0dce5e984b506e5390623e82c31be1383e1658e40857b09c47074287857a0a1a71bcb8f053138460698e768d8316cc36084329bfb03546e64df7837e05026f7c477089f0f842274de3820238a26b6c0e7018908f66b6823c966b1cc459a4daf838204ea6cdc0331afb035403142c185823c8261bc4651c6d25061bd8c36927b0e341d881a71e2d207e151874082e325040b848178a02140c500480f9012205c40f45f38be609fa404c809101d24de47c893691ff23fc1c9893c9a4329c41d88a7899ef14bc7234c4987be2caa612cc43183a16ec5bd4c2380aa10920b5c04f0c6618d41f38f36803718cc31a801b02d5202e40585b50b6e3082405cb7f0b662daa404c809101523d61c7839111e915a62b48525018930560748ebe92eb134c411494d923225341c589748f37049c60a436f8fde0dbc3cd47f1849209f21b7c2251b0a0dbc2e587f0982b0e1429c8e42980304747214ad184523612394c07d01021ca255fc537082a3ac24a7c531157d11be041807d08dd149633280bd0172020c03f85248f3b01f4040867305550dbe1b7894f15a20cdc17c8b030f39253e3f9836e920f188431585bc8fe70ddc187436f8fe61724483894f06aa305405d80b9010201fc60083ab06e60dbc31086730c493006040807f180237f260ac5c907460c3a4a7c5c9129e1e8c3398df50172007c09c494f8b92241c05c80b1003e07cc77a813a920f02ec05c808100fe0cfc4a789070c420eb21d1c64b0745300632580bb017218941d4867318013016289840b1d6130061808e8a86e3020403f830106e12eb62e48df695f302ec05882f08f4f01f404087a695a3192c2e483a28d8f372c36349a18ce20e52483c30f010201fc4834989810201fc1bc836e920f0dd41b7470183ee0afc3804377810201fc1bb8ad091d308846bd48dd8a6e10546118aac900f0aac75382ac82f70de40bd828d1cc505ee015817b1cb11e1e22a85570a41) (ReplayFast.packedGroup 6 0x231627e84f313a922fe2078e14915f105457a8f2e8b4b10142d2485d8b5a101454d43b7876e3cec4fc484190ba27ec27d884090bb1404279884e907f217427e883e910b0ffc6d645298a5219ea42cc019013d21361c08dfa908f12ec5988ab090573ce404f8f148ac3130c2b0481583b20f523f8c6350c5e19ac26d478b8c6a199425e862e8ee319040154763956a2802270cbb10885045629b84bf199e045420b84e08c9f15ac0de852686e70c0467c8e7f06e5190675c84da8c7313cc27d88468bfb070c06241b5892a0b2c062411b836a172c08d8655137604cc43285011a2d06d60da811b026617f441582490c7214044ce46398b922124328836f0c6a12ec3d28e291ec2240c70b85be8bfb046c328836f0b92092445f8db316ea24c409a8dab005638bc03582cb088a015413c43b789f613cc41f411b823619544dd81b50b9628842e585fd03ca0d04038815f023e0eda2fec4fb10c90ede2798a06823706d43b881b50c9e046c32a83b7036a193c08d85fd0c7213ec23689d68c7313ec4fc45fd86de20fc435882b109a206c31c88bf0bfa21642a38641102a1d8c1c486830f161b146ce46418a8e182432045fd8c6a199425e85fd135e1e1e0928dac8237172408d8d371339193e280864e8ee30cec5864763860239fc76744598aae14843c3858d08b23782327c64f09e62132327c1b5023613cc4d3411b86820794124836f0b9201c40af811b0222262c50841b5836a172c51f864f0b362804099850110b9193e0da8d1514022bb44f045fd8c6a199425e89af09ba104420483ff1a1e00aa2cdc53906de172469e41b5836a0ce41c285cb06de2c944fb893b0ee2231445f8dc8836b06d42e58e6b1c0606d60da88af0b96195427b8d950266269c124864f0702078c19e85c900e21fc413d82e90bfa18a431186150b363c5c3b18d1b0256046c76e45fd8b9236ca0dac5cb036a39ac2e58d6f1a5e13f45034323823220f20daced51c06092445781b5026628bc27e84f7150227e20dac655036a17f419141b584920dbc2e488bf00e21fc413d877f059206d449082f1110a3d1c38348af915e172c1a08eff1cd5345e50387eb1a2d3bfe4578ed58682380e1b785c909fa140c27b883f109a14e469ecd3d1b6522be2e588af1c0639ae28188649c07172c32a84f71b2b292c6978a209adf13dc51048af915e193c18082490cce0dbc27e850309ee20fc42685391e6634f67b08ab0915f04cc69e8249026604ac1b785c9117e01c413d870709ee22ba69ec4f7134d318e6ca8e6a9543131455041f183e23d324e0cc55134b1b6463149499a5221d2484c9a30a82151c4d248d9870e1bee04e853b03390bd617a89be8bfb26cc27b89a71a5e372217ac2f513760dbc2e485fd0df63e0470189b28df71bec08f81e519c6041c72d861f0c5212fc744804f0b86090c6d646fb8a720edc1c9c4bb0c9a3d5c55842f58bfa35bc17a8949070214e44e0890911b20e4c37d8d3d02c204240cd81eb03c63e0217ac5fd0a720bd46b7c5fd11cf1e6c473492f85d23bfc6c646a38d1607ac76a45fd937e26744848949125e270446c839305ee18e4280882b1f1635bc0f28993112e17f458b868102121a8a7c5c92f1292270446c8501105624241c98d3d0df604240b088971ec635ba497c9bf125e23a444b4b0d83d6191458681ca9f0f04747c3492f925e26727c4c62108e5023e74b897b011d3e1e29a81e502fa066a7c2c4bb15413e0e66784da9f0326fc6e489b29eff0b8c17580c49efb06cc09f4e999d32067a7b8cd4b1e290ede4df882b09f6269a186c30d1a52084408483b6932313ec4c84d379a6e2a02701c4f71c050ede58b83b7084d34060af81d7028125a61c38d0085eb25244df896912120bd446c48e78a72049c47384da9a6f18a46d941078a7234dc540811f03ca396c2c8858b009e11ac0838f7088530bbc2144d3f85f60d3458142f5871618f417a8d3f0df61f4c0848161038a354444b4f7b823a2c5a6b7cd6f1365340604e82aa87670ecc14082db0f952ce60fa8b38935714ac777482f905e26aa551cd0115460a342644e999d32068237cc4031d891ae601c81f901121ae437c4e05824638127bcc025051a3a627bbc0f70275378e6f1813a9eeb0f7c1fa4e0787be3b22542c68b0702381a0eac127150a18b426d41cf83aa028c0e74acd8a562b327b9cd350c3e338a662cda90d4a28e2661c479085932666628c990b6e330a7b8c19b1716065a213c387084d3dbe2eb84449cdb049c1c284dd0c5a0c521a2c0530689226e1a8889a95ef0b3c782465b8bb2103c32d867115ed2fae3248bea8a3314642488e6c9edb290c51284f114153dae2438432907b333c26f4779907a1de26f5c05d090e37aa7b4c4d3007e0fe27b3cd5b05513d96332862f0993132c2644f6383ca14d46a844c9899200aa6fac0eb07860bc23dcc591036e161a0f7c5db1be903c60f780f087070e0c3dc4cfb810233ea396c0770e5926b62a0853f1359221e31a88869e8f04440cb4ca5874a329276ec197034214bc71a49b780f20ac46f8482f89c638c44db84f9105d296667b8a589703301c76e8ed8964b0cdc59248e78c5a12fc26088e715091cce3998b80935738c44d54f2b813a373a28dc4930a353b1e0b08ec707690a9e03e82a68d6301dc28784810d611c1e10b82230055)) (q (ReplayFast.packedGroup 6 0xcfc19a826507b606341dd44c58fe61dec474877b068e0d240918b03004e13147c4477b918e2af44638349023a28446a744d18c6e1784550812287a717c46708cbe8697262c0b8434986fa0d2c1a383d3069213441ed826304e21dea268c6ed0f050f4e1a38b0d07a60d1c1a5837d1d860c6c18a826305fe13446fb828489a3078c37643d3823a20ba1a5c4d10d120d2c2f6861b0cbe3d4413283db06fa188418a818d0c6e0eec1e944d1868e1344586882e89a3047426847c38a622b7a1f8c61f07e11f066fe8dcd019231723d2c7a50b6a16dc65947a5991216cc64943db86fa0d2c34483da8f07343418d477b86961f0c31087b48d8b032c6c5434986921b1432f46b3927e231a10ac6b304291d6e48489a3135a26e22a8c55107a51b161358f5083e31a2c0f8456d882a12aa2afc0ed0961152e4d4899f09e226d228bc887114112e62ef8662896f191c1a787c688bf19942978a8c84371774207821a876b2a446f28ba086bf2e5c574856d0b110c663d28f2512fa2bf42aa8c3711990c3625e87d307ce149a083c10706320c341af887f1b86242a1afc10712210c6608389270f060c6448e8d2f09fa245a18cc10709ee249a186c107125908b64928912820f08b443a8107111e18f409686570ee61c3c4b288d0845b203446381078c7a1e0c0968387020e195c3ba877b0e1a1c5c362855f063214ec04e830d033e21d40b0822d06be257458b853b070e02740cf817508be2f2218cc783020e18f409686570eea1c342af877b0d8a1dcc668875b0e2e050c18c8f630ade05841af87df0fba252c0bc89df097234bc4e889f5096e0e446db8d2b0a2e152c66983b501ae0adc3b444b98f060c64083863d025a195c3ba870d0abe3d8c38b816106be252c0bc89df13b612e44fa43198f060c6469789e309fa27422afc109023a252218cc1070c7a04b432b877319a2278c4fa8e1313b5041e31e8783025a041c0f2831912e1041e3c181071a5e25cc27e89808633207457f8b16820f25dc27b89810f06041c2798972845b08b418c87c10c56157a3e0c22d0f820c646b2862b1b0520760f28f7a8de703540304115957e1bcc08a8f2e820f2074339837b020d207629a81e5023e3972406c9fb0f051f4e25e8e4919b51e0e3c1880d09f6140448e890b122e1fac48847838c7a04b43c1881d0cae1dec362877319a221c46db860119a51e0e2818501025a27f44b9899f1406284c1c887830a7a1f4c0e28589094627424fec9fd0c7a04b425d853911ce136c57fc8750212303a4fec5030a0213ec50e882d13f9253e207894f15fe04943148eed1a1f08742d54aad91ba2ab409281191521340669889471b211a8631d86a097ff0f7c5ff4bd78142022a508c62114212eb6666827484631f0411844838bba08a42414aa3999e0a345eb47878a7216ac73e8e250b2a1e1a0b7c13d02de04fa51fc0c317590bf62ee82fc82271774089479b8f3628fa54fc5d71b651ece3d98aa28d97036436541d181b20742470c68b11c107563cd81d49277135c49d45d98bb22a7a672c2c91be9248e076892295ef009c6874a3d8cd636022d2c5950b490d8e1b18af685570cb451e40af8cda0ab405782aa97cf3abc77c498d804e2632360c4870d812ec60248dac975b02f46c7475f835a1d7a592c03514ad2c7601989869313052479e4935835224d249ec0d7127921b67518a809083210443647e980fa374a365c4790fd107460d481d0872f0524365417b931205ea1c1ce531cc50d361a68b03070634fc11082e9072e356c57b827502b20a1254dc2ad15360aaa576c969084e2a6e171829894f7014c2124a4b9512066a229c4531cc1275e6678ce293970894174827e8b9f07ac29a8ea501f23c52252c11f0a72354218bc781027104b609685cf13ae0c5c25289ea862f0c5c09685cf13962bb428188669397173c4f5498b8a7229ea466c17f0b110c5e2e489d7025a173c592412d8b9e0c5c3b1883f13ae172c32a8a4b025a27aa18bc5cf141223342e789d709e63394511807103ca14d41b785c90c9a349c096844509420c5c11f8e611316014c759804f02fa0dec0d048cd8b9e20c643385011411173e2e589d70b9220c42e78be7044a2282418c8cd13e1103641884fb13950c5e4be85551536215a17ec4a30819044e11482fd069a0c5c08985d096270d1c586478583862c4a17ec62b05fa0bfc3e4878485470a8c58e4b2593d6128c204843e905b04f477d84c119c5112617b8360881b102c2244015802a1af41fc412d8c9a0dbc2e4882d12620ff4206812c95eb103c46d4ab589fa13dc4fe47639a2a1d8a51fc347147d2a6e61b844490d72834280886a907f205c41f43938a7234bc1c94a3f824e0e14736831508220ffc6fc4a079a5e047c54084c11a01048e09182270432281a508c62d05fe11ca091c385079e0c6c0918df8940f0e147028df9062928061a88e5e8463382c2d3862b0461275e2e589d71385087e78489bc83ab14e40938e9103aa136c260821e93f708a46bd49e18c6a3e124ebc9bd1e1222624eac0f71b5d0c9e13f832704f1086e57f85ad097e130410d49a78502377208dc9a70b9627c44ea85cb0236233647588cc93ab172c4e149af8a6a1a2c68e49a7975a046a4cec33b05d22a1210dc22b043600aa49dc0fd1461248605a80c30961240e038834104fd) (ReplayFast.packedGroup 6 0x1f41af89d7094a072c1208aa2873714d47a78e891e1a1ee2172c09311420e6c4ca816105ca14d41c38c1b026a17421cdc16102660a064ed84f313a1072e6a580bf1e1a06f4238411d823a0bfc08e81610bba0cec45082e911b637743d38e9d03960a041cf4383818a0ee466a858d0aae0ff219ec8c513a1079e328823083bb16ac21d85a6823b0eb408e417b8836101c1da411d82c20e6c1c08539023a0a94156817b0102025c3c384071b5a077424b8e31097619445588b93031236920eec53903ba047c0f1886d1aa1047629c838102c2195419e83830fb638c408e86511562106c20381191bca2a441da878b0cd239d4742808b00e60e8434881e6867b0cf408f81e308023aac0af44018a7221321fece3506c321641b043b983d614d41c0882a875b0ba4450439f9ab6169c74e8e711e2d0e6e0b0838111420a94156833b03963b9c14286d9030209d46f98d5a83970e7c1cc81ca87070cec542436183d614d42e78f70861b070466d42f783b23baa176c99110410b96206853f09e620ca0bdc3810a7218cc333817a82c305844884281882610046ea41cb841a0a642ee88d51c4905ee4a9879d0f0e101c20d8dad051a0a941dc838282c3072c45081610c7a04b432b877319a23c244f189df13e238644fa416191422bdc083838708be1e740e5817b073616ac29782e5061a0584096863d0cae1dd438b8ddd050211244a542e591422bdc083838708be1e740e5817b0736169c2ee88a115ee041c1c3845f0f3a072c0bd839b0b5604b431e86570eea1c5c29788d505ca3ad404b84c90a4e05844a182f7134e0d820bdc52f05da0e1c0bc817b1dde16ac1a2830d083e0fa45f341cb8c6614d41d6810715be0bb40e588e10c4612342d585a7086e12ba050c2e901410eb61fe81068737165c548809705c905ee2978af70a4a05e477785ab082610043e487b302f6391414681c307360eb21fec1eb070218cc4d783fd0c4639d42d5808b147a35545cb449785d23c241bf86330f860ff473a85f117ad074e15a83b103a5120e0de80c488e3162424b8a8888a71944317832901150ff63458528873b02cc1ce438b8e620e2a1f8c8c9079f22f427e88a687830f0422343a98042008c2ce434986921d0a1c5cd0712ad0a8e02682a2870b27944e984ff10710dde66a859086db14c4748434f9bb2280a1a4c3490a0613dc3fe43498ffe13ec4564337943a13ec42f431b8946116a18bc53b1e550c560278a9a8627129c67f42fb84a20bec03942ff881e3582114ca0b09fe290a049c22913ee024a114c8c70452024c19b822685f71dfc19942f58752022a118ce7f06d9089e17c83ce844310ec26c4113869223d447f4093822608841148093069e041c3c1823104de109c4f942218226024c1a78107149d08662ac80c4824f0dac1d5836b03763442091c5d71e4504764a2882e81270e1404941179bae11c2049c0930b8e08a417d811c8127045c49f8093023b2c0c46340938126045c3138b52822f045c2f88113020e0e943bd41178126048c08e8b03062a049c08b8b050ff5048e34384b6823b045c04981230a6a04740f28e5c8247045c17f813c822f18dc10c866706ee0bec2e38bc90246089c08b8aa08433024c29a8221079e2c1418a8219044e045c17a831702463a3c03e844d03390bd61108315022e0f3c113821915a2024c69185350226175c13582f5004601f42268e5685eb0e942688107126e1522110c64d012618b4110855509dd08867c38a1083ab030c3ac409383aa0bec581809283ab044c0ea8123063614ec1c541d58052171411081d50b4a231a0eac5c5005208840ea8483118d07562e2802904420bd435981d48443088457642f58b8a0c4c2ea82f507fa15441f842f586262b4417a859908a517562ea8ad10bae0bd22dac5b50b6632521f8c59907e216f20eac5e103aa27ec0b845c58b8a24fc4f545c58226041c4f9455187ce17042a883cf04a23dba229c5d51b310e2e39487968637300471f43138636044c1d2838b01160c4c34685c487170c4c08980830246041c24985f70be20b541c585d50c8e114a1c5c113074a24dc34685c50c4e385c2a4826b079d0d264ad8983071624a2189c313063714442f843138d02239c1898b030c5a0bfc3d743138692239c18d8313022e18b43d7c62108e61de2340c8e913f6227a321c01d0052020c7b28e80863f190c340831f0f111e6e4a688fb071e0e4447844538b32114a1bec37d14a51e0e08388ce8a531994294477b926e2964654455b81ce0ab21a6c0bf01660bc21a3ce3b096a09f219aca591979044e0898ee913ee231a089c347069a0cd41a387f30226231a2a8c5d7120d0df62e58a4c868f0df41a386371a32189c4d7453f8a021032262c5f1014209941318544867f177c19f43db831211c21a3c34706fb088411488c68697399c2914317862e287a1a4c229113d04864c78ebd024214fc5164347866a1e6c1a387b50c421ebc3bc83470f6a3b9450843399266195a19ac33916260cd219cc6270cd20ce41be83471a320c541318d0d1e310ce61a4837d0c6e0d1c2628ee51a760ce40f586450a6a1a2c5428aa707420e7c47b80e105460314253855b0b190ce61a484c5068e0ce47618ee5066a0d2c19f82650cd20df42a8818907b50cd626283490ca20d1c77886371d863b9419c81710d12))) (q (q (ReplayFast.packedGroup 6 0x350c49181b701f619246988f590c5e1684213435d9b22347c20584b286970d2c08486f50e161c3470e872107660d721a5c53b013a0e1c58b819f038a3b1a19fc4e71c9e1ce434f850a8643147445a42ef891a17f20e7c079111102f60f1835105de0b9c0e78163091a02f455384b1038229b205ec1c30dd6191405e41cf839e0cfc0f1835105ce311c639827118ea180c7178c76839f0cfc1a881cf189a073c190807b06a2095c131834b161e16bc7508ca3195e322463d81a708ee0364380434b84e20d446578cb10c0632ca0e7c321067e0d4417383e31c5e073c1a3c34704e2095c13187a518fe32447648cbe868f314c2d985bb18a2096462541cf85ce0d441908e2f067e050c1d78f0f0e721cec34d8d71039e15dc6278cb904ae098c6468bcd18f90c861a3832106a232b21a3c321068e0ebc0a181cf0dc61afc1a88cb501b211e424d434786420d441ba433f8642078c1a88143075e0cfc73b86ab0d360d1c0e7834b06eb15dc65a434b82860d440f1833f1cee1aac34d83af068e073c2b786a50da2365c1a58ed909c6158c1b0c50d180d0d2e1a88577195d0d1e1a881e3064231c40a1835103c6070419f8e770d4e3834373834706961254214807d18ad0d2e0f1835118ed0d1e1a881e3067e31bc0a18e770d4a365c0f1835107c60b045958c6b04b231d219fc0d101aa31ca190c0830922070421442a78a1a158a05ec07f017a29b425841e787320dd418081e7054d0a2e19087110dca14f43918dbd0b1508be14587ca843b08bc10e802a866b04ec5ce8138820b18bc68381051b710c5602e807b08fe37c2186c2b3182d0926398841c8483015418a4233837e3dda0ffc1ff012608ca115c4eb09da341a026c04d171615ea10dc4770ded083e018879483df00d4030855d01a231b2090c8d717a503360668511105d0336149830d0a55027e08588e280d70cec04f863300d60f1c10780cd133a048200bcf5f002d048619d8360819b0cd42078a9680d7027c19d82410492033412b825f04a207bc0358121150a0cd2090cf5f002e3d5419d821b081e333c29c883d0b52048407c8f0083df097c12882491eaa1b641de8d671eaa08ac46740cd813e07bc10780cd06763d5429240cd867617744e5824904820ebc267840f068e0cfc08d822b18a2326c655824d006a327c06980630d4e1ab434c870907f203341ee87e918bd0cfe7aa88ce841f027c7aa83bd013e3d54319833b105e1a2c29884d1097a0e0466c820e8457005c20a85ac83df027c19d81ef0bba272c115833b06c20cd67aa87788457027c19d81ef0bba272c1248241081e0cd419f822b107a19c433c8516866b103c10d8acd04923d5419d812083df027c7aa83bd0492090404f83350a6207bc19f822b1f050cfe46e801683df027c19d83350a6213440f743359eaa20ba04fc33b161a027a14bc52f069508c631a806b1f0609041e384da813f14fc19f8779067608c414b853f0c6a0f1c57782ef05d239fc5da8381024a14e40ce8d47013d08c629f833f0ef208c412085510a7d08c629f833f0ef20cd41cc837504610cd614b82e905de14fc1c083350a72066c0d084af1da2137a19ac53912a90a5e29f833f0ef20cec19a8297074218d41e38f7715dd0f1e30f841e866b14fc19f8779048214fc2a88297078e0e641c08539033612bc26d41218be2158c0908334878f0a5c1e38ed2852f0a5c29f4551824a100214bc33f0ef20cec14b8285036604ec0818bb509b514fe19d853f0d16154458488c68aa307ac29f454999121214647453f9a7220ba295c5630be233843ad8cbc8a53176c1d14525961a1de2281ce9d005608bc42e44fd8b2e343a268c2250c6637744978d1315bd0e7e1cf8d308993192c34386248707192c47743618bba1a2c29a8a85154e35cc3a28361097a0b9c1c141ef8d1607bc46744bd8c6602aa118c301046112de2f28a50895f06e475144a78c5a0c0c3208400822f045c25544a583020aa2238c4710801125e17488c888e30494692445f85d2027a1b0c38107422052107c68b150a2a9c6b982e70742083c1b0441f8c5218b4631430d9cfe0c3420f44598bbe3bca224c7bd0842137220fc52b097a0d2a209cceb1ee91036138826b084d0a9e1cc8cf8812f02041534057812e088c0358411024a015a200c8851dd90ff629a81e50b210e7e04e83870a762c5c1cf819c8647085c11183230e0d0f564bd8e96869f2ad41a743ad9b120f521cfc0f914610e6e6e28a311b9d0c2673d813906123b3a1c9c5e9177a066a107c4bd041d0d861dc83611a950dc666085bb192d0db61a8807105d20dfc1528a0117590cf625f86f8866f176432d42ff8a6a292a17ac1ad0d610bb62cd839285cb0ffc5d8421983461592107c6450a6a116410c41cb866e13dc281885082c33a1c2b540f18d8e10b2036c4a900da03c208ec0171e122282010c38708bd005e08e8017132a22841c38021081e3a7c3c34021839622841c38995002e058432a80210ba204ac09a8778839722840b08371002e26542e881350679005e17282ff02c20b940e5811d11420e1c00b80210f0e0bb4203841b0976194409b8e69026a0bd2010c02100fa2a6a00bc301002e1e1c20d84071b5a165c146820e86bf0cac13f42f5880e0bd41da41cb8be2079445f8d2f15b6047c540836d0982396c230841b0736) (ReplayFast.packedGroup 6 0x2272075c06d191e05fc63481ad000202cc05a80b714de316403a80e5189600bc0758c8301d232340368c8f08f61f0415a82b1190a0d8c640410580ba3222036c105000201b40ad8c6b02e603a464685cd0dc61afc3658c8882e7069c1558c8482c700bc0b9415b816e02d40598a6f18b2039462580e9191a3514082c0b300da0004315862116c22d8c0a18de281e3312c2ae86a51b2e367c644406d81e232240368c8701ba316401d80e9191a138c6cf87351c1a05d2078c4e300da321c0748c8d1896322401a8bfe80db03a4646816300da00040828c4b01e2052c0a48c6b065a1134632410581ba316402484e30002188431680e9191a02c4196810108e632240a78c65006e299464583e71c8a354a078c06d09c600040748c8d189603c4635832d19122f6c34d85cd034a31a41b28d5281e300041968101117207b466b406d89c6000431586210c5a03a464680b7016a02c45b08b63190a071c62c806d18d603945bc8c4b19060ad407881ab18d23224100889d0d4a365c76c8c8b020a056a100c14902fe3192078cc4b005e01d40638dcc80db32140e282011896039c02482850402312c0738c8307620ad40d381c718b201d4271800101d2323405980b10aee01b40a1814718ca35fc6448de500ba0f74078406d80ea1b143e787c500da1e32100c1a7038e31640748c8d005e15dc0edcc450d561a6c6a441c781d2323406e80e101be312c6418c6b0762069c1e8416388f23222000c1db18b203a464680e11906058c0ed8c59038e312c06f8c6b029639e40748c8d03b631640e38c4b01be31ac0a5857701c2320c00080c70d561a6c7508e471909076e0748c8d03b6321c100820d952a3222100c1c702ce312a0edc1c71896076c0b341e988ee322a0edc0b1016e000405a81db18d62de40e38c4b01d232340598b6116c6050c0a48c651eee03dc27684eb0e62078620e815a83b7071c625802f188a1a9c7068172838f32240748c8d08f2039463580dd18b202cc365874b0e9237a47068c2d18ca05d4003842d09c6053c7bb417581ba31640b9c0c70111056e6418c7902b600364bd8086800303a46468c8f0ae2323c0008c5901d2323423d800d0e923834063808c801b03a464680c7093500066448c8f01d232340708c83000200340b1c6071925003606e8c4b01d232346478163001a321a0b1c47b006a1d82006cc8b07c6037c63581a901c2320c02e80e9191a11ec063800d190226dc6f4873c801b013c64580e101ba312c0748c8d001a056c14f875703fd056e6258d9b18f100360748c8d0d4a365c0068dda800303a4646847b018e00040acc6af0d7e126a000c0e9191a11ec0638001093504460038c44801b16bc2fd400181be31ac06e8c4b00ba03a4646847b018e1d2c3a38de9022224d4000872d001a050c634842d09c639fa088c0e11906037462580e9191a02dc15b82b119263204088845d19fa00a41ee82a11e3a1ba42d781c68223037462580e9191a11a47458c86800301643a587470d5224d4000806081d3031c07480e318b203b46358c4b005e23cc62240fb98d6312c0a28d7f18c902be5728ae30cf50286112811c8133379438c40218c4619943368f09044a35a42f885ab0042022c40782ad04e209bc05440218142368200ec633013a00740108cdd0c4628f46ba402198120264334801d162e0e1c37d80f900fe02743198021043a10142968d1f17720da46d88b3c8043007458b83870df603e403f80af04022a4401040af884e0b141c3801d0df601fc58b80f910ba2ab404c8669013a18cc0bc8173053238dc27e84c30a3e102c18985db1ab1026600e83870df601fc30f8c09044a109c162809902e602bc22a8f7e815f14ec6c881630a4102666048387003a1bec03f8b1701f218746c18225004316ac202802b051a05f200ec01d03ae07840108099015e08941c3853b013a067c3d58969084e3a9c22a8f79153605d468040af829a0072010c01d015e008404e853b070e08942ed87a11d3a140c54d81111ba10086057801d03ca027429d8387180a03ec0108159033e08942068e9d0a0605d454d40fb803a079429d81e1013a0e1c0ad819f0a7630146df809d044a23ac1a08969084e045c59082c504de10641068e9d1ba9008600e81e50a76301405781db01f6008455688eb026635620edc01d03ca14ec602809d070e3a742818111033e05d40bbc225153500866df8107003a079429d8c05015e075c0a1809d01f625a421382591e122954168802118a6059c6304021970a059c01040fb813a14ec1c385a3043a285c18b40af880a16546ba402198b616ec62c401d813a14ec1c386330042024c0578029004e0074202852d1a02347c2be83ed0cce0d72057c093004202741c38633015e127c2be87151cdd02be11280fb004a027401080990a7611bc69884151b860e1c6df80af15363b047228175024204d41de40fb813a1eac01080990a7611bc07d84551a6210541c3821d1a120e6c4b48f79033d03ee0f481db070e18cc5348bdf0b02342c10e8806804336fc6a681770a7602741c3863301f6024c3468bc119ba008466f8e8d1d9a0804793802706bb2f1474c40fb9b7e35340bb85db0b4a03ea0bbcd9101da0d7207dc53b180a05dc6df8d4d1d963b3407d41778bb6140a07dcdbf1a9a027429d83870c6605dc2658d0b033e)) (q (ReplayFast.packedGroup 6 0x31a457e82f51916263418d40ff80da32340468c6b01fe000e0008143011a31ac0368c8d002a31640218c4b0366052463280eb19062ed4226865101ee07cc0bf83af18d2048c6428a2f1cca000c51f8c810abe0b443f58c9316b61c0c63c4123811a31ac0218c4b029231940008143036606340f98b6116c60eea075c08d18d6010c625814918ca2ed40368c8d028603ac2bf85830942211c0918b7d19ca024c1c38c1a824701b4646808d18d603fe2bf8043189605246328bb51aae1132075c08d18d6010c625814918ca2ed4226865101ee06cc00a8c59019201b46468143000225840bf8c85145e39946348a3f1d4e157c64087eb0d722d6c63c409180d604fa021c06d191a050c14a8c8701223194021808d18d615fc6478c891c9e1cd434c885a812301b4646808d18d6010c2bf8c8f0b06050c14a8c87182a05fc251809318d232240d68e4f01221cd47818dc51b4603cc514845b038e05a2021c06d191a050c14a804318ca024c048809f81ee3c0a048c08d18d619fc5da404380da32340a18295190e023463580010212134c0d98e5b008619c429d852f030631a40488c8b124236ea048c143139a273c2878385191e340c2f64043828604240468c6b000206cc5fb8e93002a067c07f8e7b1cfe079c2718e990a1a130c3e88c89187a2e04645401580da32340468c6b02862d8c0c481810322063c632809f002a119c2358c8b190e0f840218c4b0db23c6c644847f10b61cac55c8d97160228142164043811a31ac0c48090802b0234635818918ca05cc04f808d18d6060463480770312319407a806d191a050c00086d900860a5421e8c8719223224269805d07be005464184b1091e1814649409f811a31ac0c7806d191a2d845b1857c80db01b40468c6b031231940b9809f00da0234635819116c22d8c0f58123079203aa0c3c60d1905048e0a1806d0db20234635818918ca32240008c390bbe396c50280c6813f01b40a186d9011a31ac74984b90366024c0c48c65030231a4644847900fa126404f84e315fa031c648843f02461ce434f860d1906061c085850111ca07443018c9283a33adc6b68c8f038f143c64541878ade0374282412399123b642198c8b1e6e1e9206ec12d1921031e0008c39190e0f7c6cf87350d323da204fc06d02861b640468c6b1d2606cc09f809f04e2175c64186070be2324a04fc06d028601f40468c6b03221b640c48b63046212e40498c6519122d84648811b12be160464784e7013e27fa036c0c7190e0234635806d176a31940b98143011a31ac0d9813b003e2d845b1813f078e39fc5da800118720e8c0358e930a6a338c0cf83870ff502460a48c6480db31640468c6b0366050c09180dd0272007c04880cf191201740468c6b0366050c6bf8c65006e39ec634813901e600940c38c8503562544640830900d9061e0d98139003e0f0c0ea8b7c8247138c06e80c7190e31640468c6b0286194409a812318ca00dc0c38c9106de046c0e88b7d12c2348c64481c71262299452a8c8b09261e920e8c18718b2031c64380dd0246319401b813509c6023463581b30286208c18181c799220dbc0008c8914ca322c4a3804918962d7c3d282cb092605b20c3c0c7190e048c6328143000230e40b9c1491895048e271808d18d603740638c8718b2050c0008b6116c605cc61c812302c6020c6458c4b019e1b9c35a8de902eb3b646444123989600bc27183e7024505ce0638c8700a604d406e808d18d6050c5b08b6319220dbc08d816300520fa41f587ad14623bcc2008403132d058e02981350ca206cc015809905920f0c049817f12762e3c440415b89c62d845b1898d0247322c089ca65191103ee0418b6116c6078206ec0c7190e03740008143187203ae641860d192103a60248bb501ee04a449d8b3104560b9206ecc59019e312c01788f31af9031e1068c58812311f423d8c931d6e323a00ac263053a31e4640804103f20052046c14b1896050c000808d01fe39fc0488c911872051c6328045012619fc09440918286023473d811b0b9239fc32881b901fe01fc0a58c4b00023bcc0a38c65008a024c0398123025229540c384bb0f4a129c27787f710450236046814718c902360a58c4b0286000402280f7012601cc7818539011a22e46d78bf909d619fc11083ff19220dbc08d82ed013229543fb87a4811b050c0a58c4b00020114039809301ee3c0c6448539038a323c66d808d052a30e4204893b191a32442c4857509ce02443e884ef0ea618846428ecf02260a1422f8f14812304f450a8bf902363824523408d81ee050c0a58c4b01263c0c29c867f046604f451784d880db01d478e8c9301120b0c6b1402d812604a2000c08d18b2038464180dd189601b464780eb18d606a40748c8d08f6031c0ad86df0d361aa4770860d1902324400081ef1ce601846438c79005a168c14f81fe800300040468c5901ba312c0708c8301d232340368c8f08f603ac63581a902b61a6c7708c81041602cc05a814301f60c04048829082b7023462c80e1190603740368c8f01d631ac0d480e9191a15d400080c7016607440e683b10286321419680fa811b01b464780eb18d603a4646857508f6031c24d87491c1a0232075c0eb0d6a02cc05a80b714de31640728163189503ae0758c65016602d405b8a6f18b2039462586a90292) (ReplayFast.packedGroup 6 0x234625404d8ade000c06881cd0dbe1a6c354804d1ce631e2026c74108d62d845b1881f053e01346418c810a923b8207cc03b18b20624635818518d20694003856f0006323406c81cd0dbe1aa407c8e79189503e6646803b18b20624635818518d20694003856f000603640e686df0dc21624022814f0382133c7bb84e30a0d03c623481e9093503a63b38c82807700ec036cc4b005e01b201dc03b190e001c0008b6116c603c463581e5187232441b7809318723434022844d176a03a41ff816304ed03c607880070076321c0008053010a14d40018b63038a16242c887b70ce6067403f80f9037a01140a78f771afe05ec61c8c911e46046c0758a5481e300ec0468c8680770fcc003853516c22d8c01d8c4b008a053c792882d078e136201dc03b00db000c3784015899e0112003c003002a03c40038c8700da03f42338c5900761bc40228c4a81fb03c4091806c81f701c43bc406d802a01146258007190e322c1f080f10006322423f80fb18b2227403686a509c6139c3688c8f08a212340e08c3081f7322c0788c8908fe001c6438001002a0114625803500b201ec03e8189030a31ac63480d1188a38840d286a5191e1b4c24681c1005b0abc062400781e20004003846501fd001e00a800701e200b46358c890872312c0018c8b01fa06e40c280fb18b2323c44e806d091a1a9427185650da20d8207ec001002a001c078843719220dbc0168c6b18d206946448c8b08fe10e462580d1000603ec647848d03820314157893909c615aa07dc4e701fa3b5a016c0f700a600b2078c015191a03c4643805301f615dc63580f7005b053401640fb81f6323c0788c87002a000c5b08b63022e014c07b814d089a2ed409487910ca20be411384eb0491045e00a8045189632346358125022e3162092c0d9000623f208bcc4b191a061463481a50ef903ee6468015008a312c08b80fb18d5045e000801501ee03c4643805316c22d8c0c6814d089a06cc09482f90e3a0eec0f940fb83521df2078c3f3000e0054220804581ee01140a7802c800f001c07880fb190e312c01a800300ca1a9c34c83fb1ad626d207dc01501e2053c0b840f1800e321c00080fb01e233c464689a9022e062c64441178ac614340018c4b0aba1a943688c4119161244088c1c10ad503c607d8007190e000c00084e319e2323407880fb000233c46468d0d008a01cc635857717d626ca07dc6550002323c07d8b990ce204446258045024904462718c8f000e321c0018001006a0444635813d0ae232340c48116827b000c64784e3000e321c01a811118d6053441441118ae62d9c62240fb8caa2ed46358007190e000c2b9833f1911001e644800701f6323c27389a881f70054003829319120fcc08480010a7a33c464689a9031613a42728c4b01aa05340e08c6b0ad615dc248849513361f644dc8c8b192613541f1874f19a217942f58683034e37aa003c4e31912000c09e8c4b02b605d464684790222035463580071b961abc07d4007991200540018ed9085a322c0038ae100c223cc62c411188f21b2c3a58de90d5204442164175800611ac2328c5900da322a0adcc89002a000c0008ebb07ce322c0368ed918b21ce40c481850d3631ac6348ed7034a323c2e68db5191904f60298001024b053c03940fd9b0e3b6200ac015191103ee44e80fc802b049400a8c8d099e000c5b08b63027a138c25d80f702ea15dc2b88c6b191e34340c4814d089a13b46258c590f1e05cc017806d190e056c645816301f505d609e84e3002a323409284cf000620a4283814f0d3e2f6c625413d824a26a408f8174824b005464684cf024a04f46438c890882062c0b9818318b1062e0a781748307322409e8c87002a323426780031b3e1ce434f85070aee0624635413d824a04f400a8c8d0006135c21d8c4b1912060c62c818918d62a042bb81751095060e001889d0d5e1afc5da86cb18d5049609e8015191a133c001800116c2138c25d87eb19122a0409281190cfe30e41ff8c4b17b61a7c28385770ae231ac6478189036e05fc62c806d1916020c23089ab066905ce6cf803b082504f608f813d02e6000c644883302eb139c4ea8c8e82e704647798015027a10fc207805319220dbc0018f2301d620d209ec0151a8e1fac204861f0bde34c41a440eb8b9621a200ac11f01d60054645813d1c3e010a09ecc8707c2133c2718945032a316401d83f50e56365c0ba4015802a048e00080fe8087000c2b1804281d7005400080eb01ff122c25840eb81d610e46258015000232242678c8b01fe323c24684b081ff0f8c00184e700d201b463580fd83123162075c015095502360a7829480db10d444e4015823e133c00a8c6b00da10242328c8b1912000c00083e300d233c4647406d96c22d8c76284bb01fa0f1c09e4015802a1fac0018af305be010e3298c8e802b14dc001801508ca322c32e84d70a42323c0bf8c690a1e209a00acda709160f6a001c00102860234635806d191a010c6258149036631945da844d0ca2000c00a81f31a7205c425d8a3f1b4d00565b1808d18d601b4646804318960524632818b16c215f2001c08d18d6010c625814918ca05fc0758c83011a31ac0218c4b036601b464680030942000407f8b4919020ac42bf8c8f0ade05246328bb509c6113400a8c59019201640a18b6116c6)))) (q (q (q (ReplayFast.packedGroup 6 0x1bac03f807d032d01a60048c8b1902321c641806904d631e459786ff0506113a034cc830c0a3242007cc8f000200ec0078c4b00d232441b787f70dd6324c3028c8280d310e40e18001091a2d24640826b04e231e464181f9000e3194000873f07963162007c0d1000e31940188c8f007631143538e0d001e022462c400f8d4e35dc3528e2b0d5203440038c65006201640e18001091a2d246408389000601f43fb82ef0dd6324c1578c83050e073c1448b2f001e0694086403b991e0024645800718ca000c0008c8d002203642bb8c5900fa1fdc6498069189600c401d8c45190e1a943578607009e38ac35f8c8301e20a741518c8118f207e41434069991e32340088c59000201f43fb8c9300d209c43018c9080d3004462c8c8f191a000403e87f71926181c641402d86de00043068603190606d4649400b8c9e158a004c00b191e32242738549005a001c632800918d203d403c8c59000601a4643812308d203e4646857113521d7c21d850d1922146c3d285c1109e215c50d402d8016323c0048c6900f23164225800100da3234245846719123d2403a400b800e319403c8c59001611a464384d3007e002463480f500061db436786bd07f5002e58c8c870a3212440038c65001231a407a807918b2000c5b08b630eda1b24122800b18d606447408af71dde14340b480a303560e5c6428c4b06620662005c00718ca002463480f500061db436681a51af232340e080e8801301e462c8009191e0604635851d09221adc643808d191a34140038c6509a600fc1ee83f519121cbc3a586ca80130234646807918b2112c0018571030231ac0d480a701b2073436f86db0dc206e40048c8708d211740828112801303642b880030352073436f86e10d9a1b6c041844b000e31940008f3f0012002c089802d126901b662580d500d9023603c8c59011a323c233848b030231ac22e80a78ae6001c632800307ba0f9c6438c8909a6139c053408d8a3a218203cc0070002021403c8c6b024a0044647808d18d206f46dd851d01fe05f41bd8a371241023603c8c6b024a323c0038c65002203d40d281c101d21b3479f808d190e1b742b38da30ec903a636f80fc80f3020c0038c65000604a462580c9113a045c634898901d2004403c8c86822f04a462580031912227435386990896045c647800718ca1474008856710b6321a094c1290093001c6328003000206cc0a980730032012409d8c87158a25d2094cc89000e3194001801101f210f46438c9109a6054c0948c8f09ce393c39a87391aee1a7c613850918d2046c73d412982a6248c32f8e5b025a2112092c44b022e001c00180cb035215cc00881cd01f21b7c6438de90149045e62580c900db01b464541138eba365c23d85711916000c2498c891926139c3018f6b0b721794661850b0bce195c2a683e50e5a1452036c06d191a15c4625847b0006001c632803102b20182036cc4b0002122c03684b1000e3194018800308ce043e3788c5880db001c6328c4b0062000c03086a51b2e1d740368c87014b393c644406d8ade312c2b3850d0a7a020c0038c650062000c0008e59192232242a484e70d82153c64981af014a3212008c06d002232341358c9104c6061a008cc79000e3194008800f191a033c01b80890d6a1b5c1094011800e319401b800300221bc46254011991a322423c80110226033c0038c65006e000c00080890d6a1aec6f486cd0d7e043c24d86cb099e15c42788c6b191e10cc42981170876324430687a50596320a089cc8d019e001c63280370006022435a86cd021e001c6328037191a322c06780890d761afc23b849b09e2044a008cc8d190e000c0038c6512f21ad436680cf09a61db40088f068247001c61481230a5e203a091c001000e048c027846907ce10940418b97024a203c0038b61098615846858523043a2a440c081dd02be0cd2092c4691631048e6148ae0822f2b8462c8c89000e3194000804900e6054c6358c2d0fea1b2a074c00718ca03d435286a7048a38340b481ad0356323c642849116fa03a207fc94102f902360038c6501ea000c046876d189603e464340fd800236ec245800718ca1b541ec80fd19063a9c164835a81fb001c63280f5034a1b540b4850d000236ec07e8c930006035c0e6856f0ace321c0038c6501ea122c001876d0ae61b246478d970aca138c64484870fcd03f600182cb05ae320c03b8c8481f30f9c02484390d2502360038c65034a3d2c64680d11312321c2b3850d1d5101e6286856680ef035c1d34075800e319407a84850006139c3af850d0ace321c034ce4f099a1db2026c04d00ba320c00086d3056e0ac46498c8101020294122800100d2322c04087f7191e001c632807518d203d4287816880eb02043fb858d03760d9c3a6406989261e045a4404d800201e403a807b00ee320462c8c8b18d20b3c1f38469064206ec1b38dbb0b1a371a01dc55d1bda086a00ac0351889001e003803b18b2000c0268c87002a32340c48c6b030a31a40d2856f01b2073436f86a90aba312c6f48c891b3e138c0c54015809a321c01d8c59031231ac0c28c69034a001c2b78003002a312c01a80d1039a1b7c3548060802b32240268c8707be00ec62c818918d6064c003800316c22d8c2bd8c8f002a01a2026c03b18b20624635818518d2069400380f9009a) (ReplayFast.packedGroup 6 0xaa07ec9450ce23c7a07ccf05055103c64548501100503a652789f3003a233a06ecad315aa19ea06dc35301b5006625d801908e5016e02d8f1080330404263802700322b143f8859f0891036e3448cf50bb6177c4de40a38142036c05180dd137a265408a889881bb11b44f587e1129e228206dc0dd09e6036c50440dd9446036e67380a101460bf414040a1869e028c08f80a1148213dc4d48f1b13b502860518a811cb614e445f841511260e1c72184c1097e087405040a38396036c42180a301ba13ec3c9894f100503763f2894f1165036e51184fb10cd028e05184fb1351003e06c81090126003c08580db01ba27b206dc0d90126003c08580db021214e455880e90b962882074c4fb01b103764dd8f1b01b73d1450540d981d6219206ac4bb1ead033e4dd8ce10be217846648ccb198e11e43f383df0e6a37a434c874b019e15bc0b884cf07ea05cc01a89c0819f1bdc24d8c55019e2692066c2b103f22402065c329077d031e5fc83430199029e0498356814b046c32b40a3937a208400e87f881433d7408e408d956219c433e4077834e01da00bcd85002d011e02382fa8113205c114407f93422ac203dc9bd00ea01b203cc033198a0c3203ac529138e00b444c406d937a241400e887880d70e3c1a54061897611c2026c11b001e01340308a5480d3201443b810b1155018608580ea809b046c50540498bba22ba021cd8d0d1900fe33d861906d500ee19e8770806f3bec0b7402d803a028200fca0909e6288a008c37f03c614ec04e819d06a20ba453b87ca801f10c4476400981a62cbc0198736800f0e445f74003816a0b2c1234001801e31ac0048c8b000e31940018c8908fe0004008801f02a60a5464380491cb6134c3f3843d10761cd46488ef31aee21143b6811b01e6066200fcc4b000e319401880010012322c644800308c500460008c890012322c0038c650006323476c8dcb0d5e004462580310de500460048c8b0002322476c87390d3e003c635801103ca15bc0038c65191a000c28580c701b900460078c6b002231640c88c8d16c22d8c00f80d501b6312c64183c91d25007e0078c6b0006001c6328009191600046448ed91b961abc7198c4b02a6004462c87351db606046348c8d03663ab4647802d018e3242000c01f1896138c0078c6b1912139c6478001003236bc0f2800f18d606cc0268e8318b232340278037190d000664484e7191e007c62584e3001e31ac0d9800716c22d8c01d800103ca04fc1e3838315de0ef2000c00f18d606cc0008103000e3194018800f18d606cc0048c8b19120f8c02e807b0006013462c807d03023a0c6348c8d01ea035401b8061190e1a941f4868f03ea00aa000c00f18d60004678856300220a5c0c08c58807732242738c8f09c6003c63581b316c22d8c01d803f03c604fc73f83c7052e010a01fc4e31912139c647803b001e31ac0d98009007e3c2c59480690a5e149a034c4e7191e138c2b1403f801e31ac0d9800109c6007c64484e7191e00ec0f98c4b000e3194018800919160f8c02e807b000604ac01f804d18b201f40c08c6901ea3a0c646844101aa0fa40308b39005501360078c6b03663a0c008403f803e312c0038c650062000c087800f18d632242738c8f09c600240c081910a4e158a01dc00f18d62d845b1857f0b0200ea00fc4e3001e31ac0d98c8916c22d8c0a9813f0276007c0358e9309ce323c2c08923007700444af8c58806f002464580030aba1a943688dee801f000c00781a9006e323406c8575039a1b7c644800919160f8c6f48037191a00fc6614037809a1d440038c65001e00dc64384d30ae6000c01d8506809b00dc643800f1b2e029201fc4e7001d00ee2738c88806f003c0d4800718ca000c2b98037189610e401d81cd0196035c62c8c8308d60f141388f0d007d00ee36e8e0d007611ac0038c65001e06a42b98037189610e478683c50db600246458481000600fc1388c830956035c0e98c85009a322201fc07d192209dc70782bd0f4a270a01dc03b18b100de01881da801f0024645800f08fe3222007c0371926003c64281a7191e0024645807b000e31940008069189600c40688075007d01a601b8c93001e3214647800100da041403480758576070467d406d991e036406580d7191a3164641807d0382383a034c0371926003c64281a70012322c03d86d30db637c439780030ed201dc2e6856f190632344cc843900d2321a01dc007185a319201bc00f190a069c0048c8b00f6001c63280030bc60b0c01d8c59006e032c01f8c8900ba0f8c6f58a73068e1b6c03b8c82807f016401f403b801e321416181a70012322c03d800718ca00ec62580590062034401fcd5d188900ee01d8c87001e32141618c8f00022d845b18c8900ba00fc646848d0e8211ac21c83870af612b201fc1a70012322c03d80030ed500ee0828009191601ec0078c85034e0b0c01d8c4b007e035c6418271192201a43958d9718923222034c00919160f840038f6918c900fe0048c8b00f6069c16183e1000e3194269803f1be21cbc1fa403b80b203446ae8014801f0024645800718ca003c643803f09a60f8401d8c4b002a1a9c34c83f48077001c632800f190e134c6478003000200ec64987cd0fee316403f87bf01ea31a201dc007001e323c0e18001007612345a481c500d2)) (q (ReplayFast.packedGroup 6 0x18440778e0f1c720bc201ec03f007a06fc17183aa807f00fc00b86150c2209bc12a85c2807f005c01e82e3179619d430a86770c2619bc3188107126e00fc14d806d00ea09644c28f311a82111a03ac6330c6209ec2eb89be80db1854308825704e2170a01ec01708ea001a00bc017007a18c4137804b8be2047200bc6310c6600f4132804b00da09c412c826f0bc201d411c84e3002e04cc08740178c6a17243198b3f000229d400b803303ee1dd43868005102e08b40328d29042901d63088619059201d2025c03d0c6218cc2f086750cee18d431b82e7009602f40878c1b0471043e3198635107d02f63088617017a13ba025c2e9024900f63198631022a125c08a803d0c6217c408c403d8c6204540878633137600f4025826d0eaa3d0c09281311efd012e3188a550c3219dc08f8b43179624dc02580010b6e2f4208fc631018233a408eca5917c900f63198631007a18d40998060807b045408786330c6204744dd811f024604dc09282eb05c600f2092c6330c622322091c4e30c2218c430b80a71eae022208fc631022a2954319811d06fa18fc4dd810f05b6186433b807103be04cc79a8f4316863a9c7bf836b19ee23e45f78890823b2f8413681150c62001c7a18ce902332964621411791e6018a08ac12d0be2310c3198a490c6612da087c6330fdd01ee022808880eb0ccc083406d8cee1e8457c4007937a01d408780070cc226f4036888b003a259a036c9c900da001c087807b112e164c1088115012621ca08acd2d0c021eea03dc21f000f270c003831d00f5001e4e4863f113216bc485809310ea043c670800701b625aa003cd2d000e084416d84271329044e1c8828a821f22644de802d138d01be037890e821b024c43a41058a6a1ea460d41038b76000205ac5d7183d01de03b8c98802f005c19c40a5944222c400e89d880ef16d41b8405b834e0ad403b869b0169005e05180170042046c3d888cb002e392c00b802102361ec4451401780b6029431d811b0f62040c4e280171499040e08d81030f6204cc43541039e12016e08d87b111a1009e013805a8203009c49a40ff804e204207ec0271c8103e60138dcc819f009c4b140b7804e1a3a05ac0270df902a601386948137009c6af4099892a3c82045c1d51e41005e112801681130014569407d8cde19dc1eb875480e706cc1684067974a0c44377406181120362028c0511942183465c40518c06181464e404b858e33340934047891a120a021c3b7144900ee30d86230a8a385c09685bf14b2019a015c10b1405009e3cc87df003a1fb2011cadd159e181c57340218056008c3f5867f07fe00843328461011601cc10b806106de1312010c02300760084015867f07fe015432884bb0c6a341c1c58135166a342405d85f716e9008e01080510046009c19d80f8804f008c015802100a200ec32884bb0c6a010c134804b008600ac0288021004609a401385390ca200ec010802b1a5e010c1348047070e024c3d183230c6a2ee468f8992808f008c015802100a200ec32884bb0c6a011c025c38b004f26ec0134047808614e40118d2f00560084028803b0ca20e1c25d84e30c6a3c9426e8e9f1b2635340c4832304c2011c5dc83ef045e190a023cd1f0e4e033a021c02b004212ec29c8dff0c6a194401d8d2f0086341c011838b17420ea477640438cce011c054402797c6099c2a240238056088c09a8023070e01f44438537007634bc4f0846f0a26161404987a2804700ac69784bb0cd637fc0218023004e012c054824f005634bc25d866b1bfe010c0118027009602a41348848809709ac1288f22808712ec31186510086026c7378135065e0264025409b8c46194405b8b7101520cac04d40438cd6188c32884bb09be010c05b8ebf0152093c04dc2690b85010e31186511cde3b3409a832f0086026613585c2805734bc01587eb00fb00844f540738c462a7a015c5390976136c1c387a1004200ec32884bb0c6a04d433f805300e6012c398842100562e3c4b4404b8cca010c1f38ee2808702a4716808a8043008402883870976089403e841b1c52026454684df0096010a04cc0510a6e00b44f9407d870e08943d0803b00422e842ca81350769014609984bb01fa00ec32880510cd2188c332867d00fa100c04e8ee31d3628f203ec4bb0c6a386c22940518a720d0c01d86510c6a03f43988ba1156212ec32083870126046406d8d2301fe38fc1018b8f0412026415288190592061409b8880807718ac01d8d7513d600ec04d830506060c0431585371d6201440158e9511b2115c080403b816a0c0c182803b00fa00ac201862702f627aa01dc09b060200ec09b8319175100ee1818305007627ac1818301070e05da01dc4bb0fd614dc289803a816b0c0c18083870481026e1808303016a040c028c3870976026c61980511535040e05a862b0e2627aa07cc9bb0bc20f4a05ac62712a612ec05a85810fa102d633884bb09b6041431a86710c4e02d41e482f706060c043288387097606240bf82a91c6e030c7ad8cf305b102d60998301070e03e40c48137016903e6338813306020e1c0818137030202d60f98f59016a03e2082c30506060e1c1e68e9f00560c0c011867100c20c143138651020a100c0bd8324820b19c44a24103826e38f2080c305060204dc6a540738db2156c03940ff9c9a) (ReplayFast.packedGroup 6 0x295c0578c2b00a6030a012c015002616bc0058003064e09e47a980251bed005631986310c6a017403a805d007e002c009810f002a04cc08380030cee19bc1a8889b1026154c13a405d8026002c00385af014212a402e81c3169218cc00186770b610176003803d00061844318861709de017405180d314b22f1a050c5af0bf100f6003803d012f29fc30886310c2e12342508a8b09de02842738a2a807b001c54784370026002c2eb85f9152600f404b40a9951e00f612e8a74806b000c5d980ad16d5002e0058013000e00d42eb8b54806b001c00580350bae2a3a01ac007001600d42eb8c1c806b00cc00580070b5e000c30a8611015210dc5e18bfb0b86379c06982b5006a0b54031803d01da1a9461d8d9710a63c3c61540a980163dbc003403d835e00f2032c00300c631140328085162205240c48ace811f07dc5ac403d890a03e2013c00301a602145d9818909ce0014567400b801618cc4f5400b8026000c33b803d055a0a94071846b000e184400585f10026000c30b849d015213bc01380b100ba034c0478bc681633b7c6ad8ccd04ba04bc1b940a980062a3c5e18b5517f630ec62180d300660ad40d7848901f1026e1ea8086812f29f453f8a671c0e29aa047c003175e2ecc59d8e0716b9021600180d301922a9202fc00304f101762f880130c2218c430b8437008213bc03186a51b2e039c6108c0d1c9e30fa013c5f10c62039c5494015800618cc04b88c6801719d433b86350c6e123400580b1017202ec08285688017004c00181150082002c6058a8f17862d5406980150afe018c3538e0d0d32021c5608aeb18560f841fa86750cee19bc2698189015d00560058a8f022a302c59680150d5a1c240018bc3071a2fea005c013022a010431986310bc2023c01380a90946017406980630d4a1a9c35686a90da23834384800b16820e34583400b81a61234043800b056a017c58d8b1f1532119c5918b25180e0c54271850d0431002e24686750c2e2fa45f68aab08ce2fc459284e30015017631880030c661784251801314c629e453f80d71a420ad40d3808500ba296c2338a8308fe026a054c0130082009c06780bd023e29f45318a7914fe299c02e83df14ea097453581f7071a1c1471180a9046e03cc18e81511171047e00186770cde0f5c319811f16822c1c1d8896e823f000c33b866f07ae048c58a825d023e2c2a091c05f179609745b2811f80f20c740a88754819f000c33b866f07ae010431a811f019e29f453184d31a4225ca08fc0030cee19bc1eb8635168a2d0458384d3076225ca067c0d3000a138c00186770cde0f5c08f8b1b163e0f7c58a825d0382033c585411f829218d409184d3023e25cc1d88bec8247261c5f4411f800a034c271863507be134c4b983b11796070412e8b65019f01e4067831d01e6050205ec04115ae2b2452f805f834e0ec40a5805e804f000c33b866f07ae004c5d78bb314e22c445d58b3b07be034400a81a70d4a365c6d48ba704ba2d740fb823716b2009c18e842b0eaa00140a88ace811f004c08a8041000602f45d78bb314e2047c5678189011e2a9208fc149180502f60098115008202f408f8b46817b004c08a8041017a034c03186a71c1a1dbc2bf8921010e04940918ab2824b004c08a8041023d02f600981150082047c53f4041817a29f40208a66823f1dbc2bf8921022a004c042811f024702742bf86350c6618c41f8411f955e296c1ef80d300c61a9c34c83f6810b18d43188633000619dc04282ad07e104563198631022a10dc2f041158026000c5478bc316aa2fec60e80d3006600d43b7857f1242018c23586a7104a2b0201aca8f0066000c5e182b5165a069c01a847f185605ac7948ac0806b2a3c0018bc301a603e2009c03504d2093c31886110c2a170c0098a550be201564058c24802700d408a824f0c2209a430a80550b86030c001812d0be230746158a8f17862dec621801308fe034c34e411d89c6001208cc6750cde0b5c0e1837701310456003844504d200d2061c6330c6a0f9c2328424806b00d453a811504a62f845e880c30b5e16cc5f2848f158d030e5e78bd100062e9c06986750c6619dc33786350c6e030c61183e717aa083c78780dd1b96371435781431c21030e0018ba701a62f3c23280c30f3e2f5208ac035179e000c13e8437000d03be159823d147100d601a8003174e29d45f280ef17c228ec3528d9718922f42077ca75006a094c0008003174e034c5f282c117a1039e0518a58806b000c073827d0c2218645d38a7500022f4401a82b307be001c51c85d70d4a1a9c6cb8e4f17ba1f541998bcb01de29745c381fb01e6070409c81410286138c044844d130e2c52077ca75006a000c5d380d30cea185c5ea847f164a03e427181a319da2ca429382de81cf094c070c003174e18245f040c3979e11ac55440bd806a00cc5a240758ec63db2036c83110dd000e31880030c66293a001c003014500fe3198631149d00f631988c6802f17c45f24003807e000c12a8259002e0b9c01e8a75049a2cfc01985af09c618545e88ddf16be35045ec403f802e185405a8006807b01b400b4003802e000c01cc5d7000d000e01e834d15f2005c2d784e30c2a00fc00182f101ce038460f8255049a2f6453a8aa9167e2f4401c8b5e8007185430880c3000500fe1a68af90c2a))) (q (q (ReplayFast.packedGroup 6 0x18cc31a8637002a09a40138add1b8a019c1cf84e0804f19d433b866f0c6a18dc30680af01ee2d6a00ac00f004a002c009800d0012182c00186750cee2dcc5a78079063a0e4c03e400f8026002c013800f002a2b72007c02f001a002c004802716e6009400986330c2618c47a0800f186a09a45a78079063a029c0ec811d012100be0058009004e2dcc0128013000e003430a86310c6a16bc05a801515ba00bc3bc40158006108c0c48015157500be318803101de0c740f580a6804f182c0064025801600343058bd8803709a40058447000d0056017811680270034005860b150d00360058003177629c4211800d0d4a36a40048b5d0c6618c40038013002a2e9c0a8886f00362cec13c81f70b92043c4708755063a08ec11b86a11035006e31a863110de000c5d386330c2a09a45e180d9016a0eda00ac00b00062eec5388423002600540018167154900560018acf00162eec538800916ba108c00a800b0c6619bc318863507fa013c0024015801a1a94354805900062b3c00a8017823a39fa00ac003174e2b3c1228af1141e03d406f81b301962eac15f81ab01fe220c07e8bbf170633ec5e34013801a1a9c70680030026052456740138006004c3738aa48027050c31a863701ee0a3a006c0030c6618d431b8e8b175e256474b80631cee2cec552803102862b3c5d380671b8a027453d40098006002c01a8423001218cc318800d002a30d400b801312b21ab4384824f177619dc31a8637004a0ab41528ccd064e0d040268bf515ba0e340c48b26802f002c0068bd8802b09745ec400d802e0024006801704ba000c0048677002a0a9400d80258c6618c4012401b80062f0c30385f11885005e0018009174e181c00b40158012093c1298be1025a18c4025400d86563332004c00d015200e4001800b0012005400685af0cee30d460e802717c2093c00d4009801600d41218015001a18cc31b8039004e3bdc5aa84b500122e7a01ac00d0151009e221800680370ab45aa816b006628e461581651bb50056006800300722f0a009cb4f049e2f62006c0070b92111c005c00b0b92001c22280130016005401a836f000600f4006803f0036011c02980d116221dbc0138bbe808f000c33b801300be1d04152800b0b92001c07186330c6a00fc11f801b001a00f400a803506de1854308863101a6016c0198a3900ba1aac34d8065008e306476b8b1f02da01cc03a84a10b7a018203ac00302aa09fa023c48d008e0bfc258406581c618d431b8a310312050c58f8b1d1dae2fb41778c1880b7034c0718059006a0dbc31a8637168e11fc02e8031159628c40c48143160e384402d86ab16821a6c1778ed716a1017e01f801b001a00f4009800b000e005401a808500a6017c5a38a9d005e017202fc085003600d40198a390d4e383402e8087156501762e480030c6618c44d88a570b5e24ac12584f5120603aa029c0130016005401a85c900062ecc59d80330f2a16bc1af824a807f003401e80130016001c00a803506de172400186330c6218d4251849d08d60f0404281a3007e2ecc59d803314ae013e2718074807f021401f8b47153a11fc01780f91362295c15b82b50b5e139c020cb5716821f545a8403f806628e43538e0d010e2acc4d885af0b6617d4561400d807a004c001800d08ca11ac5a58bb701362ada006c03d0026002c00a803506de000c3198635001a038c0b5804f18222d2c5db8425006628e41ee86a50d56365c34d8b2b185e123c25880c50ade2a240d18d491645003601e80130016005401a8085000600fc5a58bb7156e00344ac403f8cea18cc33b863507ce00fa01ec0130016005401a86750c6619dc31a803d15060f9c0b58465007f030c53d83450362068201ec03d0016000c5388007012e0dbc33a866f007e038c25880c50ade2a24531858b127a070c53c403f807a006c0038a7f0026299c0018a71002a002c2e486770c6218d41568a5b010e1ad46f48f0f1db216bc271824b12061fea01ec00714fe0f8c04b801314ce000c5388015001611ac52d80870d6a37a45958f0f152616bc56340358c6218cc0018677059a0a94012c12d1191005600585c90026017a005c00b000e18cc24e89ea801700f4003800b002600540128437008200fc029806500ba000c33b82a51b2e36a404080830c6218d4056803516d233bc72784e316ee22542bf80a31181020659982b9166d014e00180990d4a365c6d4808116762d1c599805301a60b0416b8b568103000c040808397662d745d783df011d0206056803516d20f7c7878cef1c9e10bc5b784e316ee121c041811916fd00fe0098007001600f400a8025086e010401f808104ba019404c86a51b2e2c54068814b17a22f3c5198cef1c9e121c2718bdd02322f9204cc003188a28e4588406581da298201fc03f00bb1a9451c8064807f0b4c21b8d9700a600fc5c68b9119de393c1ef8f0f09c62e6c2178b950386121c0418cd501322e8a029cb47168a0f7c7878cef1c9e10bc5a584e316a2121c041876f02322d5a01fcd971c56016400181f9007e2ecc5d783df19de02dc27180f3065e37da01fc0d30562033403183590d5a1c2417083af1b8100960018bc316aa111460e80d30066018c3528d971e1e30dc6154015807a001c00980030cea19dc337801517862d542228c1d01a600cc01284e3000a) (ReplayFast.packedGroup 6 0x7e03280571efa015c0118a0700ca013c02b80310046001c0068445003e0e7411f8140803f017400f8023000e003422280ed093a11ac0eb804d0ce6201c021824d1ecd010e02b827d061e3dfa011c071000d007e02b804d0ce600ec310805d003e01945948bd2803f010c029806114c2008c252801e80bb231c018c03100ba001a018c03100761874033804f00761874032854b15f62282008cb6d002100be017808a80cf3c4c00840659de6004200fc02f003d018e22c801080c300bc0ea405f8972004202ec3370021016e185801080b300bc3cd40578746004202acef50021014e0178cd680a3174c008404f8cc60042026ccf50021012e3438010809300bc4bb4047805e25ca022c02f12d9010e01783a4807f00bc4bf403d805e0bc201dc5ef002100b6017888c804f007441b401986aa004200bc913121a007443d400d80760042000c011005e001c25c803f1d260044003800d17f20002006c011001a001c25c8459007a00640164001805e00f40008809194900360088043000e12e422c85df007a00640498017001a009c18380050ce6187c31240438022010c00384b908b20442021c011000e2fe40088007007a1164060813e80832fe4008403f800e2ff4008403d8022001c01dc5df1a4d006e28880108033000400d80188003001c008814308b212e40008011018e3df2000c001189e052c63940018022024c0008c730286051c63380f71e06000c29c8efb0f6e031a000c02f1d26004401d831d028612e426486ed0db2097c1388c7d18ba000438d8c9c807700440a1803b1a463df201dc02f1d2500e652288c3003a279a01ac6850bfe15e2019c5df002100c62ed8010805700ac43a402f81b6004200dc01b10aa218a00dc547003500a629c8efb0fc6136a010c4f909ea280a00dc541109500661538cb680070044001808d06aa000c558867106160062001c649000634bc06a401980fe192400c8003803614a40108002803700844634013802200bc01985c900360dbc009848f00523662009c02f0066006c1b7801300533d845774013802200bc01985c90036191c0188d3506de16f42e180131b5a0ffc20184aa802700a4009820503fa3b3404a8f2c8067006c008864706de17244988cce8063196414a402f8b92004400d86471a6a104420b84aa803700c40178033003626ea019c40f0ad900c62e48031000e003c20783a3121d00c6003802f081e036c007803112de003c4f4800f0b9224842c7831d073a036c1d582f313de17941c8831f046a01da018c09311bd00be017840f0062006c2e48687072a17247b9831d1dfa198a018c5c9005e103c01883a30037003c00d4031801e243a017c02f0b92198c77a8f731a6a192c77e402f8b9226ec203841b06de38046d640058a460012016c1790009009e2978004804b130c002402387862d3200fc3790241000e00188ce8037000c4f64011800603a2006cd0b0009000e0038003001e003457a89ea801b000c00788a0800700340168002801b20c4001802d001a04cc051400d820e001c001810d00220db4108812d00dd000e7138003114203c417e80068007229c1e78535001a000c00d8106801b006c08383cf000e07ac345853300360f3c00f86a31aa60ee4728800c803f0f3c00d8007003e1954137825504da00ec006401f83d61a2c1c08aa7150a07c41d687850376163425183b8803714044008133003d005e66d80048007000c055401580062f02009c003040d003e024800f15e60012007c53708123ac428688c7062e015c0148400801b000c4d7400b9962139c65d40098dca2592002ca35117600744ef40038c6a18c433786770cea0024005800700e2001421e8de7001a001c0048005087a002c6f3800300e218c431a884100aa096c5f28ba70c0a2f82002c0090c6a0114004800700e2002c3188635000a138c00782730bae097c5f28bd102062102007c007001e10fa002c00b00060014011400f8012001c21d800b1bce19d433b866f0c6218d4038800f001b138c002804515ce2b64057860f0019003e004800700e210ec0058de7000610e431886351082015412d805117c100362d98a54801718c4007800d10de001c00580090c66185431a825b141613d402180b50be1003e009800b0012003c0ae86330c2218d430b84ef076d004e2f1853d002604b43bb401380160024007815d0c6a18cc435400f8cea19dc0078109001a005c0cd400d801a001a007c00b0012055c00780091d42002c00186750cee19bc31a807d04e6046c02280ae801f003c003863500121844318861709de03ea007c6750cde162a005c00b000e002431886350c6e00343bc84e3013e0222006c0710011002e003800d17b2000c2f180090cea19dc33786310c6a18dc0058be108762f442c887b90b0e2f3c072815319f614f4007886f152a2aa40c4826b01ba0a94034400f801218d43bb863900f500360048007087a0382005c0030c122e9a004c025001e0554006860b0012003c00580150006004c21181431cee1ab4384800d16e60acc1704015800e000c004801504f2175c007800b0026108c0a18e770d4e1a5c3528059001a006c019821303ee182c5b9401b85ba2c1c5a783b10c0e0404020401580360092007c00b0026003431986310c6a003c00a860b164e05140364015801e00940058007001a)) (q (ReplayFast.packedGroup 4 0x12400184f5008d0036006801f00320084009804309ea246a009c0130042007c006804309ea21f2009c04b0026009400a806b003a2572012c02109ea007c4ed4021801a010c0018916803f015400dc019001a010c4934019801a005e001804309fe005a009c003001a004c02a8043123213fc49440138006003400980431231004e27a800d0086247a002c02500b619c4002400d8006003402384f5000e13fc0248055007e0114475802c801b34a4385870f12ca004c27a84ff0072015400640139a521c2c3878965001f000c50940059cf60012006c9dd144e007445b40038006010c0008028801300243c4400180320002005c9150216234a000c0010016001c02f80630062219c267802109fe2862000c0070082018c00f807119da0034000800700be0e7405980bf008200cc00f801b00e206e42f988d90079002e00380330076187c02686710082017c031800d000200c400589f9001e136c1ce87d68017001c019803b0c420134339804100be018c00680010062002c5018013006e32ec246802f02c201646534037941a011c5f989128027150c506400b800e00cc01d861f009a19c402f8063001a000400784d91712004c005400d801a018c003400d800e00cc02686730ce2010c24c800d006d010e0208006803f007c011c033000d) (q (ReplayFast.packedGroup 2 0x240158d3303921c7c392873319a21b0c72a80350a7a15040028013014a3c2445240098006004443a800d0216011c025805500a2002c17980091826029429a81128017000c023800b028e1cca008c00310ea0034085804700b20e440088003002e00aa006c00d0219004e00184f913f10036006801b00aa) (ReplayFast.packedGroup 1 0x8c0008003100600140018026800b219c001c0930086003443a810b001e001c0018011028621d4006810b008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31024 : (runProg 6 (evenMask 217) (s31024,get4 s31024 0) p31024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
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
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h46 h54 h56 h64 h75 h78 h84 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s31024 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4778 u22 22) u50 50),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R Z5768 u50 50),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1741,(R Z6602 u99 99),Z1741,Z1741⟩,(R u56 (R u54 Z2882 54) 56)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5222 u22 22),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R Z6004 u99 99),Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R Z7568 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R Z5439 u53 53) u117 117),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u121 Z1274 121),Z6284,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u44 Z2258 44),Z3545⟩,⟨⟨(R u78 Z680 78),(R (R Z5634 u53 53) u117 117),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6448,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,Z2490,Z3875⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4838 u36 36) u38 38),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z901 84),(R Z5802 u50 50),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1761,(R Z6650 u99 99),Z1761,Z1761⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z302 7),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1110,Z6052,Z1110,Z1110⟩,⟨Z2061,(R Z7696 u28 28),Z2061,Z2061⟩,Z3333⟩,⟨⟨Z481,(R (R Z5484 u53 53) u117 117),Z481,Z481⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z6324 u99 99),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,Z2342,Z3615⟩,⟨⟨(R u78 Z704 78),(R Z5670 u36 36),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1585,Z6488,Z1585,Z1585⟩,Z2596,(R Z4272 u38 38)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4863,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z945 84),(R (R (R Z5839 u50 50) u53 53) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1866 u99 99) u108 108),Z6708,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z331 71),(R Z5296 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),Z6094,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R Z7780 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3385⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z5519,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R u84 Z1428 84),Z6366,(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2404,Z3663⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R (R Z5697 u36 36) u50 50) u127 127),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1639,Z6524,Z1639,Z1639⟩,(R Z2662 u99 99),Z4416⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4887,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1007 84),Z5968,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1922 u117 117),(R Z7000 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R Z3121 u108 108)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5369 u38 38) u53 53) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1203 u20 20) u22 22),Z6160,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,(R Z2188 u108 108),Z3472⟩,⟨⟨Z599,(R Z5580 u127 127),Z599,Z599⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6410 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2440,Z3754⟩,⟨⟨(R u78 Z795 78),(R (R Z5732 u38 38) u50 50),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u1 Z1666 1),(R Z6562 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2713 u120 120),(R (R (R Z4540 u38 38) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4799,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5775 u50 50) u53 53) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1749,Z6620,Z1749,Z1749⟩,(R u56 (R u54 Z2891 54) 56)⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z5234 u22 22) u127 127),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R (R Z1047 u22 22) u53 53),Z6012,(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u7 Z1997 7),(R (R Z7590 u28 28) u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3303 126)⟩,⟨⟨Z440,(R (R Z5448 u36 36) u50 50),Z440,Z440⟩,⟨(R u121 Z1280 121),Z6296,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u44 (R Z2266 u36 36) 44),Z3550⟩,⟨⟨(R u78 Z689 78),(R Z5641 u50 50),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1553,(R Z6456 u28 28),Z1553,Z1553⟩,(R Z2502 u108 108),Z3883⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4842 u36 36),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z905 84),Z5809,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1779,Z6664,Z1779,Z1779⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5273 u22 22) u53 53) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1126 u118 118),(R Z6062 u28 28),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2074,(R Z7740 u28 28),Z2074,Z2074⟩,Z3353⟩,⟨⟨Z490,(R Z5493 u127 127),Z490,Z490⟩,⟨(R u75 Z1373 75),Z6332,(R u75 Z1373 75),(R u75 Z1373 75)⟩,(R u126 Z2377 126),Z3620⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5676 u36 36) u53 53) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1603 u127 127),(R Z6496 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2610,(R Z4324 u36 36)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z952 84),(R (R (R Z5853 u50 50) u53 53) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1870 u108 108),Z6788,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z335 7),(R (R Z5301 u22 22) u50 50),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),Z6110,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),(R Z7832 u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3412⟩,⟨⟨(R u44 Z561 44),(R (R Z5526 u36 36) u50 50),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1432,(R Z6376 u99 99),Z1432,Z1432⟩,Z2415,Z3690⟩,⟨⟨Z777,(R (R (R (R Z5704 u36 36) u53 53) u117 117) u127 127),Z777,Z777⟩,⟨Z1646,Z6532,Z1646,Z1646⟩,Z2666,(R Z4428 u38 38)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4892 u50 50),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1011 84),Z5976,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1957,(R Z7322 u28 28),Z1957,Z1957⟩,(R u126 Z3195 126)⟩,⟨⟨(R u71 Z367 71),(R Z5403 u50 50),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1219 84),Z6168,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u44 Z2197 44),Z3495⟩,⟨⟨(R Z621 u14 14),(R (R Z5592 u36 36) u50 50),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1490,Z6418,Z1490,Z1490⟩,(R Z2451 u127 127),Z3763⟩,⟨⟨(R u78 Z799 78),(R (R Z5738 u38 38) u50 50),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1694 65),Z6570,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u56 Z2833 56),(R (R Z4636 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4813,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,(R (R Z5784 u53 53) u117 117),Z864,Z864⟩,⟨Z1753,(R Z6630 u99 99),Z1753,Z1753⟩,(R u121 Z2949 121)⟩,⟨⟨(R u78 Z287 78),(R Z5245 u22 22),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1070,Z6024,Z1070,Z1070⟩,⟨(R u71 Z2018 71),(R Z7595 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3318⟩,⟨⟨(R u78 Z467 78),(R (R (R Z5460 u38 38) u53 53) u117 117),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1328,Z6306,Z1328,Z1328⟩,(R (R Z2316 u46 46) u61 61),Z3574⟩,⟨⟨(R u78 Z693 78),(R (R Z5654 u36 36) u38 38),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1560,(R Z6466 u99 99),Z1560,Z1560⟩,(R Z2506 u108 108),Z4024⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4849 u38 38),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z910,Z5821,Z910,Z910⟩,⟨(R Z1789 u36 36),Z6672,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z318 71),(R Z5280 u22 22),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),Z6072,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2080 u120 120),(R (R Z7752 u28 28) u99 99),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3372⟩,⟨⟨(R u75 Z526 75),(R (R Z5499 u53 53) u117 117),(R u75 Z526 75),(R u75 Z526 75)⟩,⟨(R u75 Z1386 75),Z6348,(R u75 Z1386 75),(R u75 Z1386 75)⟩,(R u126 Z2386 126),Z3641⟩,⟨⟨(R u71 Z733 71),(R (R Z5686 u36 36) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1614,Z6504,Z1614,Z1614⟩,Z2617,(R (R Z4355 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4872 u53 53) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z999 84),(R (R (R (R Z5859 u50 50) u53 53) u117 117) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1897 u53 53),(R Z6846 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z5309 u22 22) u53 53) u117 117) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),Z6128,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u44 Z2140 44),Z3441⟩,⟨⟨(R u75 Z575 75),Z5559,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨(R u84 Z1437 84),Z6390,(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2425,Z3725⟩,⟨⟨(R Z782 u14 14),(R (R (R Z5713 u38 38) u53 53) u117 117),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1653,(R (R Z6542 u28 28) u99 99),Z1653,Z1653⟩,(R u84 Z2696 84),Z4444⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (R Z4900 u53 53) u117 117) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1015 84),Z5986,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1975 u118 118),(R Z7447 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 Z3202 126)⟩,⟨⟨Z386,Z5421,Z386,Z386⟩,⟨(R Z1232 u120 120),Z6250,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u44 Z2243 44),Z3505⟩,⟨⟨(R u78 Z628 78),(R (R (R Z5604 u38 38) u53 53) u117 117),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1498,Z6428,Z1498,Z1498⟩,(R u44 Z2459 44),Z3854⟩,⟨⟨Z804,(R (R (R Z5743 u38 38) u53 53) u117 117),Z804,Z804⟩,⟨(R Z1706 u99 99),Z6578,(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z4696 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z892 84),(R Z5796 u50 50),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1757,(R Z6642 u99 99),Z1757,Z1757⟩,(R u121 Z2953 121)⟩,⟨⟨(R u78 Z291 78),(R (R (R (R Z5254 u22 22) u36 36) u53 53) u117 117),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1075 u117 117),Z6042,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2030,Z7604,Z2030,Z2030⟩,Z3322⟩,⟨⟨(R u78 Z473 78),(R Z5472 u127 127),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1339,Z6316,Z1339,Z1339⟩,Z2332,Z3608⟩,⟨⟨(R u78 Z700 78),(R Z5663 u36 36),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1580,Z6476,Z1580,Z1580⟩,(R u121 Z2547 121),(R (R (R Z4239 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4857 u38 38),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),(R Z5831 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1857,Z6688,Z1857,Z1857⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z324 71),(R (R Z5286 u22 22) u50 50),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),Z6080,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),(R Z7762 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3378⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z5511,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1423,Z6356,Z1423,Z1423⟩,(R u126 (R u78 Z2393 78) 126),Z3647⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R Z5692 u36 36) u127 127),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1634,Z6512,Z1634,Z1634⟩,Z2630,Z4396⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4877 u50 50),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1003 84),(R (R (R Z5871 u53 53) u117 117) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1908,(R Z6961 u28 28),Z1908,Z1908⟩,Z3115⟩,⟨⟨(R u7 Z343 7),(R (R Z5357 u36 36) u50 50),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1177,(R Z6142 u99 99),Z1177,Z1177⟩,(R Z2183 u108 108),Z3447⟩,⟨⟨Z583,(R Z5565 u127 127),Z583,Z583⟩,⟨Z1447,Z6400,Z1447,Z1447⟩,Z2431,Z3733⟩,⟨⟨(R u78 Z787 78),(R Z5720 u38 38),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1657,(R Z6550 u28 28),Z1657,Z1657⟩,Z2706,(R Z4487 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5210 u22 22) u36 36),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1019 84),Z5994,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1984 7),(R Z7491 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u65 Z418 65),Z5429,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),Z6264,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u44 Z2249 44),Z3521⟩,⟨⟨(R u78 Z635 78),Z5625,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u126 Z1535 126),Z6440,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R Z2478 u46 46) u64 64),Z3861⟩,⟨⟨(R u1 Z817 1),(R Z5755 u50 50),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1736 u36 36) u50 50),Z6592,(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4772 u22 22) u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4780 u22 22) u53 53) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R (R Z5770 u53 53) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1743,(R Z6604 u99 99),Z1743,Z1743⟩,(R u56 Z2884 56)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5224 u22 22) u38 38),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1034,Z6006,Z1034,Z1034⟩,⟨(R u7 Z1993 7),(R Z7578 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z5441,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u121 Z1276 121),Z6288,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u44 Z2261 44),Z3546⟩,⟨⟨(R u78 Z682 78),(R Z5637 u127 127),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u126 Z1544 126),Z6450,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2495,Z3880⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4839 u36 36),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z902 84),(R (R (R Z5803 u50 50) u53 53) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1762,(R Z6652 u99 99),Z1762,Z1762⟩,(R u121 Z2958 121)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5267 u22 22) u38 38) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,Z6056,Z1114,Z1114⟩,⟨Z2067,(R (R Z7734 u28 28) u99 99),Z2067,Z2067⟩,Z3341⟩,⟨⟨(R u78 Z483 78),(R Z5487 u127 127),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R (R Z1365 u11 11) u28 28),Z6326,(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,Z2344,Z3616⟩,⟨⟨Z705,(R Z5672 u36 36),Z705,Z705⟩,⟨Z1600,Z6490,Z1600,Z1600⟩,Z2602,Z4276⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4864 u53 53) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z947 84),(R Z5841 u50 50),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1867 u99 99),Z6710,(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z332 71),(R (R Z5297 u22 22) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z6098,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2121 121),(R Z7781 u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3386⟩,⟨⟨Z546,(R Z5522 u36 36),Z546,Z546⟩,⟨(R u84 Z1429 84),Z6368,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2407,Z3668⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5698 u36 36) u53 53) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1640,Z6526,Z1640,Z1640⟩,(R Z2663 u99 99),(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4888 u127 127),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1008 84),Z5970,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1923 u117 117),Z7036,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R Z3123 u108 108)⟩,⟨⟨(R u71 Z364 71),Z5388,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1209 84),Z6162,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2189,Z3475⟩,⟨⟨Z615,(R (R (R Z5583 u53 53) u117 117) u127 127),Z615,Z615⟩,⟨Z1484,(R Z6412 u28 28),Z1484,Z1484⟩,(R Z2448 u127 127),Z3755⟩,⟨⟨(R u78 Z796 78),(R (R (R Z5734 u38 38) u53 53) u117 117),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u1 Z1672 1),(R Z6564 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2825,(R Z4548 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4800,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R Z5777 u50 50),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1750,Z6622,Z1750,Z1750⟩,(R u56 (R u54 Z2894 54) 56)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5235 u22 22) u36 36),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1049 u53 53),Z6018,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2007 71),(R Z7591 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3306 126)⟩,⟨⟨Z456,(R (R (R Z5450 u36 36) u53 53) u117 117),Z456,Z456⟩,⟨Z1288,Z6298,Z1288,Z1288⟩,(R u44 (R Z2267 u36 36) 44),Z3563⟩,⟨⟨(R u78 Z690 78),(R (R Z5643 u53 53) u117 117),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1554,Z6460,Z1554,Z1554⟩,(R Z2503 u108 108),Z3886⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4843 u36 36) u50 50),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z906 84),(R (R Z5812 u53 53) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1782,Z6666,Z1782,Z1782⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z315 7),(R Z5275 u22 22),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1127 u118 118),Z6066,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2077 u120 120),(R Z7746 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3355⟩,⟨⟨(R u75 Z522 75),(R Z5494 u50 50),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u75 Z1375 75),Z6340,(R u75 Z1375 75),(R u75 Z1375 75)⟩,(R u126 Z2380 126),Z3632⟩,⟨⟨(R u7 Z719 7),(R Z5678 u36 36),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1604 u127 127),Z6498,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R Z2611 u118 118),(R Z4328 u38 38)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4869,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z969 u67 67),(R Z5855 u50 50),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1871,(R Z6808 u28 28),Z1871,Z1871⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5302 u22 22) u50 50) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z6114,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z7848,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3413⟩,⟨⟨(R u44 Z564 44),(R (R (R Z5538 u38 38) u53 53) u117 117),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1433,Z6378,Z1433,Z1433⟩,Z2417,Z3691⟩,⟨⟨(R Z779 u14 14),(R Z5708 u38 38),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1649,(R Z6534 u28 28),Z1649,Z1649⟩,(R u56 Z2671 56),Z4432⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4893 u50 50) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1012 84),Z5978,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1963,(R Z7413 u28 28),Z1963,Z1963⟩,(R u126 Z3198 126)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5404 u50 50) u53 53) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1220 84),Z6236,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u75 Z2228 75),Z3498⟩,⟨⟨(R Z623 u14 14),(R (R (R Z5594 u36 36) u53 53) u117 117),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1495,(R Z6422 u99 99),Z1495,Z1495⟩,(R Z2452 u127 127),Z3823⟩,⟨⟨(R u78 Z800 78),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u65 Z1695 65),Z6572,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u56 Z2834 56),(R Z4648 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4818,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z5785 u53 53) u117 117) u127 127),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1754,(R Z6632 u99 99),Z1754,Z1754⟩,(R u121 Z2950 121)⟩,⟨⟨(R u78 Z288 78),(R (R (R Z5247 u22 22) u36 36) u38 38),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1072 u117 117),Z6026,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2019 71),(R Z7596 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3319⟩,⟨⟨Z469,(R Z5467 u50 50),Z469,Z469⟩,⟨Z1336,Z6308,Z1336,Z1336⟩,(R (R Z2318 u46 46) u61 61),Z3575⟩,⟨⟨(R u78 Z695 78),(R (R (R Z5657 u36 36) u38 38) u50 50),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1566,(R Z6468 u99 99),Z1566,Z1566⟩,(R u121 Z2535 121),(R (R Z4036 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4850 u38 38),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z915,(R Z5822 u127 127),Z915,Z915⟩,⟨(R Z1790 u36 36),Z6680,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5281 u22 22) u53 53) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R Z6074 u99 99),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2081 u120 120),(R (R Z7753 u28 28) u99 99),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3373⟩,⟨⟨(R u75 Z529 75),(R Z5502 u127 127),(R u75 Z529 75),(R u75 Z529 75)⟩,⟨Z1389,Z6350,Z1389,Z1389⟩,(R u126 Z2388 126),Z3642⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R Z5687 u36 36) u50 50),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6506 u99 99),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2619,Z4372⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4874,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1000 84),(R (R Z5862 u50 50) u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1898,(R Z6847 u28 28),Z1898,Z1898⟩,(R Z3069 u127 127)⟩,⟨⟨(R u7 Z340 7),Z5322,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),(R Z6130 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u44 Z2151 44),Z3443⟩,⟨⟨(R u75 Z577 75),(R Z5560 u50 50),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R u84 Z1438 84),Z6392,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2427,Z3727⟩,⟨⟨Z783,(R Z5715 u38 38),Z783,Z783⟩,⟨Z1654,(R (R Z6544 u28 28) u99 99),Z1654,Z1654⟩,Z2700,(R (R Z4455 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z5196 u22 22) u36 36),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u84 Z1016 84),Z5988,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1976 u118 118),(R Z7448 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u126 Z3203 126)⟩,⟨⟨Z387,Z5423,Z387,Z387⟩,⟨(R u57 Z1239 57),Z6252,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u44 Z2245 44),Z3506⟩,⟨⟨(R u78 Z629 78),(R (R Z5613 u53 53) u117 117),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1499,Z6430,Z1499,Z1499⟩,(R u44 Z2461 44),Z3858⟩,⟨⟨Z809,(R (R (R Z5748 u38 38) u53 53) u117 117),Z809,Z809⟩,⟨Z1712,Z6580,Z1712,Z1712⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z4716 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4832 u50 50),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z894 84),Z5797,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1758,(R Z6644 u99 99),Z1758,Z1758⟩,(R u121 Z2954 121)⟩,⟨⟨Z292,(R (R Z5256 u22 22) u36 36),Z292,Z292⟩,⟨Z1103,Z6044,Z1103,Z1103⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z7650 u28 28),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,Z3324⟩,⟨⟨(R u78 Z477 78),Z5474,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1340,Z6318,Z1340,Z1340⟩,Z2334,Z3610⟩,⟨⟨(R u78 Z701 78),(R Z5665 u36 36),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1581,Z6482,Z1581,Z1581⟩,(R u121 Z2548 121),(R (R (R Z4240 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4859,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5834 u53 53) u117 117) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1860,Z6702,Z1860,Z1860⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),Z6082,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),(R Z7766 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3380⟩,⟨⟨(R u75 (R Z541 u67 67) 75),Z5513,(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨(R u84 Z1425 84),Z6358,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u126 (R u78 Z2394 78) 126),Z3649⟩,⟨⟨(R u71 Z745 71),(R (R Z5693 u36 36) u50 50),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1635,Z6514,Z1635,Z1635⟩,Z2632,(R (R Z4405 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4882 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1004 84),Z5954,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1919,(R (R Z6994 u28 28) u99 99),Z1919,Z1919⟩,(R Z3118 u108 108)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5359 u36 36) u53 53) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,Z6148,Z1182,Z1182⟩,(R Z2185 u108 108),Z3469⟩,⟨⟨Z584,(R Z5571 u127 127),Z584,Z584⟩,⟨Z1461,Z6404,Z1461,Z1461⟩,Z2432,Z3735⟩,⟨⟨(R u78 Z788 78),(R (R (R Z5721 u38 38) u53 53) u117 117),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1658,(R Z6552 u28 28),Z1658,Z1658⟩,(R u84 Z2707 84),(R Z4488 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5212 u22 22),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1020 84),Z5996,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1986 7),(R (R Z7524 u28 28) u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R Z3210 u118 118) 126)⟩,⟨⟨(R u65 Z421 65),Z5433,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),(R Z6268 u99 99),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u44 Z2252 44),Z3522⟩,⟨⟨Z644,(R (R Z5628 u53 53) u117 117),Z644,Z644⟩,⟨(R u126 (R u78 Z1536 78) 126),Z6442,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,Z2482,Z3864⟩,⟨⟨(R u1 Z823 1),Z5756,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1738 u36 36) u38 38) u50 50),Z6594,(R (R (R Z1738 u36 36) u38 38) u50 50),(R (R (R Z1738 u36 36) u38 38) u50 50)⟩,(R (R Z2877 u117 117) u127 127),(R Z4774 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4782 u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z5772,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,Z6606,Z1744,Z1744⟩,(R u56 Z2885 56)⟩,⟨⟨Z247,(R Z5227 u22 22),Z247,Z247⟩,⟨(R Z1044 u22 22),Z6008,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u7 Z1995 7),(R Z7588 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R Z5443 u36 36) u38 38),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),Z6292,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u44 (R Z2263 u36 36) 44),Z3547⟩,⟨⟨(R u78 Z683 78),(R Z5638 u50 50),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z6452,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,Z2500,Z3881⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4840 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z903 84),(R Z5805 u50 50),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1763,Z6654,Z1763,Z1763⟩,(R u121 Z2959 121)⟩,⟨⟨(R u7 Z305 7),(R Z5268 u22 22),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1124 u118 118),Z6058,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2069,(R Z7736 u28 28),Z2069,Z2069⟩,Z3351⟩,⟨⟨(R u78 Z484 78),(R Z5488 u50 50),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u75 Z1370 75),Z6328,(R u75 Z1370 75),(R u75 Z1370 75)⟩,Z2345,Z3618⟩,⟨⟨(R u7 Z707 7),(R Z5673 u36 36),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1601 u127 127),Z6492,(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R Z2607 u118 118),Z4288⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z948 84),(R (R Z5842 u50 50) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1868 u99 99) u108 108),Z6712,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5298 u22 22) u50 50),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1158 71),Z6100,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),Z7796,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3388⟩,⟨⟨Z557,(R Z5524 u36 36),Z557,Z557⟩,⟨Z1430,Z6370,Z1430,Z1430⟩,Z2409,Z3670⟩,⟨⟨Z758,(R (R Z5701 u36 36) u127 127),Z758,Z758⟩,⟨Z1641,Z6528,Z1641,Z1641⟩,(R Z2664 u99 99),(R Z4421 u36 36)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4889 u50 50),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1009 84),Z5972,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1951,(R Z7097 u28 28),Z1951,Z1951⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 Z365 71),Z5395,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1210,Z6164,Z1210,Z1210⟩,(R u44 Z2191 44),Z3489⟩,⟨⟨Z618,(R Z5586 u127 127),Z618,Z618⟩,⟨Z1485,Z6414,Z1485,Z1485⟩,Z2449,Z3756⟩,⟨⟨(R u78 Z797 78),(R Z5736 u38 38),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u1 Z1674 1),(R Z6566 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u56 Z2830 56),(R (R Z4608 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4809 u53 53) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R (R Z5778 u50 50) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1751,Z6626,Z1751,Z1751⟩,(R u56 Z2897 56)⟩,⟨⟨(R (R (R Z271 u14 14) u22 22) u38 38),(R Z5240 u22 22),(R (R (R Z271 u14 14) u22 22) u38 38),(R (R (R Z271 u14 14) u22 22) u38 38)⟩,⟨Z1054,Z6020,Z1054,Z1054⟩,⟨(R u71 Z2012 71),(R Z7592 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R Z461 u14 14),(R Z5454 u38 38),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6300,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2295,Z3564⟩,⟨⟨(R u78 Z691 78),(R (R (R Z5649 u53 53) u117 117) u127 127),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1556,Z6462,Z1556,Z1556⟩,Z2504,Z3997⟩⟩,⟨⟨⟨Z35,(R (R (R Z4845 u36 36) u53 53) u117 117),Z35,Z35⟩,⟨Z908,(R Z5816 u127 127),Z908,Z908⟩,⟨(R Z1787 u36 36),Z6668,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z316 7),(R Z5278 u22 22),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1128 u118 118),Z6068,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2078,(R (R Z7748 u28 28) u99 99),Z2078,Z2078⟩,Z3357⟩,⟨⟨(R u75 Z523 75),(R (R (R Z5495 u50 50) u53 53) u117 117),(R u75 Z523 75),(R u75 Z523 75)⟩,⟨(R u75 Z1379 75),Z6342,(R u75 Z1379 75),(R u75 Z1379 75)⟩,(R u126 Z2382 126),Z3633⟩,⟨⟨(R u7 Z720 7),(R (R Z5679 u36 36) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1605 u127 127),Z6500,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R Z2612 u118 118),Z4332⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4870 u50 50),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z997 84),(R (R Z5856 u50 50) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1893 u38 38),(R (R Z6841 u28 28) u99 99),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z6120,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2131,Z3415⟩,⟨⟨(R u75 Z573 75),(R Z5550 u127 127),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R u84 Z1434 84),Z6380,(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2422,Z3696⟩,⟨⟨(R Z780 u14 14),(R Z5709 u38 38),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1651,(R Z6536 u28 28),Z1651,Z1651⟩,Z2694,Z4437⟩⟩,⟨⟨⟨Z185,Z4896,Z185,Z185⟩,⟨(R u84 Z1013 84),Z5980,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1971 u118 118),Z7418,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u71 Z369 71),(R Z5406 u50 50),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1222,Z6244,Z1222,Z1222⟩,(R u75 Z2234 75),Z3500⟩,⟨⟨Z625,(R Z5601 u38 38),Z625,Z625⟩,⟨Z1496,(R Z6424 u99 99),Z1496,Z1496⟩,(R Z2453 u127 127),Z3824⟩,⟨⟨Z801,(R (R Z5741 u38 38) u50 50),Z801,Z801⟩,⟨(R u65 Z1703 65),(R Z6574 u99 99),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2842,(R (R (R Z4679 u50 50) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4820 u50 50),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z888 u20 20) u50 50),Z5789,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1755,(R Z6634 u99 99),Z1755,Z1755⟩,(R u121 Z2951 121)⟩,⟨⟨Z289,(R (R Z5248 u22 22) u36 36),Z289,Z289⟩,⟨(R Z1073 u117 117),Z6028,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2023 71),(R Z7598 u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3320⟩,⟨⟨Z470,Z5468,Z470,Z470⟩,⟨Z1337,(R Z6310 u28 28),Z1337,Z1337⟩,(R (R Z2320 u46 46) u61 61),Z3589⟩,⟨⟨(R u78 Z696 78),(R (R (R (R Z5659 u36 36) u38 38) u53 53) u117 117),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1574,Z6470,Z1574,Z1574⟩,(R u121 Z2541 121),(R Z4192 u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4854 u38 38),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R (R (R Z5824 u50 50) u53 53) u117 117),Z917,Z917⟩,⟨Z1791,Z6682,Z1791,Z1791⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z321 71),(R Z5283 u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R Z6076 u99 99),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2082 u120 120),(R Z7754 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3375⟩,⟨⟨(R u75 Z535 75),(R (R (R Z5505 u53 53) u117 117) u127 127),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨Z1421,Z6352,Z1421,Z1421⟩,(R u126 (R u78 Z2390 78) 126),Z3644⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5689 u36 36) u53 53) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6508 u99 99),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2620,Z4384⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4875 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1001 84),(R (R Z5864 u53 53) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1899,Z6883,Z1899,Z1899⟩,Z3071⟩,⟨⟨(R u7 Z341 7),(R Z5353 u36 36),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),(R Z6132 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2161 u46 46) u58 58),Z3445⟩,⟨⟨(R u75 Z578 75),Z5561,(R u75 Z578 75),(R u75 Z578 75)⟩,⟨(R u84 Z1440 84),Z6394,(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2428,Z3729⟩,⟨⟨(R Z784 u14 14),(R Z5718 u38 38),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1655,(R Z6546 u28 28),Z1655,Z1655⟩,(R u84 Z2701 84),(R (R Z4456 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5204 u22 22) u53 53) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5990 u28 28),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1977,(R Z7451 u28 28),Z1977,Z1977⟩,(R u126 Z3205 126)⟩,⟨⟨(R u1 Z392 1),Z5424,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R Z6256 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u44 Z2246 44),Z3517⟩,⟨⟨(R u78 Z631 78),(R Z5616 u127 127),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u126 Z1530 126),Z6432,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2463,Z3859⟩,⟨⟨Z811,(R (R (R (R Z5749 u38 38) u53 53) u117 117) u127 127),Z811,Z811⟩,⟨(R (R Z1734 u36 36) u38 38),Z6582,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R (R Z2874 u117 117) u120 120),(R (R (R Z4719 u53 53) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4834 u53 53) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R (R Z5798 u53 53) u117 117),Z897,Z897⟩,⟨Z1759,(R Z6646 u99 99),Z1759,Z1759⟩,(R u121 Z2955 121)⟩,⟨⟨(R u78 Z293 78),(R (R Z5260 u22 22) u38 38),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1105,Z6046,Z1105,Z1105⟩,⟨Z2057,(R Z7692 u28 28),Z2057,Z2057⟩,Z3326⟩,⟨⟨(R u78 Z478 78),(R (R Z5477 u53 53) u117 117),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1341,Z6320,Z1341,Z1341⟩,Z2336,Z3613⟩,⟨⟨(R u78 Z702 78),(R (R Z5666 u36 36) u50 50),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1582,Z6484,Z1582,Z1582⟩,(R Z2556 u117 117),(R Z4248 u22 22)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4861,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z942 u20 20),(R Z5837 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1863,Z6704,Z1863,Z1863⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z326 71),(R (R Z5292 u22 22) u50 50),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),Z6084,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),(R Z7767 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3382⟩,⟨⟨(R u75 (R Z543 u67 67) 75),Z5514,(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨Z1426,Z6360,Z1426,Z1426⟩,Z2401,Z3651⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z5694 u36 36) u50 50) u53 53) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1637,Z6516,Z1637,Z1637⟩,(R Z2660 u99 99),(R (R Z4407 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4883 u50 50),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1005 84),Z5956,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1920 u117 117),(R Z6996 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3119⟩,⟨⟨(R u71 Z361 71),(R Z5361 u36 36),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u56 Z1191 56),Z6150,(R u56 Z1191 56),(R u56 Z1191 56)⟩,(R Z2186 u108 108),Z3470⟩,⟨⟨Z589,(R (R (R Z5573 u50 50) u53 53) u117 117),Z589,Z589⟩,⟨(R (R Z1469 u30 30) u61 61),Z6406,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2434,Z3750⟩,⟨⟨Z790,(R (R Z5724 u38 38) u127 127),Z790,Z790⟩,⟨Z1659,(R Z6558 u28 28),Z1659,Z1659⟩,(R u84 Z2708 84),(R (R (R Z4537 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5213 u22 22),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1021 84),Z5998,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u7 Z1987 7),(R Z7526 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3231⟩,⟨⟨(R u65 Z422 65),Z5435,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),Z6272,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u44 Z2254 44),Z3524⟩,⟨⟨Z651,(R Z5631 u127 127),Z651,Z651⟩,⟨(R u126 Z1539 126),Z6444,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2488,Z3866⟩,⟨⟨(R u65 Z840 65),(R (R Z5757 u53 53) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1739,Z6596,Z1739,Z1739⟩,(R u56 (R u54 Z2879 54) 56),(R Z4775 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4793 u50 50),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z5774 u50 50),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1746,Z6612,Z1746,Z1746⟩,(R u56 Z2888 56)⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R (R Z5231 u22 22) u53 53) u117 117),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R (R Z1046 u22 22) u53 53),Z6010,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u7 Z1996 7),(R Z7589 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u65 Z431 65),(R Z5444 u36 36),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),Z6294,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u44 (R Z2264 u36 36) 44),Z3548⟩,⟨⟨(R u78 Z685 78),(R (R (R Z5639 u50 50) u53 53) u117 117),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z6454 u28 28),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R Z2501 u108 108),Z3882⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4841 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z904 84),(R (R Z5806 u50 50) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1764,Z6656,Z1764,Z1764⟩,(R u121 Z2960 121)⟩,⟨⟨(R u7 Z306 7),(R (R Z5271 u22 22) u50 50),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1125 u118 118),Z6060,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2071,(R Z7739 u28 28),Z2071,Z2071⟩,Z3352⟩,⟨⟨(R u78 Z485 78),(R (R Z5490 u53 53) u117 117),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1372,Z6330,Z1372,Z1372⟩,Z2346,Z3619⟩,⟨⟨(R u7 Z713 7),(R (R Z5674 u36 36) u50 50),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1602 u127 127),(R Z6494 u28 28),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R Z2608 u118 118),Z4316⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4867 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z950 84),(R Z5852 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z6783 u28 28),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,(R u121 Z3046 121)⟩,⟨⟨Z334,(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),Z334,Z334⟩,⟨(R u71 Z1161 71),Z6108,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),Z7817,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3390⟩,⟨⟨(R u44 Z559 44),(R Z5525 u36 36),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u84 Z1431 84),(R Z6374 u99 99),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2413,Z3689⟩,⟨⟨Z775,(R (R (R Z5703 u36 36) u53 53) u117 117),Z775,Z775⟩,⟨Z1642,Z6530,Z1642,Z1642⟩,(R Z2665 u99 99),(R Z4424 u36 36)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R (R Z4890 u50 50) u53 53) u117 117),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1010 84),Z5974,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1954,(R Z7132 u28 28),Z1954,Z1954⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u71 Z366 71),(R (R Z5399 u53 53) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1213 84),Z6166,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u44 Z2194 44),Z3491⟩,⟨⟨(R Z620 u14 14),(R (R Z5587 u36 36) u38 38),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1487,Z6416,Z1487,Z1487⟩,(R Z2450 u127 127),Z3762⟩,⟨⟨(R u78 Z798 78),(R (R Z5737 u38 38) u127 127),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u65 Z1692 65),(R Z6568 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u56 Z2832 56),Z4632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4812 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,Z5781,Z859,Z859⟩,⟨Z1752,Z6628,Z1752,Z1752⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R (R (R Z272 u14 14) u22 22) u38 38),(R (R (R Z5243 u22 22) u53 53) u117 117),(R (R (R Z272 u14 14) u22 22) u38 38),(R (R (R Z272 u14 14) u22 22) u38 38)⟩,⟨Z1060,Z6022,Z1060,Z1060⟩,⟨(R u71 Z2013 71),(R Z7594 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3317⟩,⟨⟨(R Z462 u14 14),(R (R Z5458 u38 38) u50 50),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6304,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2310,Z3572⟩,⟨⟨(R u78 Z692 78),(R Z5652 u127 127),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1557,Z6464,Z1557,Z1557⟩,(R Z2505 u108 108),(R Z4004 u36 36)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4847 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z909,(R (R Z5819 u53 53) u117 117),Z909,Z909⟩,⟨(R Z1788 u36 36),Z6670,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u7 Z317 7),(R (R Z5279 u22 22) u50 50),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,Z6070,Z1129,Z1129⟩,⟨(R Z2079 u120 120),(R (R Z7749 u28 28) u99 99),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3359⟩,⟨⟨(R u75 Z525 75),(R Z5497 u50 50),(R u75 Z525 75),(R u75 Z525 75)⟩,⟨(R u75 Z1384 75),Z6344,(R u75 Z1384 75),(R u75 Z1384 75)⟩,(R u126 (R u78 Z2384 78) 126),Z3635⟩,⟨⟨(R u7 Z725 7),(R Z5680 u36 36),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1606,Z6502,Z1606,Z1606⟩,Z2613,Z4344⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4871,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z998 84),(R (R (R Z5858 u50 50) u53 53) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z6843 u28 28),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),Z6126,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2136,Z3420⟩,⟨⟨(R u75 Z574 75),Z5551,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R u84 Z1435 84),Z6382,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2423,Z3707⟩,⟨⟨(R Z781 u14 14),(R Z5710 u38 38),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1652,(R Z6538 u28 28),Z1652,Z1652⟩,Z2695,Z4441⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4899 u53 53) u117 117),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1014 84),Z5984,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1974 u118 118),(R (R Z7446 u28 28) u99 99),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5414 u53 53) u117 117) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1225 84),Z6248,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R Z2236 u99 99) u108 108),Z3501⟩,⟨⟨(R u78 Z626 78),(R (R Z5602 u38 38) u50 50),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1497,Z6426,Z1497,Z1497⟩,Z2454,Z3835⟩,⟨⟨Z802,(R (R (R Z5742 u38 38) u50 50) u127 127),Z802,Z802⟩,⟨(R u65 Z1704 65),(R Z6576 u99 99),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2851 u53 53),(R (R (R Z4680 u50 50) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4825 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z891 84),Z5794,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1756,(R Z6636 u99 99),Z1756,Z1756⟩,(R u121 Z2952 121)⟩,⟨⟨(R u78 Z290 78),(R (R (R Z5252 u22 22) u36 36) u50 50),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1074 u117 117),Z6040,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2024 u99 99),Z7603,(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z3321⟩,⟨⟨(R u78 Z472 78),(R (R Z5469 u53 53) u117 117),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1338,(R Z6312 u28 28),Z1338,Z1338⟩,(R Z2321 u61 61),Z3591⟩,⟨⟨(R u78 Z699 78),(R (R Z5661 u36 36) u38 38),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1579,Z6472,Z1579,Z1579⟩,(R u121 Z2542 121),(R (R Z4212 u22 22) u38 38)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4855 u38 38) u53 53) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z938 u20 20),(R (R Z5828 u53 53) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1856,Z6684,Z1856,Z1856⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z322 71),(R (R Z5284 u22 22) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),Z6078,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R Z7760 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3376⟩,⟨⟨(R u75 Z538 75),(R Z5508 u127 127),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R u84 Z1422 84),Z6354,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u126 Z2391 126),Z3645⟩,⟨⟨(R u71 Z740 71),(R Z5691 u36 36),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6510,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2623,Z4392⟩⟩,⟨⟨⟨Z87,Z4876,Z87,Z87⟩,⟨(R u84 Z1002 84),(R (R (R Z5865 u53 53) u117 117) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1902,(R Z6936 u28 28),Z1902,Z1902⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z342 7),(R Z5356 u36 36),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),Z6134,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2171,Z3446⟩,⟨⟨(R u75 Z580 75),(R (R Z5562 u53 53) u117 117),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1443,Z6398,Z1443,Z1443⟩,Z2429,Z3732⟩,⟨⟨(R u78 Z785 78),(R (R Z5719 u38 38) u50 50),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1656,(R Z6548 u28 28),Z1656,Z1656⟩,(R u84 Z2702 84),(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5206 u22 22),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1018 84),(R Z5992 u28 28),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u7 Z1981 7),(R Z7452 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R Z5427 u53 53) u117 117),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u57 Z1248 57),Z6260,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u44 Z2248 44),Z3519⟩,⟨⟨(R u78 Z632 78),(R (R Z5621 u53 53) u117 117),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u126 Z1533 126),Z6438,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u44 Z2472 44),Z3860⟩,⟨⟨(R u1 Z814 1),Z5754,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1735 u36 36) u38 38) u50 50),Z6584,(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R (R Z1735 u36 36) u38 38) u50 50)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z4720 u53 53) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4837 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z899,Z5800,Z899,Z899⟩,⟨Z1760,(R Z6648 u99 99),Z1760,Z1760⟩,(R u121 Z2956 121)⟩,⟨⟨Z296,(R (R (R Z5262 u22 22) u38 38) u50 50),Z296,Z296⟩,⟨Z1108,Z6048,Z1108,Z1108⟩,⟨Z2058,(R Z7695 u28 28),Z2058,Z2058⟩,Z3327⟩,⟨⟨(R u78 Z479 78),(R Z5480 u127 127),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1363 u28 28),(R Z6322 u99 99),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2339,Z3614⟩,⟨⟨(R u78 Z703 78),(R (R (R Z5668 u36 36) u53 53) u117 117),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1584,Z6486,Z1584,Z1584⟩,Z2589,Z4260⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4862 u50 50),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R Z5838 u50 50),Z943,Z943⟩,⟨(R (R Z1865 u99 99) u108 108),Z6706,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),Z6092,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R Z7768 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3384⟩,⟨⟨(R u75 (R Z544 u67 67) 75),(R (R Z5517 u53 53) u117 117),(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨Z1427,(R Z6362 u28 28),Z1427,Z1427⟩,Z2402,Z3661⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R Z5696 u36 36) u50 50),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1638,Z6522,Z1638,Z1638⟩,Z2661,(R (R Z4408 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4885 u53 53) u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1006 84),Z5958,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1921 u117 117),(R Z6999 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u71 Z362 71),(R (R Z5367 u38 38) u50 50),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 Z1202 56),Z6152,(R u56 Z1202 56),(R u56 Z1202 56)⟩,Z2187,Z3471⟩,⟨⟨(R Z598 u108 108),(R (R Z5577 u53 53) u117 117),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6408,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2438,Z3752⟩,⟨⟨Z791,(R (R (R Z5728 u38 38) u53 53) u117 117),Z791,Z791⟩,⟨(R u1 Z1663 1),(R Z6560 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u84 Z2712 84),(R (R (R Z4539 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5218 u22 22) u53 53) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1022 84),(R Z6002 u99 99),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u7 Z1990 7),(R Z7529 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z5436,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u121 Z1271 121),Z6276,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u44 Z2255 44),Z3525⟩,⟨⟨(R u78 Z679 78),(R Z5632 u50 50),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u126 Z1541 126),Z6446,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2489,Z3868⟩,⟨⟨(R u65 Z843 65),Z5759,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1740,Z6600,Z1740,Z1740⟩,(R u56 (R u54 Z2881 54) 56),(R Z4777 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31024 ok31024)
