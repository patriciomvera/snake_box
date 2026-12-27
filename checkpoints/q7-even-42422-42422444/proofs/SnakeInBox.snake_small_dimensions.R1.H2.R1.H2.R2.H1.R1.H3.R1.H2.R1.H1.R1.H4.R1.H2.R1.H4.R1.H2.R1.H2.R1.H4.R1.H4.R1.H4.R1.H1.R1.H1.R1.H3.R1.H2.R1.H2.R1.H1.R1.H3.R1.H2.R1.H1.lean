import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s10572 : Store4 := (node (node (node (node (node (lf 1138821) (lf 1558295504352788506) (lf 1026919678603984948) (lf 1138821)) (node (lf 117657878806662) (lf 69826438324303) (lf 1026943867859796064) (lf 117657878806662)) (node (lf 864788446912544912) (lf 3539285) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15369674949) (lf 116561923440716) (lf 15369674949) (lf 15369674949))) (node (node (lf 1368199) (lf 69825498701911) (lf 981884781841825846) (lf 1368199)) (node (lf 8117414157133615939732) (lf 2007269) (lf 999907981276201030) (lf 8117414157133615939732)) (node (lf 9002857885867424759972) (lf 3416479) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1663051) (lf 16643981418) (lf 1663051) (lf 1663051))) (node (node (lf 1433745) (lf 7047258149) (lf 963882478899740748) (lf 1433745)) (node (lf 99517413499043) (lf 16577650871) (lf 99517413499043) (lf 99517413499043)) (node (lf 104466222497946) (lf 1008905281906409524) (lf 104466222497946) (lf 104466222497946)) (node (lf 1712209) (lf 8412580083304722071596) (lf 1712209) (lf 1712209))) (node (node (lf 14161207443) (lf 16712016101) (lf 1035944470044786772) (lf 14161207443)) (node (lf 1044936280432214152) (lf 17249018049) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 175926223028272) (lf 10469900316) (lf 175926223028272) (lf 175926223028272)) (node (lf 186922681532436) (lf 94565517049900) (lf 186922681532436) (lf 186922681532436)))) (node (node (node (lf 1335431) (lf 990912328639266970) (lf 98963563561012) (lf 1335431)) (node (lf 10537361555) (lf 7584161873) (lf 125351842627684) (lf 10537361555)) (node (lf 1482931) (lf 3440993) (lf 1482931) (lf 1482931)) (node (lf 117111747289221) (lf 125358553464916) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 1400971) (lf 193520556818512) (lf 100063075188790) (lf 1400971)) (node (lf 6375612447) (lf 8523817079) (lf 6375612447) (lf 6375612447)) (node (lf 9076653868811560468630) (lf 3506559) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 927853687049044106) (lf 810733702350274588) (lf 927853687049044106) (lf 927853687049044106))) (node (node (lf 1433735) (lf 1099004218327990436) (lf 1026932872340865100) (lf 1433735)) (node (lf 15369347237) (lf 25233924214) (lf 15369347237) (lf 15369347237)) (node (lf 1548461) (lf 119855828041818) (lf 1548461) (lf 1548461)) (node (lf 6107603027) (lf 918828889500385324) (lf 6107603027) (lf 6107603027))) (node (node (lf 46732801187861) (lf 876645) (lf 8486529212276024311894) (lf 46732801187861)) (node (lf 846773498580123812) (lf 3162383) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 9445602264933595545760) (lf 11543642156) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 52232641372183) (lf 94566456623148) (lf 52232641372183) (lf 52232641372183)))) (node (node (node (lf 1335443) (lf 15101305037) (lf 98964503134260) (lf 1335443)) (node (lf 981870491076804746) (lf 679987) (lf 126451354255462) (lf 981870491076804746)) (node (lf 12282388643) (lf 3391859) (lf 12282388643) (lf 12282388643)) (node (lf 127008023044291) (lf 125359358771296) (lf 127008023044291) (lf 127008023044291))) (node (node (lf 112710479126669) (lf 1859683) (lf 8486529200181396406336) (lf 112710479126669)) (node (lf 123158188531856) (lf 8523800679) (lf 123158188531856) (lf 123158188531856)) (node (lf 16711622839) (lf 12886007872) (lf 16711622839) (lf 16711622839)) (node (lf 114912724033677) (lf 1026906484464451612) (lf 114912724033677) (lf 114912724033677))) (node (node (lf 3288604689) (lf 9076843046387410583718) (lf 112157703094348) (lf 3288604689)) (node (lf 99517413499013) (lf 141303956185273) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058221) (lf 126450951569419) (lf 12685058221) (lf 12685058221)) (node (lf 14295916739) (lf 981879283881033772) (lf 14295916739) (lf 14295916739))) (node (node (lf 99516339626117) (lf 925773) (lf 117656200757334) (lf 99516339626117)) (node (lf 846773498580074636) (lf 3522869) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15235375299) (lf 12080463924) (lf 15235375299) (lf 15235375299)) (node (lf 1761493) (lf 8043744285419708792884) (lf 1761493) (lf 1761493)))) (node (node (node (lf 9463472261) (lf 14832738461) (lf 8486466144289054965814) (lf 9463472261)) (node (lf 103914386186381) (lf 1859763) (lf 1044936278686892054) (lf 103914386186381)) (node (lf 1482805) (lf 3449251) (lf 1482805) (lf 1482805)) (node (lf 1908933) (lf 15301738596) (lf 1908933) (lf 1908933))) (node (node (lf 7526974222789667537028) (lf 15369789635) (lf 105560633327680) (lf 7526974222789667537028)) (node (lf 1351717) (lf 16712130775) (lf 1351717) (lf 1351717)) (node (lf 16711688377) (lf 1106046) (lf 16711688377) (lf 16711688377)) (node (lf 14027448523) (lf 810742498040643628) (lf 14027448523) (lf 14027448523))) (node (node (lf 10134659219) (lf 15638257893) (lf 963886876946251860) (lf 10134659219)) (node (lf 8486322024707295297670) (lf 140753864720572) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823350956087) (lf 98966515908636) (lf 69823350956087) (lf 69823350956087)) (node (lf 14698569875) (lf 1026915280154820652) (lf 14698569875) (lf 14698569875))) (node (node (lf 954862087519248530) (lf 630829) (lf 119854284488794) (lf 954862087519248530)) (node (lf 16040583343) (lf 3547567) (lf 16040583343) (lf 16040583343)) (node (lf 125907840311491) (lf 12214730806) (lf 125907840311491) (lf 125907840311491)) (node (lf 2040021) (lf 981883683269722164) (lf 2040021) (lf 2040021))))) (node (node (node (node (lf 1204357) (lf 999920078253867210) (lf 1035926877456089140) (lf 1204357)) (node (lf 963870385950048390) (lf 69826438324271) (lf 123152819372128) (lf 963870385950048390)) (node (lf 1466419) (lf 3391835) (lf 1466419) (lf 1466419)) (node (lf 14295801989) (lf 117661435084876) (lf 14295801989) (lf 14295801989))) (node (node (lf 1630343) (lf 123710025195735) (lf 1026920777712959542) (lf 1630343)) (node (lf 8117414157133615939724) (lf 2007253) (lf 1044943977549987910) (lf 8117414157133615939724)) (node (lf 9002857885867424759956) (lf 3359103) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 58829979623499) (lf 1032298) (lf 58829979623499) (lf 58829979623499))) (node (node (lf 1695889) (lf 1099005867797004484) (lf 981896876067078220) (lf 1695889)) (node (lf 125905692565667) (lf 2039929) (lf 125905692565667) (lf 125905692565667)) (node (lf 103366039781530) (lf 1116991672695062580) (lf 103366039781530) (lf 103366039781530)) (node (lf 15101206733) (lf 8265060173910305767468) (lf 15101206733) (lf 15101206733))) (node (node (lf 14161240211) (lf 1908965) (lf 116555749605460) (lf 14161240211)) (node (lf 11611234467) (lf 17248821441) (lf 11611234467) (lf 11611234467)) (node (lf 175926223028256) (lf 105564659515436) (lf 175926223028256) (lf 175926223028256)) (node (lf 14295802005) (lf 1116987273641803820) (lf 14295802005) (lf 14295802005)))) (node (node (node (lf 1597575) (lf 14832853205) (lf 1116991671688314932) (lf 1597575)) (node (lf 120407060603027) (lf 7584161841) (lf 1117018059967381604) (lf 120407060603027)) (node (lf 12148170915) (lf 3490145) (lf 12148170915) (lf 12148170915)) (node (lf 125907840311429) (lf 14227947604) (lf 125907840311429) (lf 125907840311429))) (node (node (lf 1663115) (lf 193520556703776) (lf 8412634137495366893632) (lf 1663115)) (node (lf 1318945) (lf 8121147495) (lf 1318945) (lf 1318945)) (node (lf 12416639157) (lf 3539327) (lf 12416639157) (lf 12416639157)) (node (lf 981897982156300426) (lf 918820093004709916) (lf 981897982156300426) (lf 981897982156300426))) (node (node (lf 1695879) (lf 1099005867796758692) (lf 1026932872743518284) (lf 1695879)) (node (lf 12148056197) (lf 25233924200) (lf 12148056197) (lf 12148056197)) (node (lf 1548445) (lf 123154362876000) (lf 1548445) (lf 1548445)) (node (lf 6107619411) (lf 9150503889449974857772) (lf 6107619411) (lf 6107619411))) (node (node (lf 99516339626131) (lf 876621) (lf 1026938369899003990) (lf 99516339626131)) (node (lf 792728653582860428) (lf 3391773) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13624713411) (lf 100067638165556) (lf 13624713411) (lf 13624713411)) (node (lf 16577716439) (lf 8412580087702768582708) (lf 16577716439) (lf 16577716439)))) (node (node (node (lf 1597587) (lf 15101304989) (lf 918834386655871030) (lf 1597587)) (node (lf 1279039888305586188) (lf 1666396739890462770) (lf 136347495825514) (lf 1279039888305586188)) (node (lf 12282388627) (lf 3375481) (lf 12282388627) (lf 12282388627)) (node (lf 8486466157489704943750) (lf 15033253984) (lf 8486466157489704943750) (lf 8486466157489704943750))) (node (node (lf 112710479093893) (lf 7181475939) (lf 1026926275271098432) (lf 112710479093893)) (node (lf 11476967587) (lf 8523800631) (lf 11476967587) (lf 11476967587)) (node (lf 12953526453) (lf 15436144742) (lf 12953526453) (lf 12953526453)) (node (lf 990906280989769924) (lf 1035913683316555804) (lf 990906280989769924) (lf 990906280989769924))) (node (node (lf 9731940489) (lf 1908841) (lf 1117004865827848268) (lf 9731940489)) (node (lf 125906229502117) (lf 9445854497302812360888) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058205) (lf 126451354222599) (lf 12685058205) (lf 12685058205)) (node (lf 14295916691) (lf 981879284283686956) (lf 14295916691) (lf 14295916691))) (node (node (lf 117108525670533) (lf 925741) (lf 9150593986731289870426) (lf 117108525670533)) (node (lf 11879702695) (lf 3440961) (lf 11879702695) (lf 11879702695)) (node (lf 1613893) (lf 12080513076) (lf 1613893) (lf 1613893)) (node (lf 16711868629) (lf 963869283820683316) (lf 16711868629) (lf 16711868629)))) (node (node (node (lf 13221601413) (lf 1826911) (lf 963870382929657910) (lf 13221601413)) (node (lf 103914386137229) (lf 1728691) (lf 1044936279357980704) (lf 103914386137229)) (node (lf 169328347856932) (lf 3506553) (lf 169328347856932) (lf 169328347856932)) (node (lf 1613961) (lf 15435907174) (lf 1613961) (lf 1613961))) (node (node (lf 7527046280383705464964) (lf 15369789603) (lf 954875278302806092) (lf 7527046280383705464964)) (node (lf 55528894341157) (lf 16712130743) (lf 55528894341157) (lf 55528894341157)) (node (lf 1116998273120780468) (lf 94567328989228) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 13893198023) (lf 810742498443296812) (lf 13893198023) (lf 13893198023))) (node (node (lf 10403094675) (lf 15638257893) (lf 1026937270387376212) (lf 10403094675)) (node (lf 1044936280432230564) (lf 1720444884563640414) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12953575607) (lf 100066027552796) (lf 12953575607) (lf 12953575607)) (node (lf 46734814781461) (lf 1026915280557473836) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 954862087049461892) (lf 69826572574827) (lf 119855224012890) (lf 954862087049461892)) (node (lf 1450033) (lf 3391829) (lf 1450033) (lf 1450033)) (node (lf 125908377182403) (lf 125357211287616) (lf 125908377182403) (lf 125908377182403)) (node (lf 136354475983060) (lf 1008905279691817012) (lf 136354475983060) (lf 136354475983060))))) (node (node (node (node (lf 1335429) (lf 999920078253867162) (lf 1035926877858742324) (lf 1335429)) (node (lf 117659959222406) (lf 16040706222) (lf 1117015860944126048) (lf 117659959222406)) (node (lf 3691421747) (lf 3440987) (lf 3691421747) (lf 3691421747)) (node (lf 15369543813) (lf 13691076684) (lf 15369543813) (lf 15369543813))) (node (node (lf 1155211) (lf 123160269373646) (lf 1026920778115612726) (lf 1155211)) (node (lf 8117414155484147122316) (lf 2007221) (lf 1044957171689521246) (lf 8117414155484147122316)) (node (lf 9002857884217955877012) (lf 3383707) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 120410416455883) (lf 16643981424) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 1433739) (lf 1099005867797004452) (lf 981896876469731404) (lf 1433739)) (node (lf 125906229436579) (lf 206716307161192) (lf 125906229436579) (lf 125906229436579)) (node (lf 1581245) (lf 98965107228724) (lf 1581245) (lf 1581245)) (node (lf 1728595) (lf 8412634126500250615852) (lf 1728595) (lf 1728595))) (node (node (lf 7748434236364146507923) (lf 2040041) (lf 116556689129556) (lf 7748434236364146507923)) (node (lf 11745452195) (lf 141303889002688) (lf 11745452195) (lf 11745452195)) (node (lf 175926222913568) (lf 117659287601196) (lf 175926222913568) (lf 175926222913568)) (node (lf 9003002017000365523092) (lf 94566456573996) (lf 9003002017000365523092) (lf 9003002017000365523092)))) (node (node (node (lf 1204363) (lf 14832853197) (lf 98964503085108) (lf 1204363)) (node (lf 14698127515) (lf 974931) (lf 125352782151780) (lf 14698127515)) (node (lf 12148170899) (lf 3514795) (lf 12148170899) (lf 12148170899)) (node (lf 125908377182341) (lf 14227996756) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 1155085) (lf 17248821471) (lf 954868681233039424) (lf 1155085)) (node (lf 53330676293661) (lf 8121147479) (lf 53330676293661) (lf 53330676293661)) (node (lf 136901614297269) (lf 12080701492) (lf 136901614297269) (lf 136901614297269)) (node (lf 981896882577490058) (lf 918820093407363100) (lf 981896882577490058) (lf 981896882577490058))) (node (node (lf 1695919) (lf 57731273252903) (lf 1035940071595622476) (lf 1695919)) (node (lf 15369412773) (lf 16712130745) (lf 15369412773) (lf 15369412773)) (node (lf 12953559213) (lf 125353654567012) (lf 12953559213) (lf 12953559213)) (node (lf 14430150867) (lf 954857686116761644) (lf 14430150867) (lf 14430150867))) (node (node (lf 117108525670547) (lf 876589) (lf 1035945569153761366) (lf 117108525670547)) (node (lf 846773498580123788) (lf 3178801) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13624729795) (lf 123157382692916) (lf 13624729795) (lf 13624729795)) (node (lf 9076798001593970114710) (lf 918833287144243252) (lf 9076798001593970114710) (lf 9076798001593970114710)))) (node (node (node (lf 1597603) (lf 14832804045) (lf 918834387058524214) (lf 1597603)) (node (lf 88521223397525) (lf 2023651) (lf 8456634474) (lf 88521223397525)) (node (lf 1466531) (lf 3408249) (lf 1466531) (lf 1466531)) (node (lf 1630405) (lf 126459138850916) (lf 1630405) (lf 1630405))) (node (node (lf 112711552966797) (lf 7181492323) (lf 1026926275673751616) (lf 112711552966797)) (node (lf 11476983971) (lf 7986798647) (lf 11476983971) (lf 11476983971)) (node (lf 136902151184565) (lf 1106026) (lf 136902151184565) (lf 136902151184565)) (node (lf 990904631520952460) (lf 85769424027676) (lf 990904631520952460) (lf 990904631520952460))) (node (node (lf 10805715085) (lf 66528037642343) (lf 112158642618444) (lf 10805715085)) (node (lf 125906229436549) (lf 2105533) (lf 125906229436549) (lf 125906229436549)) (node (lf 12684992669) (lf 126451354222603) (lf 12684992669) (lf 12684992669)) (node (lf 14698602707) (lf 1008900881645305900) (lf 14698602707) (lf 14698602707))) (node (node (lf 117110136348821) (lf 827469) (lf 1035947768177016922) (lf 117110136348821)) (node (lf 11745452199) (lf 3506497) (lf 11745452199) (lf 11745452199)) (node (lf 14295802051) (lf 117659958689846) (lf 14295802051) (lf 14295802051)) (node (lf 2040023) (lf 963869284760207412) (lf 2040023) (lf 2040023)))) (node (node (node (lf 1122439) (lf 53332690034775) (lf 963870383332311094) (lf 1122439)) (node (lf 6936696433977169445004) (lf 1108019663920054450) (lf 999900283486847014) (lf 6936696433977169445004)) (node (lf 169328347856916) (lf 3539321) (lf 169328347856916) (lf 169328347856916)) (node (lf 1908945) (lf 15435956326) (lf 1908945) (lf 1908945))) (node (node (lf 81605370723245044590002182) (lf 15504007363) (lf 954875278705459276) (lf 81605370723245044590002182)) (node (lf 12148056227) (lf 16577781975) (lf 12148056227) (lf 12148056227)) (node (lf 104466222563498) (lf 94567329038380) (lf 104466222563498) (lf 104466222563498)) (node (lf 14966972619) (lf 819749697295401004) (lf 14966972619) (lf 14966972619))) (node (node (lf 10403111059) (lf 1908967) (lf 1026937270790029396) (lf 10403111059)) (node (lf 1044931881714614408) (lf 1720444884563640382) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12953575599) (lf 125354795368476) (lf 12953575599) (lf 12953575599)) (node (lf 186922681647172) (lf 1035922479409578028) (lf 186922681647172) (lf 186922681647172))) (node (node (lf 954862087519248516) (lf 69826572574823) (lf 119855224062042) (lf 954862087519248516)) (node (lf 11216124826914795126800) (lf 3424597) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295867589) (lf 12885770304) (lf 14295867589) (lf 14295867589)) (node (lf 1558297154224275482) (lf 1008905280094470196) (lf 1558297154224275482) (lf 1558297154224275482))))) (node (node (node (node (lf 1597573) (lf 999920078253801626) (lf 1035926878798266420) (lf 1597573)) (node (lf 1269787) (lf 7584211049) (lf 1035953265735155812) (lf 1269787)) (node (lf 12282405043) (lf 3490139) (lf 12282405043) (lf 12282405043)) (node (lf 125908377247941) (lf 13691125836) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 1269899) (lf 123160269340878) (lf 1035927976967716918) (lf 1269899)) (node (lf 8117414157133615890572) (lf 2023543) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9076626847213796245654) (lf 3408255) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120410282221763) (lf 774704905331245084) (lf 120410282221763) (lf 120410282221763))) (node (node (lf 1695883) (lf 9003056068993060733092) (lf 1008918473831350348) (lf 1695883)) (node (lf 12148121765) (lf 206716307161192) (lf 12148121765) (lf 12148121765)) (node (lf 1548469) (lf 119855827992666) (lf 1548469) (lf 1548469)) (node (lf 5839167571) (lf 918828889097732140) (lf 5839167571) (lf 5839167571))) (node (node (lf 1220629) (lf 925803) (lf 116556689178708) (lf 1220629)) (node (lf 783720904639398026) (lf 3514795) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 141300197744801) (lf 11543593004) (lf 141300197744801) (lf 141300197744801)) (node (lf 47834326425623) (lf 1116987273641852972) (lf 47834326425623) (lf 47834326425623)))) (node (node (node (lf 1335435) (lf 14832853149) (lf 1116991671688364084) (lf 1335435)) (node (lf 14698111123) (lf 974899) (lf 1117018059967430756) (lf 14698111123)) (node (lf 1499315) (lf 3359091) (lf 1499315) (lf 1499315)) (node (lf 15503777987) (lf 125358687682646) (lf 15503777987) (lf 15503777987))) (node (node (lf 95118293082253) (lf 17248821409) (lf 963875880487796800) (lf 95118293082253)) (node (lf 123158188531868) (lf 8121147447) (lf 123158188531868) (lf 123158188531868)) (node (lf 12953526455) (lf 12214919222) (lf 12953526455) (lf 12953526455)) (node (lf 981897982089117834) (lf 1026906484061798428) (lf 981897982089117834) (lf 981897982089117834))) (node (node (lf 927837190414745734) (lf 9076870068535266394278) (lf 1035940071998275660) (lf 927837190414745734)) (node (lf 15369281669) (lf 17249018089) (lf 15369281669) (lf 15369281669)) (node (lf 12953559197) (lf 125353654616164) (lf 12953559197) (lf 12953559197)) (node (lf 14698586323) (lf 954857686519414828) (lf 14698586323) (lf 14698586323))) (node (node (lf 117110136283283) (lf 925797) (lf 117655261233238) (lf 117110136283283)) (node (lf 846771849111306380) (lf 3391797) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14161633475) (lf 125356405981236) (lf 14161633475) (lf 14161633475)) (node (lf 15101255893) (lf 918833287546896436) (lf 15101255893) (lf 15101255893)))) (node (node (node (lf 7158066364012550996100) (lf 14832803997) (lf 954863183674900534) (lf 7158066364012550996100)) (node (lf 86322065875085) (lf 1859795) (lf 1044936278552674324) (lf 86322065875085)) (node (lf 1466515) (lf 3424633) (lf 1466515) (lf 1466515)) (node (lf 1712325) (lf 15301689444) (lf 1712325) (lf 1712325))) (node (node (lf 6346382602072256233604) (lf 15504023779) (lf 1035933474525855808) (lf 6346382602072256233604)) (node (lf 15235113123) (lf 16712130791) (lf 15235113123) (lf 15235113123)) (node (lf 16711622837) (lf 1106032) (lf 16711622837) (lf 16711622837)) (node (lf 990906280989720716) (lf 7527082324569524437036) (lf 990906280989720716) (lf 990906280989720716))) (node (node (lf 14026940557) (lf 66528037642341) (lf 1117004865827897420) (lf 14026940557)) (node (lf 15503646887) (lf 1810621) (lf 15503646887) (lf 15503646887)) (node (lf 1564735) (lf 9329049706) (lf 1564735) (lf 1564735)) (node (lf 14430134419) (lf 1008900882047959084) (lf 14430134419) (lf 14430134419))) (node (node (lf 117110136283269) (lf 827437) (lf 1035947768579670106) (lf 117110136283269)) (node (lf 12819226795) (lf 3522881) (lf 12819226795) (lf 12819226795)) (node (lf 15369543875) (lf 12214681654) (lf 15369543875) (lf 15369543875)) (node (lf 1843413) (lf 8265123228703135580212) (lf 1843413) (lf 1843413)))) (node (node (node (lf 1237127) (lf 69825498701915) (lf 981884781439172662) (lf 1237127)) (node (lf 8117288054694580748428) (lf 2040053) (lf 999903583229689918) (lf 8117288054694580748428)) (node (lf 169328347742228) (lf 3187075) (lf 169328347742228) (lf 169328347742228)) (node (lf 1044949476048404616) (lf 917610) (lf 1044949476048404616) (lf 1044949476048404616))) (node (node (lf 1187979) (lf 7047258211) (lf 8412679180088710447180) (lf 1187979)) (node (lf 15369281699) (lf 16577781943) (lf 15369281699) (lf 15369281699)) (node (lf 104466222563482) (lf 1008905281637974068) (lf 104466222563482) (lf 104466222563482)) (node (lf 16040714439) (lf 819749697698054188) (lf 16040714439) (lf 16040714439))) (node (node (lf 12013723795) (lf 16712016101) (lf 1035944469642133588) (lf 12013723795)) (node (lf 1044936279761125512) (lf 1720444884563509310) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 105565935550638) (lf 10469851164) (lf 105565935550638) (lf 105565935550638)) (node (lf 186922681647124) (lf 1035922479812231212) (lf 186922681647124) (lf 186922681647124))) (node (node (lf 100065692762246) (lf 69826438324327) (lf 1026943867457142880) (lf 100065692762246)) (node (lf 12953460909) (lf 3490133) (lf 12953460909) (lf 12953460909)) (node (lf 15369609413) (lf 12885819456) (lf 15369609413) (lf 15369609413)) (node (lf 1558297154224209946) (lf 1026919678201331764) (lf 1558297154224209946) (lf 1558297154224209946))))))
set_option maxRecDepth 524288 in
private def p10572 : Prog := (q (q (ReplayFast.packedGroup 6 0x9d2016c02d012502ae055816486db02b41b640bb8176046e082811a8087083c0a58042865f09ac13683ca807709b413583b6800b0cbc002803b0296023413ac07b0149056e1e28274828b0514087815b027d09d6224827704ea0f1a224c3d904f21122250c3e304f2114a1e2c26b04d209b41e2432f8022004c1974451877209e41f6442b80d2028c250440d84d609a4215440b83b2023c102431f863e0c8a203c0c901d1100e082831e80c705bc03184bb035d0e460568390879b053422842ff80da005a13dc27b05fd09f6204840b081a09f4201435f89aa0b2a198c1af037206da192c0ad06bd062610a818906490a361e6833082c705640b1404b851a101a005c00b00950c5e18b82c885bb0acc0ac82dc8097012c0d741cd846a0aac0e640b7816e02cc12244cb82fe096213ec27d04aa0bfa250c2c903bf0c5417782fb03bd103e133840e893f0c7c165434f81fe0d3a21cc2b104fa0b6a21bc43904fa10da202c26708cd09ee13d827f08090b9e0e382e6893b02cc124445181fe03c2173c06905cd112e12d8244879b09a41e642e7855a0b9a21ac46b04de11ba114c229094d0ffe064824a879b099c2474355819209121a7c0c901e10ce61378462866f098c1254333866610e219ac26704de10ca199c26908690a3e134828e83bf13340ef4331892609bc24542cd859a0ffc1338400859b09bc13484088417082c166432d82b2132a0eac20f03a90bb6084832c80830544176403b808200ec002c005000e0cbe073804d0351010e04682050536050a020c0410086039c00a81a8859b0234166432d828e04f2195c11b0522077217ac2f5065609c4137844886570bd4244827508a10bd6133826b04d2112a029c3cd04e6118a00cc05300310b360e782048577057c0a2814285730cdc1338334852b07240ee422b82ca08ac18382f483db090c011c29703c9007e011801f052e0a540f642b784fa05641aa424d815a08aa07ec0fd099108a618a82ef099107361628293062504e611b8244824f073410a84d680430aa416d401d84ca007409380210092057c02581f50662089c19c832f02b2127a010c13905c2099414f82b705720ccc1148021093a09342524107857604b408342b980960ae4113422980461282098c2290651049e010801f0576043c093401d86720b34010801d026e0d3c098832d06620cbc082815905660b7c193832b05de0bdc08d84f502c1029e0aa80a689eb02e407d80dc820f008400f8107024d13ce011802109e308dc12844ef808602c2259c14b096513b6214841584d61052275c45104f20f82227c26b089d139613583c8875b09ac21e438984d60eb21b7c14509c90a3e1b7835d00d20e22146c2ab0589028e146828f01450d3e09c834e84b308dc12c44e9821a01bc092435782ee061400b434f85c20a7a176c0250052034c077425984b2090a08ec2ed023903ae06480ea860307240ef42f18056009c105834e8147077c08e82f106010276012800d0002009c051809c869f073c104433d82a213a219dc33d06ae09cc19d433d84ce09b419e40ed81fe03b21a6c34d04de09a41ab434d869a099c1a744e9818e03ba273c21f03f90d5615882dc83ab07541aa416382c6129a027c02901ee013a272c15b021e04f2053c219006a029a03ec0c7024101e603e800300f1138e0bf824289c30a5c12144df81ee057a26ec2610485136e01a80f089b3034c09244d7830e079225ec18704910d56046820486a308ec00b41ff843e07fa192c07303c90c8611d8239002d0bce15082d882c70bcc0b1430f80ea049203fc0cd024100e61aa826706a1006e00d80388033006401c405d80ba01fa186c21705b1028e03d821701450c2e14a829e85f3041c0904229860e08a2175c32105d50bde17c82f685e30be41784307861a0c2a169c30d060d0a4e192830f052500ee012803a848b0a841224125854a04920d4c02b035106b601581ac81b3008406c40e78052039a042c01f010900e601280388107007c0414081803e0202125c2a10495091e150824684930a8412441e585460792091c2a5024504861528120853f0a7c1694091804e024216bc2a5097902d601080b4813f0b9416c407f803e01fa04ec09f05ae02720c9c02303250a16112822703aa08220d5c02b035506be01581ae81f303e4142431186420c44149431785e605920e5c1cb043a07f2179c31705e50dc61b8838b871601a41af432385520b1a18cc32706070c84181431786320c5a17dc32105f50c7e26a811a85db0bc417c831d05910ba6192832309ad00de029803681fb1354163403d807a03f201bc025003200da01ec03d05da0c7c17444af84ce0f9a17fc2a9095d0b9e0ef82ff05920b9c18d44d785520b7a26ac31505df0c8417744d3862a0b22268c1c703bd133e033811c899b0a4408e44cb85660b7a264c10502390bf618c82fc898f04fc0a0811501cd053e0a782d8898b08540c381b2861308a418b83190611090e15082428987071c0ee44c1827e050c01480b301ee039a25fc149028512f60a38109024112ee023804b002d12e610881b6896f0a94066824a896b035406280168967086416c44b183460802257c2c705ba12b618984ab864a0c8a254c2ad0591129e15782c8877707440e9801681eb03d413680cd081103d606480cd077502d605a80f501b1) (q (ReplayFast.packedGroup 6 0xb440d74005800a06e2003c00700170b0c0194007800a002c00383fb090a0d2c12f800f01c9001e002800701c9002e002814b001600741fb807f08e50076002801f000f05fc02d800700660b8400e401f83fa002e002800b003e001c019805b02fe052c12f82e1028a090c013823b0472012404b401f82de002e00f800b00b60b84019400b8066007c002800b04be07d401d82e10296042409a829f0242048c15384c100ce0254043816902ae012c0d3830505fa0c04202404b843e0b7c193830300e207fc0d18380803f001406f817f00b6001c172801d8296097c0a282430496009c0448239003e047402580630039037e08f80050076052c03fc109026e01fa05bc0cd048d003e0a58109033a0224021800f023a090c1228179096901c60e482fb060607740c58173010e0682024c0b7029604240a1808900960b5c0d2812d00120122025c0c5096a041c024c14b0212003c00b804b0092057c176404380e2035409240158336037a002c119006600141708014800b00cc005814b03d6010c107808d000a086c00e810f027e0a6c104802b0229043e046814b03e5010e0d680e5021e07ac021800b037a021c10041a7839611040d38458821f07ac0218033021e06b626580e4821f043c072800b037a021c029809f035a087c0c5831903f1043e072814b021e06740438007001e002c029809f035a087c0c5801d060a047417e824302e60a5209fc14309be04fa100c053013e06b4133826d0316087c1ef82d3056107e60fc82b3065a10dc16d41f9885210e421341f3821e06720f5c2610065073e13081bd829605fc0a24117837a06a2002c08d041e00141034115833a051408a811706ad06860a581a0838b0c2416441a183420f2a0dcc03b08a1069e0e484b0833b06842608244806700cc072418b8392139a0b7c16f04f1047611d82390521014e029826704da0f3a019c14b023a0684019411d833a0234003801f0067098c27140078432001c019818b0239007e044808d004e08ec11c84bb003e0a420d0c299047603da05bc0b7009504f613b813c8097012c148400f804e003c07b419d801607ea073c267074902ce11d80bf0491025e1a0833f0521002e0dc800a802b016c072400b802a085c0a5800b039e0bc4105808d03ca086c104806d00e601d40de822703e607ac12c80e501ee069c13b834504ea0d0a005c1f90015018e03183f9043a0fd2031c221043e0fc200fc225003d012e02480e68017039410b814b0016098c121824b053208e426080970239002e00a8217029607940b581c5052e0a6c0e881d3099612f412184c1023a094c0ce8087006606cc0d0800b00c612d4059813d02ae09f4207804b04f60c5410083f880970c8c02540b1827e05040148276813b00fc058809c8523052c13b8017011203da13bc115022e005a0b5c027004a029202ac0a1014a0154058411d866206d2081c0cf048d005604f8015039e085c0468209041606f40b581e50296089c0f5825900ce07cc0d780f70206047213ac0f70532069c121801704a6012419184c70626055c174416b830e05ac0d4411d8552047212cc2a1022a08ec14e4015802a027e1e8826d013d005600a81b9830e03961e2826b04da099c1e44015808600540d780e5035b06b423c826d07a506b613381b881cb085c150814b05b206b4039833b043e03920d7c27704da12ba08fc32f0941039600e81af09b900560218015042e052c15082c305b20b9408f80e503fb0f1413582670889039610b81b503fa099c072413184da099c1df4021844204c4010424f857e035c11b825b049d03960198025069203940d7831f084107f60198025068e03940d7831f083d047e10b814b043e0aa4164831506260bbc18184ab05be055c02681fd010e04fc14d8299023d01360e282910099010e02183c0835f085c14b823b04720bfc0f24145848609d412540e5804a085c0a2836f012e0ad40f280e5077506b60f282cf09c105be136826b0785005600a81bd0449016e15084b2802b0f1c10581ad002a016c13384e4802b06b41e38015013f099c1f44015835a0f1c105821702960a8413383e7013e00541df826702de13920d6c26d078d016e10b814b0542061c02d82d9059e090a0d5c18104b1013626781e4802b0dbc02681ab002a06b20b7c31f00b70a5c02d404d830e002c0a2836f01120ad402680e5035e05bc0b883b7033a090a021c26d04ce0f5a018c2c3076a10ac2494005841e010c018800487a3125413983e48797130412443c7873e09cc1b343c589d609c413983c686bf087c21c4277892609cc1f141b984e60f42048c09104de09cc1ec4091891209dc1f0405b842a061c0f2800b053208ec0b880f7035e016c0dc83b7012108061818200823f0794124824300ce02e4129835f023d0f061ea827309050c7e0828187097a090c05c8253063d09e6223827907a90ede10a802b0312005c0b581b7012e079207bc143027e03dc0734351820a0472194c23b017e0912188c26b087d0ad615a80e6815703ec05542b584761272158c32904fe0ac416d4293820a0c442694015809a0054073409384d2024a106c105056a0a4a0d2c24b048a062c1a840318296083420581a5011a010c10282970536130409f824901ee062c07380310012013a13ac2990981059620184a6812709b41e040318062) (ReplayFast.packedGroup 6 0x954018826700bd00c6018801b04ae132c04440318036095401880ce80bf117c21583b280630bd406580e480370044018801b00be00de0c0825303e2085426584c5036e03dc0cf811d006d017e018801b00a7060402f401b8062094c00d805301ea040a029c125003700c402984cb023a006a029c00b09da08a40968069028d00c616680a70731006e00580d104aa00c2008c01b012a094c08184cb0022002c029814d00ce054c0ac822901e9014e00d809504a6040c26580110016054c07a80318062014c13683a680a7014c136806904520efa04ac01101c9006e00380118022006c0564011818a02b4008801b8242006c04a4011802207c405581c104ae099c143847f00431234010846a81570704005816701560e62044c267011102ae05383fd07e602ac20840a78016029a056c0db03ee037c08e80db01be03a40e082570516099c23f8433015a0eba074c1c1001607c40b3817d042a0b34199800b05920c5418d82ef060e01340748269047e002421440e9890209341d840df81be036e07480da82cf0ab4157841c81d3047400840df85ea060409040db85ea065c09040c583860bd2008c00b05860b3400880df014f090413481650851029610b8075014e060c0ba80c70075028606d80b501d1022622d842b075d00be155802e80b700fc12980cd00b5013e02d82450532010a017c2ad055e1062006c1550112003405284bf014200bc117816709de013a040c0c5010101fe11b807e82db017417a416b85920c5417d82ef046e090c09c817301720caa0acc42904da0efa0a7c15909a1050606581ac825b04b41388140824b04fc08c40d1824a034206bc0cf089e124202fc12101c900ce08180e48017053c0058255019e0954094811d0249002e0198129054200fc12982bf046e035c12784f1037e002c02f4111842604420a7c253010704a40a7808301c9053e08e80f882230b8c0a74083819201aa019c1290106032408881290066054e12a812584ce09cc1ee41118252020c06480f9873e09b41b44083825200cc129810301060954067c26704e21132041c12904a601ae081838704d60e7a019c2a104a608dc06b806b0066020a05fc0cf017e005a041c03f04a6020c19480cf002d01be11c823b00dd0346248826d07bd017e15f80f900be0442060c179048502ae11081c480ef05cc261406f80ee01bc00b406d80da005a007c063001d029e0a881e5024a074c0e880d10182005a02ec0a70156054a02ac05d00a9003e15c800e80f70ae403d40d38572034a047c2b9011d05a615c8320801b0ae4006405b8572016a024c2b9009100ee15c803a82c30ae413b415785720d5a027c2b9009d005e15c801681030ae41dd405f80be0202092c1570249014603a80510536041a0afc075020d0566033806082af0a6c0f2415382aa136a0a6c187042a07b20a5c2670915051e1c483b4828b129c25682dc82870d840348372801f0a6c0e881d3001e01420a0c3ad08c504fe133826b07dd04f61338118826b02e409c412d8876099c21e401184de099c008412b884a09a4214412982520e64134839e825309bc08fc267072d03ae08f8392806300c423140df8762100422e842b091d00461d78119091610ac22d40038022000a04ec0630139030e0a880ea80d70af4061405784c2037a00dc0570035016e0a9805a801b052c035400380060032091c211038605fc0d9411f864a0df2056c0ad045501ee0c3807b04860a5c11d810703120bfa08cc409023e0462090c26307fd047e2048273059a0ee408ec0c904c6040a08cc27107d9045e0a680ff080d045613184b6820705fc12540d38642034c124410182a21362077c151018e040a076c1c3097101460a9830e807b014401e40eb81a201dc09240cb8192020a030c1090195017e02f806080c701d40a9821702d500a60668082804b0094014833c808f08540c38086805702e40414027808e00ac0138062808b009401482d501dd00fe01f8045022a03ac0768100822b0d34014802704a60d5414c84be81d70d34075833a8227066c12540eb804a00a407540ed804a00a419d814d01d902c6014802702920502011c215030e008c25e408f8292023c071813c811f005c04780b0803706c400d4111857e04a2087c2a302aa0c3206dc13b01b5041e10b81e4820704ac17c40f7837605b40c94083846e112a02cc0590105037e09b80cd01be048416a830b0489037e14c82448197051c09240c3847a064412840bd852e08141048171022d025e0118248812b05341a7404382a6010a03ec15100f9012e20982710851002e0898111057e13cc11b800b06ae040c025408b8116124c13884528117099c1358456810f009401581b480ff061c121407b847205ec1214049831a0122038c23b01860912035c017011202c2031c285040d003610781d90116003408b8208801b083c00682050352022c25d406180c20a7202dc245053208e411d812500d6005a024c15302f60122025c1110226005a024c075007713a4092810b002d00ce16081d702260a72006c20f040500060068000803f05640b04001800201ec0b5401d84460752007c0bd0196005a005c2bf01ae08f40c7825080130abc1494005800a001e048826704da09a41ed4005800e023401981cf000a0394003808d0296042426082d701ee0024005805b001e))) (q (ReplayFast.packedGroup 6 0xabc16283130956006c1cd4005801e0014008800b055e0b1418a82ef023213240f8838a800b004c008800b055e0b1418984ab062a0bec0078015003e00a40198007019a0014023802300c20074033830108f60adc23a402380160abc162831505f6009200fc0150026004400582af058a0c4c255831505de04641b380bb072e00ac1cd839f00370adc1d14015802a00d400a80c70052008c00780130022002c15782c5062612ac18a82fb0036011c00f826f004b018400e8067060211e200fc489090e0adc246401b85860bd415282e509650056161813b002a002c1578011058a0c54177801302320c7417b806e80270df4008c2af0016004401482c506260c7425582f70026006c133826d003e027a00dc06d002704a4008800b055e0b1418a82fb0026099c1318355096e0a640b9810100ce07841c64013825200440128149019a00b40c6817b03c600ea008c04d00160abc162831505de00440098267003613241b9401b82860e32009c00b02520044009800f0192099c0f78149055e0b1418a82ef04d600bc1d48065027e006c0338126805f13240338127070d004e133837e8023099c007812900160abc162831505f600c40178029006a004c066804f000a018400e8067060211f40088476803f0cb40a2801102c6007c1408283015200e41a9803c805f00bc026402b8056046a027c46700221182026c26701f100ce0f78004806304a4018803500d900c6036802f858604ec00a8128804707c4007c00f004600bc20d84a9062a0bec0198063009a105a017c02f006200cc024c03f01c900be018800b005200bc01182c5062612ac024846d085e11bc15b84708093003c01180310052002c01782c5062612ac0198049062a0bec026c07702410126216804788be118c15b84648067001c0118435001e008c0188029018e002c01782c500660c5417d814e80670ce422d403180460ddc0118119008e002c15782c5062a0bbc08d80b90062098c019404780460ddc0058031019600bc162831505de008c08c82c30276003c2648015071500c6011809100460ddc005802305960c7417b831505de0464007810506fa127c26480b900ce05b41c540238062008c020803f00a101061338414807f098c06681028063008c1ba8023006200fc1b582e706b500fe161813b001e002c02082a104c600540fd8213010a126407284cb0206048c0bf805d010e03b407b8243017e128c14b829903d200fc11684a48083008c028401584c6032c0648155024201c400a80a101e60362011c02304d609a41368383071e04741b24035819a098c020804e8047129c18a82fb001e00d40118129019a053a01ac031038e00d412e8267055e0dcc004823302d60e6201ac00b04ce0e741b98105039900c6007802384ce0e32007c00f06ee008c0c08121001e04c2011c051001f008c00782630302004c0908031008e06e2007c023006a002c0fb800f009a024c0178155013a01ac024817d0819012610b82c504d20fac0248430809b0df4007c023006a00bc00582c500e60134007805b00ea08d410b8078801f01d4007404d80e607dc0118217006a00bc161815500aa0274035813b009a01ec00582c504d20c4c1ca8235059a08340cc81950932079c251407b842e002c1628269059a0e54024c23500910136026817d04d20c42026c00b058a085c026823500f30124166407383ee008c0398004801f003c0af407582fa056a039c1f7004600d4017800b058a0c7417b831505de055404e806b023201be08d84c90172019c0b6406b82aa0292011c00b02520604090802300d601b6136836280d70b0c13181f7015e060408a824b027602e424d816500cb0db41ac4023801604a413182c303ee02bc0c0812101d6126c011813a80c70ef4139842880bf085c1248097016608e4039806c80b709a41ca4013819a004a026c26908d1012618a82ef062601341064023819a0cec07284bd00de008a016c15109d2016c12482990185004e02480630059000e009800280bb08e40604047808e01ea02dc04101a50166058808e80ab016402a4035806a06ac028c12b04de014201ac02900ca002c165831d05ee016c02f822902ca0bd4003803500ce02e402e833480cb0b3408c813f04b601fa02fc25b026a059202dc02900b60b0c09d80790016097424b837102820b0c09d8079051e125a02dc029058604ec005825d03ee02bc24d81ab01d609a41ae839106f501260318048805300a40658128805300a4003405184ce108a005c0510016095c08f4051801609541298051099604e406480e480a3035c08e80d0806b001c17a8035055e0b240b28351063a02e403382f7079a0174199404381fe039201bc0c7000d00c6114816500ce02e40838297048d00b603a8051020e0354040400b801604a2008c27f0289002e008800b04a600c4016810301720de40b28372805b00dc016403f84260b6404c809b010a019201bc011006300fc12980310086016a018c299021604340ab80b6805b002c092837904a6059405c806a802300440948253019a01aa00dc2c9062e0c5407d82eb005a03c2008c0110232099c00d4011802207dc0184021888a09ac23c401180be006c12a80110112008401b80ce811300840d5805e8043017c00d81f104ae099c23f825704ce0a24143802080bf006c09e80318036) (q (ReplayFast.packedGroup 4 0x3c00582cb062a0bec0b980128003006c0728121001203940aa800b05960c5417d8213000e05cc0c2800104c609140b4800300270034010400980a6001c005812d024a006400a8146800b00140218008801b099c13883848013098c097811301c10016002804100950016009801f01ca00140118009021e011402f817b031a00340718116801b058410b801703c60032004c2af0016002416383130956099c13880cb088e110c226835f08a90026157800700160b1c18a82fb024a03f40038125025a00840b980090491008e0728013000a008c00fc013003e0012010c12d052a0082011c20f0006009c04680bd049206140bb815700b20584071815d0575007e1508110803301a405181df0589005613382710755004e00280e5079a045c06580ff003202d413180dc802303e413383c6800f001c00980ef0021001e00a80070519005601f80148037060419b401585ea001c02b808a800f005400380ef0009001e024800680270054002801b026e004c06682630206022a009c015000a006c09b8013002a006c09b800504de052a00ec0e70741006e16b80cd021201f40034015802a033401b401582660b5a009c48f04d2124a008c057000d003e10782f2801308c40ed8008800b00141bb800504ce0de2002c01300220014014839f0016) (ReplayFast.packedGroup 1 0x4008812901060474006400184ca00740088129019204740048005000203940aa80030302027402f400381ca0484072800902aa0014161800105ca))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10572 : (runProg 5 (evenMask 217) (s10572,get4 s10572 0) p10572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h64 h76 h79 h84 h93 h100 h108 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s10572 := ⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z2320 u46 46) u61 61),(R Z5405 u120 120),(R u65 Z20 65)⟩,⟨(R (R Z541 u76 76) u79 79),Z2839,(R Z5840 u120 120),(R (R Z541 u76 76) u79 79)⟩,⟨(R Z1232 u120 120),Z3715,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u100 Z1752 100),(R (R Z4849 u12 12) u76 76),(R u100 Z1752 100),(R u100 Z1752 100)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z2407,(R Z5485 u120 120),(R u71 (R u65 Z126 65) 71)⟩,⟨Z701,(R u126 (R u121 Z2996 121) 126),(R Z7751 u28 28),Z701⟩,⟨Z1336,Z3875,Z1336,Z1336⟩,⟨Z1871,(R (R (R Z4899 u12 12) u76 76) u117 117),Z1871,Z1871⟩⟩,⟨⟨(R u71 Z321 71),(R u54 Z2573 54),(R Z5724 u127 127),(R u71 Z321 71)⟩,⟨Z895,(R u121 Z3060 121),Z895,Z895⟩,⟨(R (R u93 Z1497 93) u125 125),Z4288,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2030,Z5241,Z2030,Z2030⟩⟩,⟨⟨(R u65 Z428 65),(R u84 Z2707 84),(R Z5780 u120 120),(R u65 Z428 65)⟩,⟨(R u84 Z1022 84),(R u126 Z3303 126),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z4748 u12 12) u76 76) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5307 u117 117) u120 120),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z2346 u125 125),(R (R Z5412 u117 117) u120 120),(R u65 Z26 65)⟩,⟨(R u93 Z631 93),(R u54 Z2890 54),(R (R Z5857 u117 117) u120 120),(R u93 Z631 93)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z3760,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z1756,(R (R Z4862 u12 12) u76 76),Z1756,Z1756⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z5503 u117 117) u120 120),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z714 7),(R u57 Z3019 57),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1393,Z3885,Z1393,Z1393⟩,⟨(R Z1920 u117 117),(R Z4949 u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩⟩,⟨⟨(R u71 Z328 71),(R Z2611 u118 118),(R Z5739 u117 117),(R u71 Z328 71)⟩,⟨(R u84 Z903 84),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z4638 u120 120),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u57 Z2089 57),(R Z5265 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩,⟨⟨Z459,(R u62 (R u54 Z2777 54) 62),Z5802,Z459⟩,⟨(R Z1124 u118 118),Z3382,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1655,(R (R (R Z4781 u12 12) u76 76) u120 120),Z1655,Z1655⟩,⟨Z2207,(R (R Z5311 u120 120) u127 127),Z2207,Z2207⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 Z2388 126),(R (R Z5416 u120 120) u127 127),(R u65 Z31 65)⟩,⟨(R Z647 u79 79),(R u57 Z2947 57),(R (R Z5863 u117 117) u120 120),(R Z647 u79 79)⟩,⟨(R u121 Z1276 121),Z3835,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1805,(R (R Z4883 u12 12) u76 76),Z1805,Z1805⟩⟩,⟨⟨Z288,Z2507,Z5638,Z288⟩,⟨(R (R Z809 u76 76) u79 79),(R u57 Z3029 57),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u84 Z1429 84),(R (R Z3998 u12 12) u76 76),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z1963,(R Z5044 u120 120),Z1963,Z1963⟩⟩,⟨⟨(R u7 Z342 7),Z2663,(R (R Z5747 u117 117) u120 120),(R u7 Z342 7)⟩,⟨Z907,Z3115,Z907,Z907⟩,⟨(R u126 Z1544 126),(R Z4695 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2117 121),(R Z5288 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩⟩,⟨⟨Z483,(R u62 (R u54 Z2786 54) 62),(R (R Z5813 u117 117) u127 127),Z483⟩,⟨(R Z1128 u118 118),Z3570,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u65 Z1704 65),(R (R (R Z4795 u12 12) u76 76) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5382,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u126 Z2394 126),Z5476,(R u65 Z62 65)⟩,⟨Z686,(R u121 Z2962 121),(R Z7255 u28 28),Z686⟩,⟨Z1288,Z3861,Z1288,Z1288⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R (R Z4891 u12 12) u76 76) u120 120),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩⟩,⟨⟨Z295,(R u121 Z2541 121),(R (R Z5647 u117 117) u120 120),Z295⟩,⟨Z864,(R u121 Z3047 121),Z864,Z864⟩,⟨(R u84 Z1438 84),(R (R (R Z4046 u12 12) u76 76) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u71 Z2007 71),(R Z5204 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩⟩,⟨⟨(R u65 Z415 65),(R u100 Z2695 100),(R Z5760 u127 127),(R u65 Z415 65)⟩,⟨Z969,(R u126 (R (R Z3210 u118 118) u125 125) 126),Z969,Z969⟩,⟨Z1560,(R (R Z4735 u12 12) u76 76),Z1560,Z1560⟩,⟨(R u121 Z2128 121),(R Z5299 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩⟩,⟨⟨(R Z489 u76 76),(R u62 (R u54 Z2792 54) 62),(R (R Z5832 u117 117) u120 120),(R Z489 u76 76)⟩,⟨(R u71 Z1175 71),Z3620,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1744,(R (R (R Z4810 u12 12) u76 76) u120 120),Z1744,Z1744⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z5396 u127 127),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2342 u125 125),(R Z5408 u117 117),(R u65 Z21 65)⟩,⟨(R Z543 u76 76),Z2840,(R (R Z5847 u117 117) u120 120),(R Z543 u76 76)⟩,⟨Z1235,Z3735,Z1235,Z1235⟩,⟨(R u100 Z1753 100),(R (R Z4850 u12 12) u76 76),(R u100 Z1753 100),(R u100 Z1753 100)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z2428,(R Z5495 u117 117),(R u71 (R u65 Z127 65) 71)⟩,⟨Z702,(R u126 (R u121 Z2997 121) 126),(R Z7752 u28 28),Z702⟩,⟨Z1337,Z3880,Z1337,Z1337⟩,⟨Z1879,(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),Z1879,Z1879⟩⟩,⟨⟨(R u71 Z322 71),(R Z2607 u118 118),(R Z5728 u117 117),(R u71 Z322 71)⟩,⟨Z897,Z3071,Z897,Z897⟩,⟨(R (R u93 Z1498 93) u125 125),Z4306,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u100 Z2067 100),Z5261,(R u100 Z2067 100),(R u100 Z2067 100)⟩⟩,⟨⟨(R u65 Z431 65),(R u100 (R u84 Z2708 84) 100),(R (R Z5783 u117 117) u120 120),(R u65 Z431 65)⟩,⟨(R u93 Z1054 93),(R u126 Z3306 126),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z4771 u12 12) u76 76),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2177 108),(R Z5308 u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u126 Z2380 126),(R Z5413 u117 117),(R u65 Z27 65)⟩,⟨Z632,(R u54 Z2891 54),(R Z5858 u117 117),Z632⟩,⟨(R u121 Z1270 121),Z3762,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1757,(R (R (R Z4864 u12 12) u76 76) u117 117),Z1757,Z1757⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z2480 u44 44) u46 46) u64 64),Z5602,(R u71 (R u65 Z233 65) 71)⟩,⟨Z758,(R u57 Z3020 57),Z758,Z758⟩,⟨(R u84 Z1422 84),Z3886,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z1921 u117 117),(R Z5008 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩⟩,⟨⟨(R u71 Z329 71),(R Z2612 u118 118),(R Z5740 u120 120),(R u71 Z329 71)⟩,⟨(R u84 Z904 84),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z4658 u117 117),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u57 Z2095 57),Z5266,(R u57 Z2095 57),(R u57 Z2095 57)⟩⟩,⟨⟨Z472,(R u62 (R u54 Z2780 54) 62),(R Z5803 u117 117),Z472⟩,⟨(R Z1125 u118 118),Z3452,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u65 Z1692 65),(R (R Z4784 u12 12) u76 76),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2221 108),Z5346,(R u108 Z2221 108),(R u108 Z2221 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z2390 126),(R Z5460 u117 117),(R u65 Z32 65)⟩,⟨(R (R Z678 u30 30) u46 46),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5869 u117 117) u120 120),(R (R Z678 u30 30) u46 46)⟩,⟨(R u121 Z1277 121),Z3858,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1817,(R (R (R Z4885 u12 12) u76 76) u117 117),Z1817,Z1817⟩⟩,⟨⟨Z291,(R u57 Z2512 57),(R Z5639 u117 117),Z291⟩,⟨(R u65 Z843 65),(R u57 Z3031 57),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u84 Z1431 84),(R (R Z4030 u12 12) u76 76),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z1971 u118 118),(R Z5047 u117 117),(R Z1971 u118 118),(R Z1971 u118 118)⟩⟩,⟨⟨(R u71 Z361 71),Z2666,(R Z5748 u117 117),(R u71 Z361 71)⟩,⟨Z908,Z3119,Z908,Z908⟩,⟨(R u126 Z1545 126),(R Z4697 u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2119 121),(R Z5289 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩⟩,⟨⟨Z484,(R u62 (R u54 Z2787 54) 62),Z5821,Z484⟩,⟨(R u71 Z1161 71),Z3616,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1712,(R (R (R Z4796 u12 12) u76 76) u120 120),Z1712,Z1712⟩,⟨(R u108 Z2271 108),(R Z5387 u120 120),(R u108 Z2271 108),(R u108 Z2271 108)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2401,(R Z5477 u117 117),(R u65 Z68 65)⟩,⟨Z695,(R u121 Z2963 121),(R Z7451 u28 28),Z695⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3863,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩⟩,⟨⟨Z296,(R u121 Z2542 121),(R Z5713 u117 117),Z296⟩,⟨Z882,(R u121 Z3048 121),Z882,Z882⟩,⟨(R Z1443 u76 76),(R Z4240 u117 117),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u71 Z2016 71),(R Z5205 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩⟩,⟨⟨(R u65 Z418 65),(R u84 Z2696 84),(R Z5775 u117 117),(R u65 Z418 65)⟩,⟨(R u84 Z1018 84),(R (R Z3232 u61 61) u64 64),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1580 93),(R (R Z4736 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2145,(R Z5300 u120 120),Z2145,Z2145⟩⟩,⟨⟨(R Z490 u76 76),Z2827,(R (R Z5834 u117 117) u127 127),(R Z490 u76 76)⟩,⟨Z1182,Z3708,Z1182,Z1182⟩,⟨Z1746,(R (R Z4832 u12 12) u76 76),Z1746,Z1746⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z5399 u117 117),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2344 u125 125),(R Z5409 u120 120),(R u65 Z22 65)⟩,⟨(R (R Z544 u76 76) u79 79),(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z5848 u117 117),(R (R Z544 u76 76) u79 79)⟩,⟨(R u57 Z1239 57),Z3737,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z1754 100),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z2451 u79 79) u127 127),(R Z5496 u120 120),(R u71 (R u65 Z221 65) 71)⟩,⟨Z703,(R u126 (R u121 Z2998 121) 126),(R Z7766 u28 28),Z703⟩,⟨Z1339,Z3881,Z1339,Z1339⟩,⟨Z1899,(R (R (R Z4901 u12 12) u76 76) u120 120),Z1899,Z1899⟩⟩,⟨⟨(R u71 Z325 71),(R Z2608 u118 118),(R Z5729 u120 120),(R u71 Z325 71)⟩,⟨Z899,(R (R (R Z3092 u44 44) u58 58) u64 64),Z899,Z899⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z4310 u127 127),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2083,Z5262,Z2083,Z2083⟩⟩,⟨⟨Z436,(R u100 (R u84 Z2712 84) 100),(R (R Z5785 u117 117) u127 127),Z436⟩,⟨(R u93 Z1060 93),(R (R Z3315 u120 120) u127 127),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z4775 u12 12) u76 76),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2187,(R (R Z5309 u117 117) u127 127),Z2187,Z2187⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u126 Z2382 126),(R (R Z5414 u117 117) u127 127),(R u65 Z28 65)⟩,⟨(R u93 Z635 93),(R u57 Z2940 57),(R (R Z5859 u117 117) u127 127),(R u93 Z635 93)⟩,⟨(R u121 Z1271 121),Z3763,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1758,(R (R (R Z4865 u12 12) u76 76) u120 120),Z1758,Z1758⟩⟩,⟨⟨Z247,(R u108 Z2486 108),(R Z5613 u117 117),Z247⟩,⟨Z774,(R u57 Z3021 57),Z774,Z774⟩,⟨Z1424,(R (R Z3986 u12 12) u76 76),Z1424,Z1424⟩,⟨(R Z1922 u117 117),(R Z5009 u120 120),(R Z1922 u117 117),(R Z1922 u117 117)⟩⟩,⟨⟨(R u71 Z332 71),Z2623,(R Z5743 u117 117),(R u71 Z332 71)⟩,⟨(R u84 Z905 84),(R u108 Z3107 108),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u126 Z1541 126),(R Z4680 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2112 121),(R Z5273 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩⟩,⟨⟨Z473,(R u62 (R u54 Z2781 54) 62),(R Z5807 u117 117),Z473⟩,⟨(R Z1126 u118 118),Z3545,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u65 Z1698 65),(R (R Z4792 u12 12) u76 76),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2241,(R Z5369 u117 117),Z2241,Z2241⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u126 Z2391 126),(R Z5461 u120 120),(R u65 Z33 65)⟩,⟨Z679,(R u121 Z2955 121),(R (R (R Z5870 u117 117) u120 120) u127 127),Z679⟩,⟨(R u121 (R u93 Z1279 93) 121),Z3859,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z4889 u12 12) u76 76),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩⟩,⟨⟨Z293,(R u57 Z2518 57),(R Z5640 u120 120),Z293⟩,⟨(R u65 Z849 65),(R u57 Z3033 57),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1433,(R (R (R Z4034 u12 12) u76 76) u117 117),Z1433,Z1433⟩,⟨(R Z1975 u118 118),(R (R Z5051 u117 117) u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩⟩,⟨⟨(R u71 Z362 71),Z2671,(R (R Z5749 u117 117) u127 127),(R u71 Z362 71)⟩,⟨Z910,(R u126 Z3203 126),Z910,Z910⟩,⟨(R u126 Z1546 126),(R Z4699 u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2121 121),(R Z5294 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩⟩,⟨⟨Z485,(R u62 (R u54 Z2789 54) 62),(R Z5828 u117 117),Z485⟩,⟨(R u71 Z1167 71),Z3618,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z1740 100),(R (R Z4804 u12 12) u76 76),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5389 u127 127),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2402,(R Z5478 u120 120),(R u71 (R u65 Z115 65) 71)⟩,⟨Z699,(R (R u121 Z2964 121) u125 125),(R Z7594 u28 28),Z699⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z3864,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R (R Z4895 u12 12) u76 76) u120 120),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩⟩,⟨⟨(R u7 Z317 7),(R u121 Z2547 121),(R Z5714 u120 120),(R u7 Z317 7)⟩,⟨(R u84 Z892 84),(R u121 Z3058 121),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z4244 u120 120),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u71 Z2018 71),(R Z5218 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩⟩,⟨⟨(R u65 Z424 65),(R u100 (R u84 Z2702 84) 100),(R Z5776 u120 120),(R u65 Z424 65)⟩,⟨(R u84 Z1019 84),(R (R Z3233 u61 61) u64 64),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u93 Z1581 93),(R (R Z4745 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5303 u117 117),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩⟩,⟨⟨(R Z492 u76 76),Z2830,(R (R Z5836 u120 120) u127 127),(R Z492 u76 76)⟩,⟨(R Z1205 u20 20),Z3710,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u100 Z1749 100),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5400 u120 120),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2345 u125 125),(R Z5411 u127 127),(R u65 Z23 65)⟩,⟨Z599,(R u54 Z2879 54),(R Z5853 u117 117),Z599⟩,⟨(R u121 Z1265 121),Z3739,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1755,(R (R (R Z4856 u12 12) u76 76) u120 120),Z1755,Z1755⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z2452 u79 79) u127 127),(R Z5499 u117 117),(R u71 (R u65 Z231 65) 71)⟩,⟨Z704,Z3018,Z704,Z704⟩,⟨Z1391,Z3882,Z1391,Z1391⟩,⟨Z1902,(R Z4934 u120 120),Z1902,Z1902⟩⟩,⟨⟨(R u71 Z326 71),Z2610,(R Z5734 u117 117),(R u71 Z326 71)⟩,⟨(R u84 Z901 84),(R (R (R Z3093 u28 28) u58 58) u64 64),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z4634 u117 117),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u57 Z2086 57),(R Z5264 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩⟩,⟨⟨Z440,(R u62 (R u54 Z2774 54) 62),(R (R Z5787 u120 120) u127 127),Z440⟩,⟨(R Z1072 u117 117),Z3337,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1642,(R (R (R Z4780 u12 12) u76 76) u117 117),Z1642,Z1642⟩,⟨Z2204,(R Z5310 u120 120),Z2204,Z2204⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 Z2384 126),(R Z5415 u120 120),(R u65 Z29 65)⟩,⟨(R u93 Z644 93),(R u57 Z2941 57),(R Z5860 u120 120),(R u93 Z644 93)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z3833,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u100 Z1794 100),(R (R Z4870 u12 12) u76 76),(R u100 Z1794 100),(R u100 Z1794 100)⟩⟩,⟨⟨Z287,(R u108 Z2499 108),(R Z5621 u117 117),Z287⟩,⟨(R (R Z807 u76 76) u79 79),(R u57 Z3022 57),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u84 Z1425 84),(R (R Z3990 u12 12) u76 76),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z1923 u117 117),(R Z5043 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z2661,(R Z5744 u120 120),(R (R u71 Z333 71) u79 79)⟩,⟨(R u84 Z906 84),(R u108 Z3114 108),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u126 Z1542 126),(R Z4684 u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2115 121),(R Z5274 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩⟩,⟨⟨Z476,(R u62 (R u54 Z2783 54) 62),(R (R Z5811 u117 117) u120 120),Z476⟩,⟨(R Z1127 u118 118),Z3564,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u65 Z1703 65),(R (R Z4793 u12 12) u76 76),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2269 108),(R Z5370 u120 120),(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 Z2393 126),(R Z5469 u117 117),(R u65 Z34 65)⟩,⟨Z683,(R u121 Z2961 121),(R Z7135 u28 28),Z683⟩,⟨(R u121 (R u93 Z1280 93) 121),Z3860,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩⟩,⟨⟨Z294,(R u121 Z2535 121),(R Z5643 u117 117),Z294⟩,⟨(R u65 Z856 65),(R u121 Z3046 121),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u84 Z1435 84),(R (R (R Z4038 u12 12) u76 76) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z1976 u118 118),Z5197,(R Z1976 u118 118),(R Z1976 u118 118)⟩⟩,⟨⟨(R u71 Z364 71),Z2677,(R Z5750 u120 120),(R u71 Z364 71)⟩,⟨(R u84 Z952 84),(R u126 Z3209 126),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1553,(R (R Z4712 u117 117) u120 120),Z1553,Z1553⟩,⟨(R u121 Z2125 121),(R Z5295 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩⟩,⟨⟨Z486,(R u62 (R u54 Z2790 54) 62),(R Z5829 u120 120),Z486⟩,⟨(R u71 Z1169 71),Z3619,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z1741 100),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5390,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2404,(R Z5484 u117 117),(R u71 (R u65 Z125 65) 71)⟩,⟨Z700,(R u126 (R u121 Z2992 121) 126),(R Z7738 u28 28),Z700⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z3866,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u100 Z1867 100),(R (R (R (R Z4898 u12 12) u76 76) u117 117) u120 120),(R u100 Z1867 100),(R u100 Z1867 100)⟩⟩,⟨⟨(R u71 Z318 71),(R u54 Z2561 54),Z5719,(R u71 Z318 71)⟩,⟨(R u84 Z894 84),(R u121 Z3059 121),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R u93 Z1496 93) u125 125),Z4286,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u71 Z2022 71),(R Z5219 u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩⟩,⟨⟨(R u65 Z427 65),(R u100 Z2706 100),(R Z5779 u117 117),(R u65 Z427 65)⟩,⟨(R u84 Z1020 84),(R (R Z3234 u61 61) u64 64),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R (R Z4747 u12 12) u76 76) u117 117),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5304 u120 120),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z2836,(R Z5839 u117 117),(R (R Z540 u76 76) u79 79)⟩,⟨(R u84 Z1219 84),Z3713,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u100 Z1750 100),(R (R (R Z4835 u12 12) u76 76) u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5404 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10572 ok10572)
