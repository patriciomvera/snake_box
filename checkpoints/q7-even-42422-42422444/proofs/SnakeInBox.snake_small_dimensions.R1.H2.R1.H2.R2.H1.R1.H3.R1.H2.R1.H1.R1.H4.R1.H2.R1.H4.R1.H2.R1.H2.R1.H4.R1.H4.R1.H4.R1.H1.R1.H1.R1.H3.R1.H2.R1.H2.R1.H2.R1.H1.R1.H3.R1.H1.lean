import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s35051 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342661) (lf 7305703376888051138596) (lf 90117)) (node (lf 15369281669) (lf 1144013269854748696) (lf 15369281669) (lf 15369281669)) (node (lf 106115557171377) (lf 1008908577555513402) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047258181) (lf 891800696276959240) (lf 7047258181) (lf 7047258181))) (node (node (lf 9740205143286557491204) (lf 3359103) (lf 999913478834339920) (lf 9740205143286557491204)) (node (lf 97318390292645) (lf 12080021532) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874309) (lf 9150593979034708475980) (lf 57729796874309) (lf 57729796874309)) (node (lf 130857051963562) (lf 738678309214519308) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 14027071633) (lf 1138716) (lf 14027071633) (lf 14027071633)) (node (lf 1387137825643986964) (lf 100067101294636) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1712209) (lf 1103496267310956556) (lf 1712209) (lf 1712209)) (node (lf 2105565) (lf 828753600833699860) (lf 2105565) (lf 2105565))) (node (node (lf 981886983751221386) (lf 981896874993221643) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911276699) (lf 9150593965840568942644) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853197) (lf 1103490773510832196) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 8560181045397803286550) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597573) (lf 3375445) (lf 882806693175001126) (lf 1597573)) (node (lf 15503581351) (lf 1008911876090232856) (lf 15503581351) (lf 15503581351)) (node (lf 5570617411) (lf 9372062984415078187066) (lf 5570617411) (lf 5570617411)) (node (lf 57731273252903) (lf 882806691161735176) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000834017446539126980612) (lf 98965106622488) (lf 8191291225207982391364) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 1008908577555300380) (lf 7449485359) (lf 7449485359)) (node (lf 14698504387) (lf 15435874388) (lf 14698504387) (lf 14698504387)) (node (lf 140203773452463) (lf 6494019602851450667020) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161207443) (lf 11543863340) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 8412697176895033917484) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159329734800) (lf 134702523662358) (lf 123159329734800) (lf 123159329734800)) (node (lf 1153061708850118878) (lf 891813891221798932) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 10805829787) (lf 1117012562409111563) (lf 10805829787) (lf 10805829787)) (node (lf 35738356244535) (lf 9371783759039157452854) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195679) (lf 1103512766159634536) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391773) (lf 891813891624452122) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 891813892698193962) (lf 1409392645)) (node (lf 12416491657) (lf 126450682986520) (lf 12416491657) (lf 12416491657)) (node (lf 55530505183301) (lf 9371927879724791709760) (lf 55530505183301) (lf 55530505183301)) (node (lf 127008828350631) (lf 7674737322161552801800) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647215) (lf 123154362794008) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 139646433034268) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 136354475212896) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 8560172032700990390284) (lf 1859763) (lf 1859763))) (node (node (lf 98966046916740) (lf 1116991672963498036) (lf 98966046916740) (lf 98966046916740)) (node (lf 135802505322663) (lf 8043618184630142189620) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728663) (lf 134702523777060) (lf 1728663) (lf 1728663)) (node (lf 3252619) (lf 8560199058696801173524) (lf 3252619) (lf 3252619))) (node (node (lf 1008911880453079184) (lf 16643981323) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691372719) (lf 1008906378532257846) (lf 106115691372719) (lf 106115691372719)) (node (lf 23623114846) (lf 7010429355525432049672) (lf 23623114846) (lf 23623114846)) (node (lf 3244331) (lf 855780696961564720) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 891817192172601406) (lf 7231862348606289805445)) (node (lf 10994520702000933650442) (lf 819749693805658140) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 56630151028807) (lf 1144034160575987784) (lf 56630151028807) (lf 56630151028807)) (node (lf 1621361843598311524) (lf 7010429357724455305228) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 7600842271574581133446) (lf 100059182235659) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3557187619) (lf 1144037459110920220) (lf 3557187619) (lf 3557187619)) (node (lf 5302214727) (lf 1103486371437723656) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 765699907515662356) (lf 16712130743) (lf 16712130743))) (node (node (lf 13745439023113) (lf 12483387450) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622837) (lf 8412634130898297126964) (lf 16711622837) (lf 16711622837)) (node (lf 52232909905947) (lf 1103509463463952426) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178765) (lf 6272631657866327261206) (lf 3178765) (lf 3178765))) (node (node (lf 8338730055520019054755) (lf 139646432673816) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9371810785588483047582) (lf 864793387868880954) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6913040483) (lf 8191029983444245594120) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 999906880153960516) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286727) (lf 3260743) (lf 1044936279626416164) (lf 286727)) (node (lf 8412526040113556504708) (lf 12214255640) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197695649) (lf 8265123232001670463546) (lf 141300197695649) (lf 141300197695649)) (node (lf 13134550210374361710628) (lf 1044923083607834632) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 106507) (lf 3539327) (lf 1071984267011932264) (lf 106507)) (node (lf 97318390243469) (lf 864791188308672540) (lf 97318390243469) (lf 97318390243469)) (node (lf 12101532530700077023300) (lf 136353133035596) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1957999) (lf 882793497290637324) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 810742494416699403) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 9371783753541599313964) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750363153) (lf 1103472078591655956) (lf 53331750363153) (lf 53331750363153)) (node (lf 1810621) (lf 6494019607249497178132) (lf 1810621) (lf 1810621))) (node (node (lf 1279038238836817932) (lf 125351037141003) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 855787295844221082) (lf 126455917625396) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690034767) (lf 1103512763743715396) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326231) (lf 101165808435226) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204363) (lf 3490133) (lf 999900283486847014) (lf 1204363)) (node (lf 12416508069) (lf 1144019866924613656) (lf 12416508069) (lf 12416508069)) (node (lf 14161584323) (lf 1144019866924679232) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 999900281473581064) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112711552835717) (lf 102258473893899) (lf 8560226109981379395658) (lf 112711552835717)) (node (lf 7449468967) (lf 1144016568389681180) (lf 7449468967) (lf 7449468967)) (node (lf 5436448843) (lf 8412724223781565628506) (lf 5436448843) (lf 5436448843)) (node (lf 811091) (lf 828759097855049740) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 864790088797028363) (lf 1220629) (lf 1220629)) (node (lf 65425170161687) (lf 9150611975841031946284) (lf 65425170161687) (lf 65425170161687)) (node (lf 1794259) (lf 1103509462121775126) (lf 1794259) (lf 1794259)) (node (lf 1148553160883421374) (lf 1071957876316946452) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10671579287) (lf 1117015861950873696) (lf 10671579287) (lf 10671579287)) (node (lf 35738356211759) (lf 8265006136212335362102) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202833862863) (lf 720652915320127496) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178789) (lf 8560172040397571784730) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 7231979454286396899370) (lf 4630683653)) (node (lf 15637881009) (lf 1026940568519524376) (lf 15637881009) (lf 15637881009)) (node (lf 97926681079912863791333380) (lf 126456722931776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805189808295) (lf 8560199052099731406856) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302673) (lf 1105944) (lf 1302673) (lf 1302673)) (node (lf 1369129474381430800) (lf 123151745450012) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 121510062301325) (lf 139653278580836) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007269) (lf 6272568606372032331796) (lf 2007269) (lf 2007269))) (node (node (lf 12080816260) (lf 100061195714571) (lf 12080816260) (lf 12080816260)) (node (lf 9076653869361651925142) (lf 9371783757939645825076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023623) (lf 1103503965503078436) (lf 2023623) (lf 2023623)) (node (lf 3326211) (lf 720660612841160726) (lf 3326211) (lf 3326211))) (node (node (lf 2617548835) (lf 94560953008152) (lf 2617548835) (lf 2617548835)) (node (lf 140200686117023) (lf 8412697182392592056374) (lf 140200686117023) (lf 140200686117023)) (node (lf 17248821471) (lf 7674512142180183867400) (lf 17248821471) (lf 17248821471)) (node (lf 3211569) (lf 1044931881311469616) (lf 3211569) (lf 3211569)))) (node (node (node (lf 319495) (lf 3506547) (lf 891820490707484740) (lf 319495)) (node (lf 12550791339) (lf 1008900880973791260) (lf 12550791339) (lf 12550791339)) (node (lf 12027736546106405347334) (lf 1035953265466703944) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15638257893) (lf 7674512144379207122956) (lf 15638257893) (lf 15638257893))) (node (node (lf 5435957261) (lf 105557411463179) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 1144039658134208540) (lf 12550840499) (lf 12550840499)) (node (lf 7449731143) (lf 1103496267042521096) (lf 7449731143) (lf 7449731143)) (node (lf 2023655) (lf 882793497827508244) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 105558753935371) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 1008905279020630068) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224209946) (lf 1103496269726875696) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293453) (lf 7305658333195195957270) (lf 3293453) (lf 3293453))) (node (node (lf 10773132750418740527108) (lf 1144008871808172056) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 175926223028272) (lf 8412580091001303466042) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876195) (lf 828747002958528520) (lf 1876195) (lf 1876195)) (node (lf 3522875) (lf 1044943975939375174) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 8560172045895129923620) (lf 286739)) (node (lf 10846928735012479320070) (lf 981886979388424216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 9445602264933595545760) (lf 123157785346106) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1099005867797004484) (lf 828753600028393480) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1155211) (lf 123154362793995) (lf 7674737351848366751806) (lf 1155211)) (node (lf 792728653582860428) (lf 1008906378532012060) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12175256455500821782538) (lf 14630469716) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 13503584176538181550126) (lf 999887087602483212) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3422740499) (lf 918828891312324652) (lf 3422740499) (lf 3422740499)) (node (lf 103916265447589) (lf 9371810775139363586092) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396644407632502259728) (lf 134702523645972) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1720444884563640414) (lf 7674611227969055965204) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 156132597465100) (lf 1138772) (lf 156132597465100) (lf 156132597465100)) (node (lf 12953559227) (lf 7084387493895012302902) (lf 12953559227) (lf 12953559227)) (node (lf 69825364451407) (lf 1103509465343000646) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522841) (lf 936836693758705690) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597587) (lf 3440987) (lf 7305766428382346068006) (lf 1597587)) (node (lf 11879637129) (lf 589848) (lf 11879637129) (lf 11879637129)) (node (lf 15235342531) (lf 1008911876090396736) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643271) (lf 7305766411889671651336) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 918828891648401546) (lf 112159246352408) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819243183) (lf 1008911876090232860) (lf 12819243183) (lf 12819243183)) (node (lf 44535388872717) (lf 9371972930014716657754) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023669) (lf 882806691430170636) (lf 2023669) (lf 2023669))) (node (node (lf 29138736029701) (lf 98965106884660) (lf 29138736029701) (lf 29138736029701)) (node (lf 101717107957927) (lf 6863008549512073887796) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569875) (lf 16443179168) (lf 14698569875) (lf 14698569875)) (node (lf 17249018081) (lf 8560145015501272629268) (lf 17249018081) (lf 17249018081))) (node (node (lf 14966579351) (lf 15301959780) (lf 14966579351) (lf 14966579351)) (node (lf 69823350956063) (lf 981884780365283382) (lf 69823350956063) (lf 69823350956063)) (node (lf 14967070879) (lf 828739306377019400) (lf 14967070879) (lf 14967070879)) (node (lf 3162407) (lf 936838893184614436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3228009) (lf 891813893100847152) (lf 11074084997)) (node (lf 1044936280432230564) (lf 15301640216) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 125358017388738) (lf 13690830920) (lf 125358017388738) (lf 125358017388738)) (node (lf 9076843046387410583718) (lf 5534689831825006821388) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1433739) (lf 136348770959384) (lf 1433739) (lf 1433739)) (node (lf 12953460909) (lf 136347495596060) (lf 12953460909) (lf 12953460909)) (node (lf 990906280989769868) (lf 1103458883646619656) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8121147495) (lf 7674521155976508391444) (lf 8121147495) (lf 8121147495))) (node (node (lf 84022336846697872777953286) (lf 1008906378532012043) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115288719541) (lf 8265006135112823734324) (lf 106115288719541) (lf 106115288719541)) (node (lf 14161600663) (lf 134702523793446) (lf 14161600663) (lf 14161600663)) (node (lf 3547567) (lf 792721505414152214) (lf 3547567) (lf 3547567))) (node (node (lf 6644097059) (lf 4832067608) (lf 6644097059) (lf 6644097059)) (node (lf 140200551866543) (lf 8486529194683838267446) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101304993) (lf 720658412878348296) (lf 15101304993) (lf 15101304993)) (node (lf 3391797) (lf 114361558630480) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1368199) (lf 3424633) (lf 1044942878038360132) (lf 1368199)) (node (lf 26941055131685) (lf 1144008871808172060) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503843527) (lf 16643981384) (lf 15503843527) (lf 15503843527)) (node (lf 16040878283) (lf 720658413146783756) (lf 16040878283) (lf 16040878283))) (node (node (lf 9731940489) (lf 5637373963) (lf 9731940489) (lf 9731940489)) (node (lf 12282388643) (lf 17046683676) (lf 12282388643) (lf 12282388643)) (node (lf 14966989007) (lf 1103463281961631756) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161192) (lf 1044923084413141012) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 85231410240267290920763402) (lf 9060384840) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414162721943142426) (lf 1116991671688134708) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245001371) (lf 134703329247300) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 7674638250666331865110) (lf 3244303) (lf 3244303))) (node (node (lf 12148056227) (lf 98960878764056) (lf 12148056227) (lf 12148056227)) (node (lf 106115691421881) (lf 981886979388538938) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007363) (lf 7674539163777948139528) (lf 15504007363) (lf 15504007363)) (node (lf 3375425) (lf 828753601907441700) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 828755801064947750) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 1144016568389681176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1597507) (lf 9371972912422530613306) (lf 1597507) (lf 1597507)) (node (lf 1099005867796758692) (lf 6494019600652427411464) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1155085) (lf 1879244811) (lf 7674737355146901635140) (lf 1155085)) (node (lf 1433647) (lf 1144014369366392860) (lf 1433647) (lf 1433647)) (node (lf 120410282221763) (lf 1144037459110920276) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911023) (lf 7305649320498383061004) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 981879286095626284) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 9150503889449974857772) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008921229322190992) (lf 1103509461987557396) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140204310388959) (lf 7674638249566820237332) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6375596059) (lf 1008926169741606923) (lf 6375596059) (lf 6375596059)) (node (lf 12953559213) (lf 8264979114614571089974) (lf 12953559213) (lf 12953559213)) (node (lf 12913288357932668928030) (lf 1103512764146368586) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3277083) (lf 828753601236353050) (lf 3277083) (lf 3277083)))) (node (node (node (lf 872488965) (lf 3211615) (lf 8560181054193896308774) (lf 872488965)) (node (lf 15637733513) (lf 1117004865827602456) (lf 15637733513) (lf 15637733513)) (node (lf 1613893) (lf 8265123235300205346880) (lf 1613893) (lf 1613893)) (node (lf 135805324288199) (lf 7453367386077380771848) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 253963) (lf 9328820248) (lf 253963) (lf 253963)) (node (lf 16040452267) (lf 1144019866924613660) (lf 16040452267) (lf 16040452267)) (node (lf 114912724082885) (lf 9372063002007264231514) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023651) (lf 1044936278015803404) (lf 2023651) (lf 2023651))) (node (node (lf 46732801187861) (lf 12080021511) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 100067638165556) (lf 101717107859607) (lf 101717107859607)) (node (lf 1531270608053633044) (lf 134705744969832) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162371) (lf 7674737328758622568468) (lf 3162371) (lf 3162371))) (node (node (lf 123708011454609) (lf 15435874315) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691405495) (lf 918834385179476022) (lf 106115691405495) (lf 106115691405495)) (node (lf 17114587295) (lf 6051198663690790535176) (lf 17114587295) (lf 17114587295)) (node (lf 3309863) (lf 891803996422455334) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3244399) (lf 8560145030894435418160) (lf 13221601413)) (node (lf 1044936280432214152) (lf 16643981336) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1026932878448541828) (lf 1008926169741606984) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500755045) (lf 6124985642184786214924) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695879) (lf 98959536390151) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 1117012562409111580) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436465227) (lf 1103472077786349576) (lf 5436465227) (lf 5436465227)) (node (lf 7986798647) (lf 828747003763834900) (lf 7986798647) (lf 7986798647))) (node (node (lf 100615985488019) (lf 102260219002891) (lf 100615985488019) (lf 100615985488019)) (node (lf 136902151184567) (lf 9150449850652492824628) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108007568218308758) (lf 1103509463195516966) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3227913) (lf 891800697216483350) (lf 3227913) (lf 3227913))) (node (node (lf 15235063971) (lf 123151744991256) (lf 15235063971) (lf 15235063971)) (node (lf 7084410014100092207262) (lf 9371981917422762115126) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 17248821409) (lf 828744803935240200) (lf 17248821409) (lf 17248821409)) (node (lf 3359031) (lf 891817190561988670) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 1044943977549987910) (lf 40133852274697)) (node (lf 26941055082509) (lf 981883680853491740) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 119860458373196) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973761226) (lf 7305586270103599759372) (lf 15973761226) (lf 15973761226))) (node (node (lf 10805715081) (lf 125351036682251) (lf 10805715081) (lf 10805715081)) (node (lf 6863008549520194945170) (lf 9371756731943835041836) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16040714443) (lf 1103475376589717516) (lf 16040714443) (lf 16040714443)) (node (lf 17249018041) (lf 7305649324896429572116) (lf 17249018041) (lf 17249018041))) (node (node (lf 120409073868947) (lf 1105992) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399648939) (lf 119858847760436) (lf 103916399648939) (lf 103916399648939)) (node (lf 999920078253801626) (lf 134705745166440) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178773) (lf 7305766419586253045782) (lf 3178773) (lf 3178773))) (node (node (lf 11611185285) (lf 1026919677798285336) (lf 11611185285) (lf 11611185285)) (node (lf 106115691389089) (lf 1144016568389795898) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 792721504474628104) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 7305676355290286866468) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 8560081973902582349860) (lf 155653)) (node (lf 99517413499013) (lf 837769590141796376) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557171361) (lf 12482936890) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047258149) (lf 909815094786473992) (lf 7047258149) (lf 7047258149))) (node (node (lf 9740205143287027277830) (lf 3383707) (lf 1044949475108126800) (lf 9740205143287027277830)) (node (lf 97318390292621) (lf 1116991671687872540) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120437257) (lf 125358016593996) (lf 44535120437257) (lf 44535120437257)) (node (lf 827469) (lf 765699906978791436) (lf 827469) (lf 827469))) (node (node (lf 14027202705) (lf 136348770959388) (lf 14027202705) (lf 14027202705)) (node (lf 169328347742228) (lf 9371765739143089799212) (lf 169328347742228) (lf 169328347742228)) (node (lf 44535523156041) (lf 1103509461450686476) (lf 44535523156041) (lf 44535523156041)) (node (lf 2105533) (lf 7305658332095684329492) (lf 2105533) (lf 2105533))) (node (node (lf 8043618172539877081226) (lf 13690830859) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911211163) (lf 9371954894725486215220) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 1103496271069052996) (lf 15101305037) (lf 15101305037)) (node (lf 3227927) (lf 738678310154043418) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204359) (lf 3391829) (lf 891813892429758502) (lf 1204359)) (node (lf 15503646887) (lf 1026926274868150296) (lf 15503646887) (lf 15503646887)) (node (lf 6644359235) (lf 981890277923422272) (lf 6644359235) (lf 6644359235)) (node (lf 56631493189671) (lf 891813890416492552) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 95117487743109) (lf 98965375057944) (lf 8560226106682844512324) (lf 95117487743109)) (node (lf 3154468903) (lf 1026922976333217820) (lf 3154468903) (lf 3154468903)) (node (lf 8043708269824413548682) (lf 16643981396) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1144045712428351662) (lf 828755799320117260) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12013756563) (lf 1116987274916986924) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 119858310889516) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 1103489670912180246) (lf 1728595) (lf 1728595)) (node (lf 1153061708850118846) (lf 909828289731313684) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10805829783) (lf 1117012563684425818) (lf 10805829783) (lf 10805829783)) (node (lf 35738356244527) (lf 864791188845625398) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321423) (lf 5460866824533992112136) (lf 15101321423) (lf 15101321423)) (node (lf 3440925) (lf 936849887898239002) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 936849888971980842) (lf 2483134469)) (node (lf 15637880997) (lf 688152) (lf 15637880997) (lf 15637880997)) (node (lf 55531042054213) (lf 123158187999296) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941383) (lf 8191246156226359771144) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81605370723245044590002182) (lf 123151744958475) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 13690830876) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121509793849485) (lf 139653010145376) (lf 121509793849485) (lf 121509793849485)) (node (lf 1728691) (lf 8560226075896518934540) (lf 1728691) (lf 1728691))) (node (node (lf 10000416900) (lf 1144013269854748683) (lf 10000416900) (lf 10000416900)) (node (lf 135802505322647) (lf 8264979113515059462196) (lf 135802505322647) (lf 135802505322647)) (node (lf 1827015) (lf 1103489671851704356) (lf 1827015) (lf 1827015)) (node (lf 3260675) (lf 8191291198819703324692) (lf 3260675) (lf 3260675))) (node (node (lf 1008911880453079184) (lf 16644137080) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691372703) (lf 12214501430) (lf 106115691372703) (lf 106115691372703)) (node (lf 23623114832) (lf 7231790284410349322248) (lf 23623114832) (lf 23623114832)) (node (lf 3260715) (lf 882802294725836848) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1105927) (lf 3482023) (lf 936853188446388286) (lf 1105927)) (node (lf 11745468587) (lf 837764092583575580) (lf 11745468587) (lf 11745468587)) (node (lf 12027628456416746422278) (lf 1026943867054456904) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1621353597059760200) (lf 7231790286609372577804) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1187857) (lf 100064886702108) (lf 1187857) (lf 1187857)) (node (lf 3557187603) (lf 1035953265466703900) (lf 3557187603) (lf 3557187603)) (node (lf 6375989323) (lf 1103489669972656136) (lf 6375989323) (lf 6375989323)) (node (lf 17114783975) (lf 792721505279934484) (lf 17114783975) (lf 17114783975))) (node (node (lf 153933305790484) (lf 1116994970222805003) (lf 153933305790484) (lf 153933305790484)) (node (lf 16711688377) (lf 112162266251316) (lf 16711688377) (lf 16711688377)) (node (lf 52232909840411) (lf 134702523875376) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 6493992586751244533782) (lf 3195149) (lf 3195149))) (node (node (lf 1351717) (lf 810742494416699416) (lf 1351717) (lf 1351717)) (node (lf 9371806279240076607646) (lf 864793388674187322) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6778806339) (lf 8559964864919107715080) (lf 6778806339) (lf 6778806339)) (node (lf 3391803) (lf 1044942876427747396) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 7231979450987862016036) (lf 155659)) (node (lf 1368103) (lf 1144014369366392856) (lf 1368103) (lf 1368103)) (node (lf 141300197630113) (lf 119859250413626) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108474425541) (lf 6272631650169745866760) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 221195) (lf 9059893259) (lf 7305793463174249873470) (lf 221195)) (node (lf 103915728511117) (lf 100060390408220) (lf 103915728511117) (lf 103915728511117)) (node (lf 12101532530700077006856) (lf 139651667968076) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 69826438291503) (lf 891800696545394700) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1812111379) (lf 810742500255236140) (lf 1812111379) (lf 1812111379)) (node (lf 103915996995749) (lf 8043645201829859950636) (lf 103915996995749) (lf 103915996995749)) (node (lf 101553310987325458780586000) (lf 1103473178103300116) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140753864720572) (lf 828755799856988180) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 156132597514260) (lf 126452897726548) (lf 156132597514260) (lf 156132597514260)) (node (lf 855787295844155546) (lf 136351522422836) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825498701915) (lf 1103492972668338246) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408153) (lf 855771900465889306) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335435) (lf 3539285) (lf 1044936279760633894) (lf 1335435)) (node (lf 11208532105) (lf 112155286896664) (lf 11208532105) (lf 11208532105)) (node (lf 15235326147) (lf 8265060184905422045248) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798886) (lf 1044936277747367944) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 774698310208405636) (lf 102263909990424) (lf 8560289163674697580624) (lf 774698310208405636)) (node (lf 7449600047) (lf 105557948629020) (lf 7449600047) (lf 7449600047)) (node (lf 44535388921869) (lf 123159932829786) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 7305703363693911605260) (lf 811059) (lf 811059))) (node (node (lf 29139004465171) (lf 98960878764043) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633159703) (lf 126455380754476) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728707) (lf 134701181567012) (lf 1728707) (lf 1728707)) (node (lf 17249067257) (lf 7231979442191768993812) (lf 17249067257) (lf 17249067257))) (node (node (lf 12819095707) (lf 1144037459715145824) (lf 12819095707) (lf 12819095707)) (node (lf 35738356211743) (lf 8412580088802280210486) (lf 35738356211743) (lf 35738356211743)) (node (lf 140202833862815) (lf 6051162634893771505672) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195173) (lf 8560226083593100328986) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3539297) (lf 8560145027595900534826) (lf 4630814725)) (node (lf 15637815433) (lf 14630469656) (lf 15637815433) (lf 15637815433)) (node (lf 97926681115943860034904068) (lf 136352327729216) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870068535266394310) (lf 8191291192222633558024) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433745) (lf 196619) (lf 1433745) (lf 1433745)) (node (lf 11879702701) (lf 125351037141020) (lf 11879702701) (lf 11879702701)) (node (lf 121509793800333) (lf 136354877866086) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007221) (lf 828744804740546580) (lf 2007221) (lf 2007221))) (node (node (lf 1237015) (lf 981884780365135883) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 864790089333997620) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1630359) (lf 1103509463061299236) (lf 1630359) (lf 1630359)) (node (lf 3350935) (lf 6272586621870053474326) (lf 3350935) (lf 3350935))) (node (node (lf 2885984291) (lf 98959536390168) (lf 2885984291) (lf 2885984291)) (node (lf 105015911309487) (lf 119858981978166) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321377) (lf 8191020976244990836744) (lf 15101321377) (lf 15101321377)) (node (lf 3244337) (lf 104465953980478) (lf 3244337) (lf 3244337)))) (node (node (node (lf 581639) (lf 3252619) (lf 909834889216999492) (lf 581639)) (node (lf 12550758563) (lf 1026915279751708700) (lf 12550758563) (lf 12550758563)) (node (lf 12027736546106338197510) (lf 15301640264) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016103) (lf 8191020978444014092300) (lf 16712016103) (lf 16712016103))) (node (node (lf 3288473609) (lf 4832067595) (lf 3288473609) (lf 3288473609)) (node (lf 12148170915) (lf 15435874332) (lf 12148170915) (lf 12148170915)) (node (lf 7449862223) (lf 1103503963624030216) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 891800697082265620) (lf 16577781943) (lf 16577781943))) (node (node (lf 32437673631771) (lf 981890277923356683) (lf 32437673631771) (lf 32437673631771)) (node (lf 1414164371814629418) (lf 1026919677798547508) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558295504352788506) (lf 1103509463866605616) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326221) (lf 6494019608349008805910) (lf 3326221) (lf 3326221))) (node (node (lf 10773348923200854310916) (lf 819754091852234776) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 21475369022) (lf 105565599039546) (lf 21475369022) (lf 21475369022)) (node (lf 15369789635) (lf 7231817306008113594376) (lf 15369789635) (lf 15369789635)) (node (lf 3244351) (lf 936859783905542218) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548883) (lf 3195211) (lf 7674737337554715590692) (lf 548883)) (node (lf 10847144907794593103878) (lf 1008908577555300376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9445602264933595480224) (lf 9150593969139103825978) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1099005867797004452) (lf 7231871349203642138632) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1269899) (lf 126452897726475) (lf 8560181067388035842110) (lf 1269899)) (node (lf 846773498580123788) (lf 1026920777309929500) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12175256455500754599946) (lf 1117012562409111636) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13503584176538181550126) (lf 1044923083876270092) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5570224147) (lf 94567060373548) (lf 5570224147) (lf 5570224147)) (node (lf 103916265447573) (lf 11543314476) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085573325) (lf 1103489670777962516) (lf 123709085573325) (lf 123709085573325)) (node (lf 1720444884563640382) (lf 828759098391920660) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1302559) (lf 136347495596043) (lf 1302559) (lf 1302559)) (node (lf 12685107381) (lf 837769591081353270) (lf 12685107381) (lf 12685107381)) (node (lf 12913153249393756454942) (lf 1103512763877933126) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162395) (lf 1044923084815794202) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597603) (lf 3490139) (lf 8560145025396877279270) (lf 1597603)) (node (lf 15637815463) (lf 112155823800344) (lf 15637815463) (lf 15637815463)) (node (lf 14161633475) (lf 12885590080) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643239) (lf 7674701293364533772296) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 918828891447050372) (lf 112155286503435) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040468655) (lf 1026926274868150300) (lf 16040468655) (lf 16040468655)) (node (lf 5436448781) (lf 126458467762266) (lf 5436448781) (lf 5436448781)) (node (lf 2007267) (lf 891813890684928012) (lf 2007267) (lf 2007267))) (node (node (lf 46730922074117) (lf 98961684070411) (lf 46730922074117) (lf 46730922074117)) (node (lf 105015777091751) (lf 7084369478396991160372) (lf 105015777091751) (lf 105015777091751)) (node (lf 46734814781461) (lf 134703329050692) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018049) (lf 7305793440084505690132) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966841503) (lf 1117018061242564708) (lf 14966841503) (lf 14966841503)) (node (lf 69823216705591) (lf 1026920777310076982) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612367) (lf 5534689829625983565832) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211559) (lf 1044925284241702948) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3309929) (lf 936849889374634032) (lf 13221568645)) (node (lf 1044931881714614408) (lf 1117018059967332376) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 112163408068740) (lf 1117004865827602504) (lf 112163408068740) (lf 112163408068740)) (node (lf 9076870068535266164902) (lf 5682263784414951669772) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695883) (lf 139647037456408) (lf 1695883) (lf 1695883)) (node (lf 11879686289) (lf 139646433132572) (lf 11879686289) (lf 11879686289)) (node (lf 990904631520952460) (lf 1103463281693196296) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121147447) (lf 6051225691885624573972) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256524826167014998022) (lf 12214255627) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12416639157) (lf 8412580087702768582708) (lf 12416639157) (lf 12416639157)) (node (lf 14966907031) (lf 1103489671985922086) (lf 14966907031) (lf 14966907031)) (node (lf 3383707) (lf 101165808402454) (lf 3383707) (lf 3383707))) (node (node (lf 11208532131) (lf 112155286536216) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866527) (lf 125356540198966) (lf 140200551866527) (lf 140200551866527)) (node (lf 123709890896033) (lf 6051207670890045292552) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424565) (lf 122058140024926) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1630343) (lf 3449251) (lf 909835988728627270) (lf 1630343)) (node (lf 26941055131661) (lf 819754091852234780) (lf 26941055131661) (lf 26941055131661)) (node (lf 1035941177349128326) (lf 17046683720) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040878251) (lf 6051207673089068548108) (lf 16040878251) (lf 16040878251))) (node (node (lf 10805715085) (lf 9328820252) (lf 10805715085) (lf 10805715085)) (node (lf 12282388627) (lf 810742496564248620) (lf 12282388627) (lf 12282388627)) (node (lf 16040730831) (lf 1103464381473275916) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161192) (lf 6272631656766815633428) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 85232590831888008332066826) (lf 119855827861576) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11584834533905444192282) (lf 1144013269855010868) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 120410684874907) (lf 134703463465030) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 882806692101259286) (lf 3260687) (lf 3260687))) (node (node (lf 15369281699) (lf 918833285130780696) (lf 15369281699) (lf 15369281699)) (node (lf 106115691421873) (lf 1026922976333332538) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007331) (lf 8559982879317617229832) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 7305658340891777351716) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 828759099599880230) (lf 1138821)) (node (lf 11745419427) (lf 105557948629016) (lf 11745419427) (lf 11745419427)) (node (lf 4765294659) (lf 126456320278586) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 828759097586614280) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 9328361496) (lf 8560181070686570725444) (lf 42334217805837)) (node (lf 3288719403) (lf 864793387331960860) (lf 3288719403) (lf 3288719403)) (node (lf 13758980291) (lf 15301640276) (lf 13758980291) (lf 13758980291)) (node (lf 17114718415) (lf 8560027917512914272268) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161191059) (lf 1026915282100977708) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 981879282807242796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 114912791199888) (lf 134700913049622) (lf 114912791199888) (lf 114912791199888)) (node (lf 140204310388927) (lf 8560081965106489327636) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 4228112407) (lf 1026940568519524363) (lf 4228112407) (lf 4228112407)) (node (lf 12685058221) (lf 8412553067204515938358) (lf 12685058221) (lf 12685058221)) (node (lf 12913288357382577569822) (lf 1103509466014089296) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3293467) (lf 6494019610548032061466) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409359877) (lf 3277151) (lf 828759099868315690) (lf 1409359877)) (node (lf 12416589989) (lf 119852807913496) (lf 12416589989) (lf 12416589989)) (node (lf 42336097181763) (lf 8412697187890150195264) (lf 42336097181763) (lf 42336097181763)) (node (lf 128108608413863) (lf 7674728314962298044424) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 385035) (lf 119852807421959) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 123151745351708) (lf 12819226791) (lf 12819226791)) (node (lf 121510062301387) (lf 125359358771296) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023635) (lf 7231979437793722482700) (lf 2023635) (lf 2023635))) (node (node (lf 46732801122309) (lf 12080021515) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802102669479) (lf 9371765743541136310324) (lf 135802102669479) (lf 135802102669479)) (node (lf 186922681532436) (lf 1103473179177041956) (lf 186922681532436) (lf 186922681532436)) (node (lf 3187075) (lf 8191246162823429537812) (lf 3187075) (lf 3187075))) (node (node (lf 105563922088080) (lf 15436177510) (lf 105563922088080) (lf 105563922088080)) (node (lf 106115691405487) (lf 112162400469046) (lf 106115691405487) (lf 106115691405487)) (node (lf 9371954918371161129118) (lf 6124985639985762959368) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326247) (lf 936839992696242214) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3260783) (lf 7674737344151785357360) (lf 11074183301)) (node (lf 1400875) (lf 17046683672) (lf 1400875) (lf 1400875)) (node (lf 125358017388676) (lf 1026940568519524424) (lf 125358017388676) (lf 125358017388676)) (node (lf 57731273498697) (lf 6272559594774731063308) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433759) (lf 98965106622492) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 1026943867054456860) (lf 1466419) (lf 1466419)) (node (lf 5436465223) (lf 1103473177297993736) (lf 5436465223) (lf 5436465223)) (node (lf 17114800375) (lf 8559982885914686996500) (lf 17114800375) (lf 17114800375))) (node (node (lf 12282159251) (lf 981886979388424203) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 9371810779537410097204) (lf 16711622839) (lf 16711622839)) (node (lf 2040033) (lf 1103512761730449446) (lf 2040033) (lf 2040033)) (node (lf 3260681) (lf 936836693490270230) (lf 3260681) (lf 3260681))) (node (node (lf 11476983971) (lf 125351036682264) (lf 11476983971) (lf 11476983971)) (node (lf 9371810785588751548590) (lf 136351656640566) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 141302345375905) (lf 7231799291609604079624) (lf 141302345375905) (lf 141302345375905)) (node (lf 3408183) (lf 1044939577892864062) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9739988966106397196292) (lf 3187075) (lf 1071965575314260038) (lf 9739988966106397196292)) (node (lf 3288703013) (lf 1008905279020367900) (lf 3288703013) (lf 3288703013)) (node (lf 57729796874311) (lf 9150566957436944203852) (lf 57729796874311) (lf 57729796874311)) (node (lf 15973761194) (lf 7674521151578461880332) (lf 15973761194) (lf 15973761194))) (node (node (lf 11879456905) (lf 125353654517788) (lf 11879456905) (lf 11879456905)) (node (lf 1482805) (lf 6863008545114027376684) (lf 1482805) (lf 1482805)) (node (lf 14966972615) (lf 1103478675124649996) (lf 14966972615) (lf 14966972615)) (node (lf 16712016057) (lf 7674584206371291693076) (lf 16712016057) (lf 16712016057))) (node (node (lf 837756402512576650) (lf 1138760) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103916399648923) (lf 9150566944242804670516) (lf 103916399648923) (lf 103916399648923)) (node (lf 990912328639266970) (lf 134706147819630) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195157) (lf 7674728322658879438870) (lf 3195157) (lf 3195157))) (node (node (lf 15369347237) (lf 1035926877187244056) (lf 15369347237) (lf 15369347237)) (node (lf 106115691323553) (lf 112162668904506) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047258211) (lf 101165808287752) (lf 7047258211) (lf 7047258211)) (node (lf 3547567) (lf 8560054952304818077732) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 855785095276511268) (lf 286725)) (node (lf 125906229502117) (lf 864791188308672536) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557105825) (lf 1116994970223018042) (lf 106115557105825) (lf 106115557105825)) (node (lf 57731139018789) (lf 936836692550746120) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9731907717) (lf 3408255) (lf 1071971072872398928) (lf 9731907717)) (node (lf 103915460059301) (lf 1144013269854748700) (lf 103915460059301) (lf 103915460059301)) (node (lf 57729259970569) (lf 9150611993433217990732) (lf 57729259970569) (lf 57729259970569)) (node (lf 827437) (lf 101165808320524) (lf 827437) (lf 827437))) (node (node (lf 7674638256168252833928) (lf 139646432673803) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103916265447603) (lf 7084387488397454164012) (lf 103916265447603) (lf 103916265447603)) (node (lf 53331750412361) (lf 1103512759985618956) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007261) (lf 7674593213570546450452) (lf 2007261) (lf 2007261))) (node (node (lf 15944730714125) (lf 13691347020) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816351084699) (lf 125356405981236) (lf 102816351084699) (lf 102816351084699)) (node (lf 123160135155916) (lf 1103503967650562116) (lf 123160135155916) (lf 123160135155916)) (node (lf 3277079) (lf 765699907918315546) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335431) (lf 3424597) (lf 909828290939273254) (lf 1335431)) (node (lf 8486322024707295297670) (lf 12885426200) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13356277955) (lf 1008911876090298432) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 909828288926007304) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112709673787525) (lf 100064618266648) (lf 8560289157077627813956) (lf 112709673787525)) (node (lf 4228243499) (lf 12482723868) (lf 4228243499) (lf 4228243499)) (node (lf 1679437) (lf 17046683732) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 7305676342096147333132) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 819754097556504628) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 123156845821996) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107603027) (lf 1103490770423824406) (lf 6107603027) (lf 6107603027)) (node (lf 1153061708849987774) (lf 936849887495585812) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 12819112095) (lf 1144034160575987723) (lf 12819112095) (lf 12819112095)) (node (lf 35738356244511) (lf 7527136373262611120182) (lf 35738356244511) (lf 35738356244511)) (node (lf 17114603743) (lf 5534653800828964536328) (lf 17114603743) (lf 17114603743)) (node (lf 3490077) (lf 1044936278955327514) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 999900283755282474) (lf 4630618117)) (node (lf 15637717129) (lf 136347495596056) (lf 15637717129) (lf 15637717129)) (node (lf 55531042086981) (lf 125357211287616) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941351) (lf 8560181037701221892104) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187979) (lf 125353386082328) (lf 1187979) (lf 1187979)) (node (lf 1369129474381430828) (lf 1117004865827602460) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 121510062301381) (lf 126459138850916) (lf 121510062301381) (lf 121510062301381)) (node (lf 1108019663920054450) (lf 5682272796012252938260) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12080816274) (lf 837769595577647158) (lf 12080816274) (lf 12080816274)) (node (lf 7010591510958326464662) (lf 102266661453876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023647) (lf 1103490771363348516) (lf 2023647) (lf 2023647)) (node (lf 3293443) (lf 8560226080294565445652) (lf 3293443) (lf 3293443))) (node (node (lf 123158188531856) (lf 17046683659) (lf 123158188531856) (lf 123158188531856)) (node (lf 140200686117047) (lf 1116992771199762486) (lf 140200686117047) (lf 140200686117047)) (node (lf 123710025212065) (lf 7305577260705321746440) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309867) (lf 891809493980594224) (lf 3309867) (lf 3309867)))) (node (node (node (lf 73735) (lf 3359091) (lf 1044939579503476798) (lf 73735)) (node (lf 11611234467) (lf 864785690750451740) (lf 11611234467) (lf 11611234467)) (node (lf 98531217785703672605851654) (lf 15033172040) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1621361843598311496) (lf 7305577262904345001996) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 1140957193) (lf 102258473926667) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 15301640220) (lf 3959873587) (lf 3959873587)) (node (lf 7449731147) (lf 1103490769484300296) (lf 7449731147) (lf 7449731147)) (node (lf 2089207) (lf 101165808386068) (lf 2089207) (lf 2089207))) (node (node (lf 153933305790472) (lf 1116994971498381370) (lf 153933305790472) (lf 153933305790472)) (node (lf 1116998273120780468) (lf 9150503893848021368884) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1558297154224275530) (lf 1103489672657010736) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244301) (lf 7305649325995941199894) (lf 3244301) (lf 3244301))) (node (node (lf 55528894275619) (lf 94563637493784) (lf 55528894275619) (lf 55528894275619)) (node (lf 1581121) (lf 8043645209526441345082) (lf 1581121) (lf 1581121)) (node (lf 6913024067) (lf 8781325793804024987656) (lf 6913024067) (lf 6913024067)) (node (lf 3440955) (lf 909835987118014534) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286731) (lf 3342663) (lf 7305766427282834440228) (lf 286731)) (node (lf 56628540137507) (lf 864793387331960856) (lf 56628540137507) (lf 56628540137507)) (node (lf 7121298999747529801888) (lf 9150566947541339553850) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 125909316706469) (lf 6493992579054663139336) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 352267) (lf 100064618266635) (lf 7674728344649111994430) (lf 352267)) (node (lf 103915460010125) (lf 100061195714588) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 1008926169741606996) (lf 1663051) (lf 1663051)) (node (lf 1648378493358686254) (lf 909815095054909452) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 5570207763) (lf 819749693805658123) (lf 5570207763) (lf 5570207763)) (node (lf 103915996995733) (lf 105564659515436) (lf 103915996995733) (lf 103915996995733)) (node (lf 12396576851988690042896) (lf 1103475377126588436) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2089087) (lf 7010528441314304147476) (lf 2089087) (lf 2089087))) (node (node (lf 156132597514252) (lf 1106004) (lf 156132597514252) (lf 156132597514252)) (node (lf 846779546229620890) (lf 139650057355316) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690034719) (lf 1103496271203270726) (lf 53332690034719) (lf 53332690034719)) (node (lf 3424537) (lf 882793498230161434) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3359067) (lf 1071957877524906022) (lf 1597579)) (node (lf 15637733541) (lf 5637734424) (lf 15637733541) (lf 15637733541)) (node (lf 13624729795) (lf 112163071557696) (lf 13624729795) (lf 13624729795)) (node (lf 108203214755541699262988326) (lf 1071957875511640072) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 918813498284261508) (lf 105562176487448) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702699) (lf 105558753935388) (lf 11879702699) (lf 11879702699)) (node (lf 5167996997) (lf 125358956118106) (lf 5167996997) (lf 5167996997)) (node (lf 679987) (lf 8560081960708442816524) (lf 679987) (lf 679987))) (node (node (lf 29139004497941) (lf 918833285130780683) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512784544503578662) (lf 136350985551916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728659) (lf 134701315784742) (lf 1728659) (lf 1728659)) (node (lf 17249067233) (lf 7305766418486741418004) (lf 17249067233) (lf 17249067233))) (node (node (lf 14966579355) (lf 15301927012) (lf 14966579355) (lf 14966579355)) (node (lf 69823350956087) (lf 105565330604086) (lf 69823350956087) (lf 69823350956087)) (node (lf 14967070927) (lf 6272523563778688778248) (lf 14967070927) (lf 14967070927)) (node (lf 3227941) (lf 101166076919844) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9463472261) (lf 3457381) (lf 855785096081817648) (lf 9463472261)) (node (lf 15637880969) (lf 1117012562409111576) (lf 15637880969) (lf 15637880969)) (node (lf 125907840311491) (lf 139650862661696) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394278) (lf 8560226073697495678984) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695889) (lf 136348502523928) (lf 1695889) (lf 1695889)) (node (lf 106114751783085) (lf 126450682986524) (lf 106114751783085) (lf 106114751783085)) (node (lf 990906280989769924) (lf 139653412798566) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2023543) (lf 7010438369321756573716) (lf 2023543) (lf 2023543))) (node (node (lf 30238247673875) (lf 981884783653765174) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076653869361651826838) (lf 864790090139303988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023575) (lf 1103512761596231716) (lf 2023575) (lf 2023575)) (node (lf 3449251) (lf 738678309885607958) (lf 3449251) (lf 3449251))) (node (node (lf 2886000675) (lf 102258473926680) (lf 2886000675) (lf 2886000675)) (node (lf 105015911309471) (lf 9371927874227233570870) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025113761) (lf 8559955857719852957704) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309873) (lf 107764488863812) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122439) (lf 3375481) (lf 936856486981271620) (lf 1122439)) (node (lf 6862972516324592599178) (lf 1035922479140667420) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893165251) (lf 1117018059967332424) (lf 13893165251) (lf 13893165251)) (node (lf 16712016101) (lf 8559955859918876213260) (lf 16712016101) (lf 16712016101))) (node (node (lf 5435957257) (lf 112155286536203) (lf 5435957257) (lf 5435957257)) (node (lf 12148170899) (lf 1144040757645852700) (lf 12148170899) (lf 12148170899)) (node (lf 14027448523) (lf 1103509461182251016) (lf 14027448523) (lf 14027448523)) (node (lf 2023607) (lf 936836693356052500) (lf 2023607) (lf 2023607))) (node (node (lf 50031738724379) (lf 12885426183) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629402) (lf 1035926877187506228) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610379350171) (lf 1103512762401538096) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162383) (lf 7674611229068567592982) (lf 3162383) (lf 3162383))) (node (node (lf 10773348927598900822020) (lf 837768490630152216) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 175926223028272) (lf 9150449853951027707962) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 7305604282303086018568) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 1044949473497514064) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548899) (lf 3244363) (lf 8560181053094384680996) (lf 548899)) (node (lf 10847144912192639614982) (lf 12482723864) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9445602264933327044768) (lf 9371954898024021098554) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9003056068993060733092) (lf 7305658325498614562824) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1400971) (lf 1105931) (lf 8560226103384309628990) (lf 1400971)) (node (lf 846771849111306380) (lf 12214255644) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120410416455883) (lf 1144034160575987796) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114718439) (lf 828752500785184780) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659219) (lf 94563637493771) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 1116987273641525292) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556881) (lf 1103490770289606676) (lf 123709085556881) (lf 123709085556881)) (node (lf 1720444884563509310) (lf 7010555462912068419604) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2080595991) (lf 136348770959444) (lf 2080595991) (lf 2080595991)) (node (lf 12685107373) (lf 837769591886659638) (lf 12685107373) (lf 12685107373)) (node (lf 12913288357932669026334) (lf 1103496271471706186) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3195163) (lf 6272631660065350516762) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 7453376409769309945894) (lf 7158066364012550996100)) (node (lf 12416508041) (lf 1026932871938015256) (lf 12416508041) (lf 12416508041)) (node (lf 15235375299) (lf 1116998268757901376) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777095) (lf 8560145008904202862600) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 253969) (lf 9060384792) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 12885426204) (lf 11745452199) (lf 11745452199)) (node (lf 5167947789) (lf 136354072559706) (lf 5167947789) (lf 5167947789)) (node (lf 2007251) (lf 909828289194442764) (lf 2007251) (lf 2007251))) (node (node (lf 46732801155093) (lf 98965375320116) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091735) (lf 819754093865517108) (lf 105015777091735) (lf 105015777091735)) (node (lf 186922681647172) (lf 134703463268422) (lf 186922681647172) (lf 186922681647172)) (node (lf 17248821441) (lf 7674728321559367811092) (lf 17248821441) (lf 17248821441))) (node (node (lf 8191210140627843104918) (lf 15435874311) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96111964126363120197550110) (lf 12214403126) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202699612319) (lf 5682263782215928414216) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227943) (lf 101166211137574) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3342697) (lf 1044936280431722544) (lf 10000375941)) (node (lf 1044936279761125512) (lf 1144039658134208536) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1026932878448541828) (lf 688200) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870067985174806694) (lf 720657313635139596) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302663) (lf 139646432641035) (lf 1302663) (lf 1302663)) (node (lf 106114751766673) (lf 1008926169741606940) (lf 106114751766673) (lf 106114751766673)) (node (lf 990906280989720716) (lf 1103464381204840456) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8523800679) (lf 6272586620770541846548) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256632912558071889926) (lf 1116992772475125814) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 136901614297269) (lf 8486367063997741006900) (lf 136901614297269) (lf 136901614297269)) (node (lf 16577716375) (lf 1103490771497566246) (lf 16577716375) (lf 16577716375)) (node (lf 3178761) (lf 855771900197453846) (lf 3178761) (lf 3178761))) (node (node (lf 11476967587) (lf 5637373976) (lf 11476967587) (lf 11476967587)) (node (lf 140200551833775) (lf 9371972910223507357750) (lf 140200551833775) (lf 140200551833775)) (node (lf 17248821457) (lf 6124994647185017716744) (lf 17248821457) (lf 17248821457)) (node (lf 3506485) (lf 127555698163816) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1122313) (lf 3473785) (lf 936857586492899398) (lf 1122313)) (node (lf 3288703019) (lf 837768490630152220) (lf 3288703019) (lf 3288703019)) (node (lf 44535120453701) (lf 13690896460) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040681643) (lf 6272568601973985820684) (lf 16040681643) (lf 16040681643))) (node (node (lf 11879456909) (lf 119852807454731) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 8412526040109193527340) (lf 12550824099) (lf 12550824099)) (node (lf 13893198023) (lf 1103472078054785036) (lf 13893198023) (lf 13893198023)) (node (lf 25233924214) (lf 6493992585651732906004) (lf 25233924214) (lf 25233924214))) (node (node (lf 85232590957989897410068490) (lf 123154362794056) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105016045559979) (lf 8265123228703135580212) (lf 105016045559979) (lf 105016045559979)) (node (lf 999920078253867210) (lf 134704134553680) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293455) (lf 891813891356016662) (lf 3293455) (lf 3293455))) (node (node (lf 125905692565667) (lf 981883680853491736) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115691421857) (lf 12482838586) (lf 106115691421857) (lf 106115691421857)) (node (lf 1859779) (lf 738678308946083848) (lf 1859779) (lf 1859779)) (node (lf 3440961) (lf 828755800930730020) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 7305703377987562766374) (lf 1204357)) (node (lf 12282290339) (lf 105558753935384) (lf 12282290339) (lf 12282290339)) (node (lf 5033730115) (lf 136351925076026) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 7305703361494888349704) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 80999653353768227677749252) (lf 94560952975371) (lf 7674755369545411149892) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 102260219002908) (lf 3288719399) (lf 3288719399)) (node (lf 14698520779) (lf 1117018059967332436) (lf 14698520779) (lf 14698520779)) (node (lf 17114718383) (lf 828753600296828940) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403111059) (lf 1026915282369413164) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 11543412780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008921229322190992) (lf 1103472078725873686) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140204310257855) (lf 855785094202769428) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6375596055) (lf 14630469643) (lf 6375596055) (lf 6375596055)) (node (lf 864795044787683500) (lf 102266795671606) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 15101321435) (lf 1103512764549021776) (lf 15101321435) (lf 15101321435)) (node (lf 3326235) (lf 7010528444612839030810) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 7305703380186586021930) (lf 2483101701)) (node (lf 11879620745) (lf 123151745450008) (lf 11879620745) (lf 11879620745)) (node (lf 46734143692867) (lf 119859653066816) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407143526599) (lf 8191237149027105013768) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385055) (lf 119855827861528) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 125351037042716) (lf 16040452263) (lf 16040452263)) (node (lf 114912724082829) (lf 126458870415456) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023603) (lf 8560145011103226118156) (lf 2023603) (lf 2023603))) (node (node (lf 83417800140907063963435012) (lf 12080734260) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015642841239) (lf 7084387492795500675124) (lf 105015642841239) (lf 105015642841239)) (node (lf 1827027) (lf 1103475378200330276) (lf 1827027) (lf 1827027)) (node (lf 3195139) (lf 8560181044298291658772) (lf 3195139) (lf 3195139))) (node (node (lf 123156108132496) (lf 16643981319) (lf 123156108132496) (lf 123156108132496)) (node (lf 106115691405471) (lf 9150503894947532996662) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843297) (lf 6493920521460625080328) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 1044926383753330726) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 8560181059691454447664) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 1144050653250650136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1630279) (lf 14630469704) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 6493920523659648335884) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695903) (lf 98959536390155) (lf 1695903) (lf 1695903)) (node (lf 3691421747) (lf 1035951066443415580) (lf 3691421747) (lf 3691421747)) (node (lf 6376005711) (lf 1103478674856214536) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 738678309751390228) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282224791) (lf 12482723847) (lf 12282224791) (lf 12282224791)) (node (lf 12953526453) (lf 981883680853655604) (lf 12953526453) (lf 12953526453)) (node (lf 2031840) (lf 1103478677137915946) (lf 2031840) (lf 2031840)) (node (lf 3293449) (lf 999887088273571862) (lf 3293449) (lf 3293449))) (node (node (lf 12013887651) (lf 126450682527768) (lf 12013887651) (lf 12013887651)) (node (lf 9371810785588751548574) (lf 139650191573046) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 9445746397716005126304) (lf 7305586267904576503816) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3424567) (lf 891820489096872004) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 936859785516154954) (lf 79791760533807327459983364)) (node (lf 3288702989) (lf 1026919677798285340) (lf 3288702989) (lf 3288702989)) (node (lf 44535120453641) (lf 8412724216084984234060) (lf 44535120453641) (lf 44535120453641)) (node (lf 15973564586) (lf 720660612170072076) (lf 15973564586) (lf 15973564586))) (node (node (lf 14026940553) (lf 126452897726492) (lf 14026940553) (lf 14026940553)) (node (lf 169328347856932) (lf 7084369473998944649260) (lf 169328347856932) (lf 169328347856932)) (node (lf 16040714439) (lf 134702523580428) (lf 16040714439) (lf 16040714439)) (node (lf 9445854497302812360888) (lf 8560027921910960783380) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 981871590588432522) (lf 139647037456456) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 103916399583387) (lf 9371927873127721943092) (lf 103916399583387) (lf 103916399583387)) (node (lf 999919527894007962) (lf 1103490773108179006) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227925) (lf 7674737329858134196246) (lf 3227925) (lf 3227925))) (node (node (lf 12148056197) (lf 12080021528) (lf 12148056197) (lf 12148056197)) (node (lf 141300197744817) (lf 9150503897146556252218) (lf 141300197744817) (lf 141300197744817)) (node (lf 6778806341) (lf 855771899257929736) (lf 6778806341) (lf 6778806341)) (node (lf 3195205) (lf 828759099465662500) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 936849888569327652) (lf 548869)) (node (lf 125905692565637) (lf 100061195714584) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115288670369) (lf 1144016568389894202) (lf 106115288670369) (lf 106115288670369)) (node (lf 6778560549) (lf 999887087334047752) (lf 6778560549) (lf 6778560549))) (node (node (lf 79174032212100) (lf 3506559) (lf 1044957171689521246) (lf 79174032212100)) (node (lf 95119232770189) (lf 837769590141796380) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874249) (lf 126457528238156) (lf 57729796874249) (lf 57729796874249)) (node (lf 630829) (lf 855771899526365196) (lf 630829) (lf 630829))) (node (node (lf 1204243) (lf 139647305891868) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 102266124582956) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395977) (lf 134700913033236) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007229) (lf 8560036929110215540756) (lf 2007229) (lf 2007229))) (node (node (lf 1279038238836817932) (lf 119852807913483) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 855787295844221098) (lf 9371972909123995729972) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1826911) (lf 1103509465208782916) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 792721505682587674) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597575) (lf 3473749) (lf 936849888703545382) (lf 1597575)) (node (lf 11879637157) (lf 1116998268757737496) (lf 11879637157) (lf 11879637157)) (node (lf 13624713411) (lf 12885491776) (lf 13624713411) (lf 13624713411)) (node (lf 65427854647335) (lf 936849886690279432) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 112711552868493) (lf 100064886702104) (lf 8560226107782356140102) (lf 112711552868493)) (node (lf 4228243495) (lf 1116994970222805020) (lf 4228243495) (lf 4228243495)) (node (lf 44535388921925) (lf 1144050653250650196) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 8560054939110678544396) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 837768496066019380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 125355869110316) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586627) (lf 1103496267982045206) (lf 6107586627) (lf 6107586627)) (node (lf 1153061708313116862) (lf 1044936278552674324) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 14966595743) (lf 1035951068658057312) (lf 14966595743) (lf 14966595743)) (node (lf 69823350956091) (lf 864791189650931766) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321375) (lf 5682227753418909384712) (lf 15101321375) (lf 15101321375)) (node (lf 3522845) (lf 7674728324857902694426) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483200005) (lf 3490145) (lf 1044936280029069354) (lf 2483200005)) (node (lf 12416589961) (lf 139646433132568) (lf 12416589961) (lf 12416589961)) (node (lf 97926090784102505085681668) (lf 9371972915721065496640) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 7674755336560062316552) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187975) (lf 126452897726488) (lf 1187975) (lf 1187975)) (node (lf 1369121227842879504) (lf 119852807913500) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 114912724033677) (lf 136354743648356) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040053) (lf 720658413683654676) (lf 2040053) (lf 2040053))) (node (node (lf 98966046916740) (lf 100064618414134) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653869361651925158) (lf 9150422829054728552500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826967) (lf 1103496268921569316) (lf 1826967) (lf 1826967)) (node (lf 3318163) (lf 8560289130689348747284) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 1144050654123114616) (lf 1335331) (lf 1335331)) (node (lf 140200686117039) (lf 1144014369366638646) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101321425) (lf 7453151213295266594824) (lf 15101321425) (lf 15101321425)) (node (lf 3178801) (lf 936845490254381104) (lf 3178801) (lf 3178801)))) (node (node (node (lf 188423) (lf 3391859) (lf 1071961177267748926) (lf 188423)) (node (lf 12550774955) (lf 94563637493788) (lf 12550774955) (lf 12550774955)) (node (lf 12027736542807803314182) (lf 1144037459110920264) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136904835916005) (lf 7453151215494289850380) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288473613) (lf 102263909990428) (lf 3288473613) (lf 3288473613)) (node (lf 12282405043) (lf 1117018059967332380) (lf 12282405043) (lf 12282405043)) (node (lf 6375989319) (lf 1103492968507588616) (lf 6375989319) (lf 6375989319)) (node (lf 17114783927) (lf 855771900063236116) (lf 17114783927) (lf 17114783927))) (node (node (lf 153933305774088) (lf 105562176553024) (lf 153933305774088) (lf 153933305774088)) (node (lf 1531963) (lf 981883680853753908) (lf 1531963) (lf 1531963)) (node (lf 1558297154224275482) (lf 1103490772168654896) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260685) (lf 828753600967917590) (lf 3260685) (lf 3260685))) (node (node (lf 55528894341157) (lf 11543085080) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926223028272) (lf 8265006138411358617658) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504023779) (lf 720660611901636616) (lf 15504023779) (lf 15504023779)) (node (lf 3506491) (lf 936857584882286662) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548875) (lf 3457353) (lf 8560145024297365651492) (lf 548875)) (node (lf 56628540203047) (lf 102260219002904) (lf 56628540203047) (lf 56628540203047)) (node (lf 9445602264933595545776) (lf 9371927876426256826426) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108474179749) (lf 828752500516749320) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 614411) (lf 112159246352395) (lf 8560172060188781084734) (lf 614411)) (node (lf 846773498580123812) (lf 981884780365135900) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12175202411205714526218) (lf 1026940568519524436) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1648386740299874350) (lf 936836692819181580) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1812127763) (lf 819749699509993516) (lf 1812127763) (lf 1812127763)) (node (lf 99517816152213) (lf 9150449846254446313516) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396644407632502292496) (lf 1103478675661520916) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 69826438225983) (lf 7305676346494193844244) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1279038238836817932) (lf 688139) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 855786745484361882) (lf 9372062981116543303732) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825498701855) (lf 1103503967784779846) (lf 69825498701855) (lf 69825498701855)) (node (lf 3490073) (lf 891800697484918810) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335443) (lf 3391835) (lf 7231979452087373643814) (lf 1335443)) (node (lf 12416589991) (lf 125351037042712) (lf 12416589991) (lf 12416589991)) (node (lf 14161600707) (lf 981890277923520576) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777123) (lf 7231979435594699227144) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 7527046280383705464964) (lf 105557411430411) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 981890277923356700) (lf 11879702695) (lf 11879702695)) (node (lf 42336231399437) (lf 9150612001129799385178) (lf 42336231399437) (lf 42336231399437)) (node (lf 1666396739890462770) (lf 855785093665898508) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46731190542357) (lf 918833289358835764) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544503578646) (lf 139649520484396) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569923) (lf 134701986873392) (lf 14698569923) (lf 14698569923)) (node (lf 17249067201) (lf 7674701299961603538964) (lf 17249067201) (lf 17249067201))) (node (node (lf 12819095703) (lf 15301640203) (lf 12819095703) (lf 12819095703)) (node (lf 69823350956079) (lf 9150449851752004452406) (lf 69823350956079) (lf 69823350956079)) (node (lf 17114587355) (lf 6493884492663606050824) (lf 17114587355) (lf 17114587355)) (node (lf 3309861) (lf 891802896910827556) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3457383) (lf 882806693846089776) (lf 10000343173)) (node (lf 828759099600830600) (lf 15033171992) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 125907840311429) (lf 9372062987713613070400) (lf 125907840311429) (lf 125907840311429)) (node (lf 8781695141208057757862) (lf 8560289124092278980616) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1302667) (lf 136347495104523) (lf 1302667) (lf 1302667)) (node (lf 12953460911) (lf 688156) (lf 12953460911) (lf 12953460911)) (node (lf 936861435992506508) (lf 139654620758136) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523817079) (lf 7305586274501646270484) (lf 8523817079) (lf 8523817079))) (node (node (lf 30238650343447) (lf 1008906381149601846) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 8043645206227906461748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967005383) (lf 1103478676869480486) (lf 14967005383) (lf 14967005383)) (node (lf 3514795) (lf 747685509140365334) (lf 3514795) (lf 3514795))) (node (node (lf 3422871587) (lf 105557411463192) (lf 3422871587) (lf 3422871587)) (node (lf 140200551866551) (lf 123157516910646) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101305041) (lf 8781316786604770230280) (lf 15101305041) (lf 15101305041)) (node (lf 3375413) (lf 108864000491590) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1237127) (lf 3408249) (lf 999906881764573252) (lf 1237127)) (node (lf 1417261) (lf 11543085084) (lf 1417261) (lf 1417261)) (node (lf 15503777987) (lf 15435874376) (lf 15503777987) (lf 15503777987)) (node (lf 136355080093924) (lf 8781316788803793485836) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5436219409) (lf 9060384796) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 16643981340) (lf 12550856883) (lf 12550856883)) (node (lf 14027448519) (lf 1103512759717183496) (lf 14027448519) (lf 14027448519)) (node (lf 2039929) (lf 999887088139354132) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 12885426187) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814563866) (lf 12080283700) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245066907) (lf 134702926594110) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 7305703369191469744150) (lf 3211535) (lf 3211535))) (node (node (lf 11611185315) (lf 864790088797028376) (lf 11611185315) (lf 11611185315)) (node (lf 21475369008) (lf 9371810782835944980538) (lf 21475369008) (lf 21475369008)) (node (lf 1892579) (lf 7453178234893030866952) (lf 1892579) (lf 1892579)) (node (lf 3350935) (lf 1071984265401319528) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 8560226089090658467876) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 1116994970222805016) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 9445602263833815416992) (lf 125356808634426) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1099004218327990436) (lf 7674593206973476683784) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1663115) (lf 9059926040) (lf 8781695118660283990078) (lf 1663115)) (node (lf 846773498580074636) (lf 1116992771199516700) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13893214411) (lf 15033172052) (lf 13893214411) (lf 13893214411)) (node (lf 16040911055) (lf 7010501415318493364236) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 94567328809004) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 112161729380396) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329751244) (lf 1103496267847827476) (lf 123159329751244) (lf 123159329751244)) (node (lf 141304358953199) (lf 7305703368091958116372) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 4228112411) (lf 139646433132555) (lf 4228112411) (lf 4228112411)) (node (lf 12953559221) (lf 8043618185729653817398) (lf 12953559221) (lf 12953559221)) (node (lf 105785658228184424664121374) (lf 1103509465611436106) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244315) (lf 6272640667264605274138) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1089541) (lf 3162463) (lf 7674737338654227218470) (lf 1089541)) (node (lf 15637880999) (lf 13690830872) (lf 15637880999) (lf 15637880999)) (node (lf 8338874188302428700867) (lf 1144019866924777536) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777063) (lf 7305793433487435923464) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 647185) (lf 5637341195) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 1116998268757737500) (lf 12819226795) (lf 12819226795)) (node (lf 12248998395249496195084) (lf 139652607492186) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2007219) (lf 936849886958714892) (lf 2007219) (lf 2007219))) (node (node (lf 46731190509573) (lf 981883680853491723) (lf 46731190509573) (lf 46731190509573)) (node (lf 135802505339063) (lf 8043600170231632674868) (lf 135802505339063) (lf 135802505339063)) (node (lf 186922681647124) (lf 134705073881182) (lf 186922681647124) (lf 186922681647124)) (node (lf 1157564758855778496) (lf 7453376399873705295892) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 123708011454623) (lf 15436144742) (lf 123708011454623) (lf 123708011454623)) (node (lf 96114251522628260181950494) (lf 1144014369366540342) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17114587343) (lf 720657313366704136) (lf 17114587343) (lf 17114587343)) (node (lf 3260711) (lf 882796797167697958) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3162479) (lf 7305766433879904206896) (lf 11074117765)) (node (lf 1044936280432230536) (lf 15435874328) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 125357547602052) (lf 136347495596104) (lf 125357547602052) (lf 125357547602052)) (node (lf 1908841) (lf 6051198665889813790732) (lf 1908841) (lf 1908841))) (node (node (lf 1433735) (lf 94567328481308) (lf 1433735) (lf 1433735)) (node (lf 12953460881) (lf 14630469660) (lf 12953460881) (lf 12953460881)) (node (lf 1695823) (lf 134700912934920) (lf 1695823) (lf 1695823)) (node (lf 8523800631) (lf 6493947549655459119124) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256632915856606773254) (lf 864793387331960843) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953526455) (lf 105565196386356) (lf 12953526455) (lf 12953526455)) (node (lf 16577519767) (lf 1103496269055787046) (lf 16577519767) (lf 16577519767)) (node (lf 3211529) (lf 882793497961725974) (lf 3211529) (lf 3211529))) (node (node (lf 12013838499) (lf 119852807454744) (lf 12013838499) (lf 12013838499)) (node (lf 140200551833759) (lf 126456051843126) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101206689) (lf 6493929528659879837704) (lf 15101206689) (lf 15101206689)) (node (lf 3522869) (lf 882809991307231294) (lf 3522869) (lf 3522869)))) (node (node (node (lf 40133852209157) (lf 3506553) (lf 999907981276201030) (lf 40133852209157)) (node (lf 24741897609229) (lf 864790088797028380) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259987013) (lf 1117004865827668044) (lf 57729259987013) (lf 57729259987013)) (node (lf 15235375275) (lf 6493929530858903093260) (lf 15235375275) (lf 15235375275))) (node (node (lf 14026940557) (lf 123151744991243) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 98967589650476) (lf 12550824083) (lf 12550824083)) (node (lf 14966972619) (lf 1103473177566429196) (lf 14966972619) (lf 14966972619)) (node (lf 25233924200) (lf 828752501322055700) (lf 25233924200) (lf 25233924200))) (node (node (lf 120409073901723) (lf 126452897726536) (lf 120409073901723) (lf 120409073901723)) (node (lf 105016045559963) (lf 8412697181293080428596) (lf 105016045559963) (lf 105016045559963)) (node (lf 999920078253867162) (lf 134705074077790) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326223) (lf 936849887629803542) (lf 3326223) (lf 3326223))) (node (node (lf 12148121765) (lf 1008905279020367896) (lf 12148121765) (lf 12148121765)) (node (lf 106115691389105) (lf 1116994970222919738) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859747) (lf 747685508200841224) (lf 1859747) (lf 1859747)) (node (lf 3506497) (lf 7010528450110397169700) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 855785095410728998) (lf 1335429)) (node (lf 12282355879) (lf 981890277923356696) (lf 12282355879) (lf 12282355879)) (node (lf 5033746499) (lf 139650460008506) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 855785093397463048) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 81000833945388945089052676) (lf 94567328481304) (lf 8560199085085080240196) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 981886979388424220) (lf 4228259887) (lf 4228259887)) (node (lf 14698537163) (lf 1144039658134208596) (lf 14698537163) (lf 14698537163)) (node (lf 140203773452495) (lf 7305658327697637818380) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013723795) (lf 11543085063) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 1144008871808499756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159329751184) (lf 1103478675795738646) (lf 123159329751184) (lf 123159329751184)) (node (lf 140203773386943) (lf 882806691967041556) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375858207) (lf 14630871130) (lf 6375858207) (lf 6375858207)) (node (lf 1564735) (lf 9150422830154240180278) (lf 1564735) (lf 1564735)) (node (lf 140202833862875) (lf 1103509466953613406) (lf 140202833862875) (lf 140202833862875)) (node (lf 3375389) (lf 882806692369694746) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630585349) (lf 3342687) (lf 8560081977201117233194) (lf 4630585349)) (node (lf 15637815461) (lf 125351037141016) (lf 15637815461) (lf 15637815461)) (node (lf 46734412161093) (lf 9150566950839874437184) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526567) (lf 8560172030501967134728) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647199) (lf 119852807421963) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 589852) (lf 16040583343) (lf 16040583343)) (node (lf 121509793849541) (lf 9371981940512506298464) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859795) (lf 7674728317161321299980) (lf 1859795) (lf 1859795))) (node (node (lf 83418980732527781374738436) (lf 1116991671687872523) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015642742935) (lf 837768492375031860) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728711) (lf 1103478676735262756) (lf 1728711) (lf 1728711)) (node (lf 3227907) (lf 7674755343157132083220) (lf 3227907) (lf 3227907))) (node (node (lf 123158188531870) (lf 16644104312) (lf 123158188531870) (lf 123158188531870)) (node (lf 140200686117051) (lf 981884780365381686) (lf 140200686117051) (lf 140200686117051)) (node (lf 193520556818512) (lf 828743704423596040) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195179) (lf 891806195445710890) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221798021) (lf 3309935) (lf 882809992917844030) (lf 13221798021)) (node (lf 10994466657705893576714) (lf 810742494416699420) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 56629748359235) (lf 1117012562409111624) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500738633) (lf 828743704692031500) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695919) (lf 98965375057948) (lf 1695919) (lf 1695919)) (node (lf 3959857203) (lf 15033171996) (lf 3959857203) (lf 3959857203)) (node (lf 7449747535) (lf 134702523547656) (lf 7449747535) (lf 7449747535)) (node (lf 2040055) (lf 747685509006147604) (lf 2040055) (lf 2040055))) (node (node (lf 819742003734659206) (lf 12482723851) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136902151184565) (lf 12080185396) (lf 136902151184565) (lf 136902151184565)) (node (lf 1794139) (lf 134702523826218) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 1044923084547358742) (lf 3326217) (lf 3326217))) (node (node (lf 15235113123) (lf 229400) (lf 15235113123) (lf 15235113123)) (node (lf 9371810785588751483038) (lf 9372062982216054931510) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1859683) (lf 7674521149379438624776) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 936856485370658884) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740205138888510980100) (lf 3416479) (lf 1044946176573243466) (lf 9740205138888510980100)) (node (lf 3020201997) (lf 1035926877187244060) (lf 3020201997) (lf 3020201997)) (node (lf 57729259986953) (lf 123158993305676) (lf 57729259986953) (lf 57729259986953)) (node (lf 15168258218) (lf 6272586616372495335436) (lf 15168258218) (lf 15168258218))) (node (node (lf 11879587985) (lf 229387) (lf 11879587985) (lf 11879587985)) (node (lf 169328347856916) (lf 819749695819005996) (lf 169328347856916) (lf 169328347856916)) (node (lf 16040845519) (lf 1103490769752735756) (lf 16040845519) (lf 16040845519)) (node (lf 2105589) (lf 6272640663966070390804) (lf 2105589) (lf 2105589))) (node (node (lf 981886983952621706) (lf 112155823800331) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 105015911276715) (lf 123157382692916) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305051) (lf 1103509464806129726) (lf 15101305051) (lf 15101305051)) (node (lf 3162391) (lf 8191246163922941165590) (lf 3162391) (lf 3162391))) (node (node (lf 15369412773) (lf 1116991671687872536) (lf 15369412773) (lf 15369412773)) (node (lf 141300197744801) (lf 981886979388637242) (lf 141300197744801) (lf 141300197744801)) (node (lf 6778806309) (lf 882793497022201864) (lf 6778806309) (lf 6778806309)) (node (lf 3227973) (lf 7010555471708161441828) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p35051 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x488620f8492a313462406151658546459290fc4a50a394876402881390fa204a90ac095055a03823b6c06501861db443d875500fe00148b3518b81fe06f2403c0c32316054a3b8c0c30eda1dc443d886b0eaa201c90a8462a4370cfc1f1521980e20abc07052178906142a908c1970116484290ac00700fd484e193916ea423043c907c327236d483601c80a0a41746e43e0520981d613848fc520589b2019420f9204a40f0194902c47d08c9480e40d850ca403037406491f48eef1ddc06151ff8e1e0eda8fec0c30eda21ec3aa807ea3f746e440e51f988fe1d060328740a3ef1db4061515fa2be0b228b3d1670425219e43f88670d5d47d62eb851ea3e301948f851f3a3721f2a041c065010547c601e807aa3df01948ae519580ca00fc242807ca2df01948ca883d0f720844008800522dd4656032875d0f0e46528c4d189042d45de00b80c322ee1cf23e2c83d0f8947b60d78346a3d7037c28f43b5832e022c1da47ff90d61ffa406c7ef10190ed61da81710fda20f43cd4ae395c6030a3b7c76f018545e61b480c322f205c28f4d1db07dd479e03280e5013a01f48f2d1b90ec909761b4825ca3c70ac41ef51e1811a09723f1c87f0fc51f0e42e87c2a3bf207c3f7876aa3bb1f1441e8768a34f024407a8289234d476e43887f48e8f1d1c40f4745907a1d128abc52522ad1d3e3a788288a4314842e051d98d9e1bca899c885105f21fc41747e1a2661f82438c87310e11dd63ba80c2904721fc411510185be0bfa3dec7bd22020b0a89dc3e922761f828ebd14705f9475616f82fca3a706ac1f151d18fae1fec8e7c8792165473636791cb8fae1fec43c86f4a3930b941d9836ca38f03cc8c14881910622048a551c589e603828e1c4ff0b751ec607887b0a2b70324067915aa38301bc0d7833502bd46fe07c81baa37b030c8bb87bea37721ec3de47b590d61ed28dcc86b0eb146a603491a8a36f019c061918b02ad46d6894836ca367220c3f051b181ba0f8a8d7d1470de546b63df87c9058d46ae02790e4a35300ec03d5149a2921bca3b1c87d0ec545868b082c6a34f015c055519b811a01a40e6919b04be46963d991a390fa1efa8c4d1890f694616034919a95c71db443d876094db039c13c82c68f63024402680aa8e9729b453f81e715c51d1e061874b0eed1cee3d887b90e761d1c3aa880b230946863b880c28e83030c3b687710e761d043aa8807230b461403f519f90d6201a8cec7b9107a202a8cdc1cd0425466620f846aa32f04042eb81c2a32b01ec0018150a327027416191918ec61f2643e87c8a31f025c8c6c4ed01c1461e8c380c28f0721ac3c1518b8f0646264358770a30f1dcc87a81508f9b1d1c3e65185800e11928c1c09122b51dfe43d877ea2bb01ec061915d0ea9460642e8798a2d745ac3d8517f832a05428bec87b0f611e5643e8794900721ec401517b818645e63ca917790fa1dba8bac3fb07bd05fe049817ea2e70f8c1588416a2e304540af47858f0a21743db516f82a201ec8b6c77f22d721ec3aa477b90fa1dea8b4c7470f71459e3dc80c30e8e1dd20c1c093030545960e68210830704740c1516385864586061915f8f8e457643d876ca2b701540555159819242f606583e2a17342e437847df8126060a1eec6cf21790f6e1ee80db07b51d463a887dea25344a43f051578a6e455641486f50e9f1d3c43b5145905a44d2898c6cf229620b68a288808ea744c43a987e1105a454e1b686ad0acd4546368865d0de1453e0b6818aa29b20a416f874f0faa0bfa8a5c6cf0e29446688c87e0a2930bfc8a3c86f0fa321fc3e851418d9645023a6c8710e9a1fd41f451458ea621b437a514385820fa28a0c2e7063544fe35682fea27b1b3c37a513b8ea61fc289cc8250a6d44de423874f0fee0faa89ac6d70e2944ce3a991318fe20faa3ecc8830fb144be2df912d904621fc42147d38fa60fac3a687f4a2572204894c8830f9d449e16e82fea24b160438551238f4620964398824a24320b4441879ea23f1b6c391478f8e9e1e3a88ec8212237220c4165119910621b2535c16d14d5445e3d1911590e61f4a889c2b704d944462c0849d0999443e2df852190e221cc42245178a2e033429046118d921842886c72b0df9442e00e803108a50a160ea828504d944262a9854f024d441e38087090b0606fc0de81a5081d176e21685daa20b1b2c1ae83970631440e3d8910190f61f1a87fc395071943f639790fb87321c2a87cc0cd01ba06f287bc80921eb21743c2463988e618c431c86c4a1e70e4c174831883b3034c06c803483af075c0ec86c4a1e31bec2ae50ef965a0e5460e50ed81f2068c0dd50eb89fe0382874c58309a1439e07c81a30379439607c90e380da021a41bc87b106d438608a8142a1bf160c26a41c5818e03540e041bf838a03240df4b0f961e0e545f650dd8b9a436e278851ea1b303fc16c50d78a16200c43d881aa1ab0acc35145db812e13d425145d38bb6174c38550d389e2147c06485baa193025c21390c8a1a313bc867c073084a11ca866c4ef0a3d432e03680fd010d432625c84ed0945431e0ed826ca18b1ad4861c5830e15430632390aca17f1b3c32886550cae1a2485ec6f321771c4c85cc86d216f220c44050b5824a05f2859c6d30de942c637a86a705f942be17283a106d542b60ed82b50449) (ReplayFast.packedGroup 6 0x4c3e01f80eb090a01fa986c5ef0cf14c2e07384af008a0282984c04d01594c1e08e87c8a60b008c0be53038b5a14a42ba5301835204740bd456f8ade42d297fc61d0d194bf609182e902f54bee0d4815ea5f3066c1938150a5ef14a42bf859d0ae94bd60d0817aa5e703a402284b101414bc60bd817f024a15d2977c271039646b2976c74504254bae0d192e987f6070a973c5d124cd10de27e8436a5cb13c493e52478bee491a971c63d0c861b12144c405080e471c02a828925454b8607f81baa5bf46141b492dda5ae1eca96dc2b105b110be218842f0d894b664068462a2f302341529178a2bf0234152836922bd4b5e8d18260a5ab013c87152d38b061332968c5d70a2d4b3e193810922ca1e140a852cda41a114a205c40b080a1c2a965c4ef08e54b262928564a2d707248f8916b04214b1e35c86fca58b0b9c18c518381ea460a961c06f035e0382960c6e50e5a169439252bf8072120c258807d23cb479404f52bd8362057a95dc2b305b14ae61fb83d8a56f09bc16c52b58bd2184293cc2a3039a023403491a10eea1ed43e29278a5670b443d851bd80de46f2958c0db03754abe3978722a55b0da40cb8170a5570f84177838ca5530ef407052a7856206cc91850eb836643aa903c1cb04be481c0f552a581f6438a951c1430292046418c52a18d464a7e2f7867ea53b106c231529b8fde1eea94cc05f08a54a5e9068456a52313fc948433d86860cf436250eb857e43aa94ac5e90cfd4a4e2f78650a5231c7c93f5281a50204f2947c2df06d54a36258809ea51703cc0dd528989de1462943c42508a54a160038462a5071b1c38552818efe1de2901c849240549fe15f86a2a4fb171c28f525fa4be0f6293dc67f0bd217dc104527984220984191927786ce0f6293ac26f01551e660b8879904c149ce0eb8208a4e346e403f526f89fa433a936c1a524d70fe40dd52698d961b1c1b252678bb21c2a932c7490f9d498e02890e2a4c30f6c1ec86e524bf0afc390525d8dca1c8292dc1af22e1496627e80e0a35b0a6c8d6825e851b015c079828d0155495e38f82bf07c149563078456a4a70d9c1f283d8a4a346e403d524f81ee131c05752338c1e48b62128456a417482c03d5221811a09c40e587bca42f45b403d52118ff20faa906c42b08521b12904c72d0dca169439052078f5a1f028fbc29d22cf039c021827922cd479e073829d039209e4108917d0f8e0b0c1f290eca3371edc87a8156a33303dc05551938dda0d1a1a6c7b504210d161a286bd0699462608781568b23067c2c847bd85361ef28b3c0892325220e044922c90ff01a48b3487d80d2462231cc0730c7121ee04792088e7701ac39d425d811a0972439c0ed242d21ae047922090d30a9c908486589c64662431c08923cd2186039923290bf136c903485d8112483242bc2a3233501fe032807e80f7019403d408180ca020203ec06500f905c60458170842301a410840a18112028212fc08d04bd05ce045817282eb022c0ba446780d6119a232c06b08c90276044809c891f023c247446380d6118a235c06b08d511a60358468842b01a410a421980d2086210bc069042d055e033815682a7019c0a9415580ce05520a8c06702a112460478490813f022404f4261811a0982249c08f09251f7643987dc8f1b21cc3c647a190fe1e8239fc86b0e7d214643588508f5b21ac3d6477d90d61df2424c87b23ed1ce643d8738902321ec42b47fb90f620423fcc7fb0ff11fa63fd87e88faf1fec3eb47a78ff61e9a3c8c7fb0f21211e4248846906721244194829909220a23d2c8490f49213e431884e9033218c40c480f90c6203a426c86310991d2644187488fdf1fbc43048558fde215241fc7ef107d207e3f7881e90031fbc400483d907a217a429c83d10a51ebe41e87ae9077217441d473d90fa1cf23fec87d0ff91eae43e87aa8d5f21a4357474990ca1aba00bc749002d1d0e3a180168e7f1cfc00b473d8e7a005a39cc739002d45960349164a2ff043c033917ea2270254889510d8d8e4432142c0950509433607e90cca1bb040486e44a3812e128a059c091016502be04880ae8c271b24309431d8d960c7218fc6cb063d430603890c0844b01c4112426d812a09b2863c095218d11ce039847282bf01bc0af40ad812202b2055c091015502c604880b08c331b2430c46158d92185230bc6c90c2d0c6e365831a86431b2c19043198d960c6237ec6c70df942d604990b482fb024c0be417b812605ea0c0c093030143ce36590f2a49b014c87250ad80e242b2925c72d0e151ef63de825ea493068c8b8c06f22e1491e2fa80348eb31d6443587cb059146a607591a8a48b0e6414747c980de068c0af440988121c2a3dfc7c90f7d021e026806d01e2021a921c023006211ca2c8d1b702ae16443c387ed076d49060d385cb037948fe080851e8fd71e0c3f5523d8b9606fa91dc5bb0f8714a42bd47998f861e6291cc1010a351fb641e87ec882b1c04384840e881b1054381840c902f1fbc40b47b98ec21e4e43d87928e8b005c3a287b8a46f024c0d69230a37b068c070515fa37a0982865c0532195030e8af80c2842701a410952358bae06f23b9c773018548ce08184ef01c148c6081922f89e20382916cae3014148ae54383ad153548a616780e0a44f02348db522590061d52911c7951009)) (q (ReplayFast.packedGroup 6 0x5b44cf4907920e133a485c7332505241e06980c50a3d240e335822491f7034c06280970122501a471c7330812034406780c52806504438483e3037a104246bc097012a4a54048802d003623ea357c6af105214d2453d415114d234604b80952529229e487891705ca1b4c04b80950dea21bc4718911114e219c2ef867e914f025c04985230a4a4c7c48c489f90de1f44880440986c623442048961282e243c1ae890b113e0b9445388d691f7115c26948e3812e025447148e7a3960bfa471c683252a247246fc399284122e60fd829091570b7409682fe88130d8c4688409128a0d74455892705ba239c453c12d23a20bfa204c35d27fe00a400d81411206101c1fc88df0812229c45189a2914f00a400d814101220da44518e6104e63c52204c0cf018a06f420183f9080e00a400d8141012a024c45c8925114e04b46868ed502da25342bf8408917300a400d81410122025404988e312ca228c72d827911723c34779832704523bfa471ce7f1e963e6c7ce832704f23e5c1148f9491bf238c06780c5037a025c04a92c1120e0ecc94a88df04de024400d80950056082447d81e7126a3fda481c097012a240ca0949c7a3a24402481c35d0052006c0a0890301a2033c04b8091012a024c4e3836902da3a1c33e867f07c61c7c35f857d133d271e014801b0282240c04880931cfa09cc13b8f8704763e0a4d1c0910126394c13982771dae08ec769499587660f724b2c091012a3a840c28f0892ab21bc3e891d4926b3a5c1398ffe920702547c28903030a3b82481c091012a3a0a479c5250a6d22e64818ec707f23b32451c8f3126a228c09c88b8926b04bc096893491e7226c46f813511e5240e76483691d8923464b2895511a2240c0b689a3132a507c1728097012604e417f87cf216e504429489c70afa0ecca0c54298a4a04d4a13c537284b0bfca11c7d7105523464688902a843024404a8292a83b024404a829491a35074a1080910052006c04a809306ba23440a08941025a394c76982771da95086048802900360254049823b06ba23440a08941025a394c76b82731da950764918091012a507449183990122025411d8292a83f0d744a0541d85a20a42a0dc72f0e4918be31786c4a81b0e6ca0654198b0e44d2a0bc39901220254a075415812e025494a868513613e1604a80931f094c662709318a8274a5434288faa823025c04985290b5e15f2a07c2d1052550360fb82949f173a1c7c554098da65022743cee7030a3a1a3a8c751065d502e0498f88a8130cbc37a87518ea221e29b1c6cb26c5501e28f84d0a80b162c2b35403812e024c3e154018d1219f29ffc029019e057a9c4c39927114ff63848416a7f71f4413f830283bb07740ef86c4a7f3023414d8774a7ef138420f846b243b487424953f580d2072439c53f389ca107c312846aa7e3043c40353ef811e138c42453ed854e067c8d053eb81ce36a29f4c1c903d14f9e0d5838302f54f9607f93e3834a03829f0c0ff27bf069c07053dd9e4a120c78f53db89de146a140c2ad05024f660ea826ca76b06949da53d79f9e414483081a505620fec1ec53d5821e06548db50b187d61fcc3fa87d110e242c29e9c65f18dd4f4632e865918d52206440886ca79f42b412953cda75e0384049838ca79712ac2538e62a7934d0485953c789fa1c829e2c10101e639a29e1c4db08fa4c5698a8468a77f150c21887210c7a11ca9d1c32307f21af49d182e9277e0d929e0c0390956027a8eec27323b91e660e68798a77f156c0df53bd80b6051a8eec09d23ba47829ddc64704494ee6398870aa74706941ec93a30196070a9dbc195021e05c29dac2b107b14ece8fd850ca76349443b253af812a0adc07053ad81d601ea9d5c12307021f7c2d783daa7531cf43ab480780ce201a9d3c273039a47829d2c05f00694e8e1ec83db057e16949d0c72d0e414e7e2d283daa73b17c437586c4a7370b541cc80a705251efe14d82c30f7e47829ccc29b039609c412f539789d21874232445b89ea116a9cac1ab07060adc1ec53938706444a9c8d1150fe94e3e1dc82ef070d45161d99144a71b0ac41f1538b89fe43529c4c2d1082d4e1e0fb8318a70b1b3c8ab53838a5215da0a4c11702f505160a4801d02894e061aa8348a6ff0adc1f0537d85720a129bdc0f70a39116e216847288a31144010845aa6f301642609377884e114a9bac6c10c2d4dce2c585c0a6e3127497b536f85d20e329b6c3a706dd4d962c086cf0bd212742ba93650cf14dae3448710a6d31bb42ac53678dda0d229b2c6890b0e1c429b1c3970e154d86173831ca6bf1f9488a9100a6bb099c87f535b8b0e15da9acc8250fc94d5e2f48678a6ab160424e8574a6a717b401a53518b1615a29a7c08b011e4ca42929139a27220c29a6c2b707bd4d2e0fb831ea6930bfc9a3c6a70de94d16364870aa6870e543855341a3b60faa99fc87121654cf63d2933b8272063a99cd1b30f3d4cde133867aa66b17a4309533384ce0e1a998c2df06e14cbe168840ea65b022c044818ca65721c437a53298a4a15aa8e9c2b70706474a993c6e50e514c96034880b233e45a48d0800d04254c8e04880f301c14c8638484cca63f16042bd531d80b202b298dc76310094c6620f847f262f119498ad22500fd48be0d38101245d4c4e033886521ee055a988c77f0ec1) (ReplayFast.packedGroup 6 0xcaca05847d01aa031c038806f1da23c947828eed03860fe41ab8f2f064e253a195c32508fa0caa313c66908ad0cae1958f430bae3bba195c5c70b963bb2192c3250ab604ca192c06d1b9651a4036853d0a8a0c942e58db6864b01b40388dbb1b7e23044d4940b1b92516c26d847b065618bc19286270de221dc3c78166864b224419289a68c5f0354063806d01de36dc6de840703850cae037806d1b660354063819b1b8250446db432580da36fc21180711b7601bc6d98cd300c60c941958dcf05b618ba211c06d00e236ec14e81d1849236f20e7c1d1039e1d22195d1a1233e11ac0098423084246dc195946c864b189415491a1233e11ac0098423084246dc195832528db1bc43a4886ca8d7147c6e454698b7a4432a0ac4771c75188e46686f522a21bdc36688c70cae197ca0a41138bce184a088c29d00c61dbc3ba938f0e7a45a431386230222044c1088749029a21b437888cca8cf036406a80c70a3e06f47ef5465854e484aa31c51f1e89194e3e883028c9f194c35c864e9df7090c77d546184923c628aec03922b9517ea2f848508f241e2a2fd06908fe41c2a2cd075289311e48365255804e006492a5443801e11aa7c7cf8f030a3a2aa20c07300de3d640b08eeaa8631b3c3885427893a19e2982c47b260950461fc81c2a60b04cc6f389bea29707249c7510d826615726f3c5210ded26361d3914a92fb035498249778d8615621f8c0d701aa0fc41f0489f913e1bda4bacdb712e736a40c28de692e301b4044808f111e36c42608e2492cf222c4034133a85a04cc37d897900e601b4013801912ce388ca08945292cf01b4013801908fa11d4a244947a8a6388a420c7d3220104ce4c6942d01aa031c039807100de23240e186df284e251ca2c897512e217044218841104642dc4bb80ed12ce4434a1885af12e623cc0b081331ebe3d647a786212785259e4be8967226925de06a80c7038601cc038806f00da51047048df71c0237443108327288625daa2cc0d5018e070ca2c545d80e601b4711847b1c55516e039806d28b5251e06a80c70386251ca2cd45928ad516e6e6847b1b89509e1ad9455284d4c5e00a8005262d510ea218dfc9bc701cc037806d1bc611ec6ee545980e6121c23e8fe8a8af01cc0368e0908f63802a2ac6db22195126a088e20a2ef01b47104f73890605847b949ad80e626b423e84831e6526b6039806d1b8a11d46e1498da89245dc01380190cda115c37d897900da26344d684431c4145dea1694490cda1bec013801908ae51544bc414d829e05348bb545580e6514e23e848320d151463aa880308c5513e98d809ea89b1b841ac8924a8971b7c37e54498dbe3a5aa23d1f10eaa083c4245445a3e60b1aa21d2570ca5510606a80c700da070c703542d919250d4a16943d287f01bca1d806d1bf550f60118019028550ee77281611ea550b646480d9018e50d428f942ca337466c10c542d80da3814037802300323d6c0b0942d1dd950e60b08f76a86f0c4c0a0543581aa50ce06381bca863008c00c9433285a50c2a19c06f1eb950c60b08eeea85f01b4703542d86c2051a4b3c97d075a259aa15c6df1249509e06b80d500e201bc1a286e10696249417783dea83f1fe4444541b8fa20bfaa0cc2ff222a2112a0ad415118923be46d88eea82f0bbc1a75375840a4dd418c541580e601c4a09c5e70ca150463368456a8170364063851ea80f1d6c404847d08c6001c03e538f853a21fa39dc73b04254df6177839507111ee60748199030a158c94687b91fed4dde0e493038552084a938c50b24e22072941c4fd08e5486e2f78680a3ff037406681c2a3bb0aec90d51d18982462621384a29fef042c0c281728f371b9c391476786d209cc3b38171000600447fb47678f3646043e2876704ba001404e51218ac605d27ffc19f055647fa7fbc29b23b93e760ca91889f37019c0ce87749f2b03cc0554435886a1b127c3c2a304313d2e0cd8156892b160424a9302936f4d0437b44ad8da2482425689b70da61b4496083cf1f0e48224dbc695183512b63688f9715d64b0490482bf0da23e5c4dd86d31f0e0f5c4db869b01c23d2c659839f0b4a1cb435386a502da0db43f287e7104a20cc2b5848d1f3632842568f95190d3e6e36886a50b0632842568c869f2f1a549044f958a2a177499190e8895b12b429a4f85837214542ee4f4ba5820e7c2d286a70afe4e0c0b4836d0fc61fcc2d292090da21b4c7a58f851d8a3e1e34a8bd69f0b1a546244f4ba5823c561cf83ea9e1b1a543904f098d2a1c8a565c391271d24c649889f913b604d456549f9825a04e451f493193f229f40978b6a91df225c45a81391141236e49888db026a23ba498c12f025a24c277fd12103193bce1c8870a9daf1b8c3904ed58da21bc2769c6ed0d893b3639a90fa9d931a9435394269d8b1b9c1e2941a9d4714a42ba845b0ab13a860d293ae9d2f0d8c4924e838bd24a549be86789cff12742694d0d8c26184402f93769347162c2b24965875a0faa4a6c0590165251604b8095253d24d6708902108f2408a493c6dd124b1ccc37e49199232229a48ec091012a081414a49198122025416881f70521245e0fb832091c7411c75c827320a9229e4b088e30ab6229c4e148e3914e238c4e14911872e0c62487c2791d45238e4808409019e031447181bd2816))) (q (q (ReplayFast.packedGroup 6 0x5192447c02301aa05ec1b3807327ce3efc447827704763eba447c07100e63ee40e682a301ca482c8f0413f80ee01cc0378f59021201c47dc8fcf025236eca2080d5004646a414e875523761dfc97c8fd9027e223c7458f8f27ce05ec7df8367274d223e03b8dbb00e604a4a2080711f7246a43ae87cd053a03ac0638019015609bc163477b890e12147f384c71fb904fe039806f1eb20424094944100e23ee48d487550eae1eac3bd876301d600ec09f8ddb1fce37747ee8485087e10f47f4809f1d16090c7d793f5011e223c25e8fe49bbb01cc013801908a61294263809f1d15376e03880731f7203ac06380270032140424184871dde3fa492a845308ae3ebc25285f90392027c0f592751d15372606a80c700460064a3b80aa9b8700ec9284dbd8b9e376a6ddc07300da01dc7118e0100e601b40378ddd021201c4039806d1c2a01bc6ee80d5018e008c92081bb037a390c20383f90bae067470e8e311c820a74077832709ba21a48db8ded111a36f40bd4db381aa008c1bbc37702f5244e013801928f11ee62e885d90807035406384030e15053602487b880ef0364063814d0a3e01dc6d989131b6b01cc0368dff1c0a11d4700491b935a38fc23a8e4c922703540a69432864b0224031829d01ce516c8b1414d9b6601dc192807300da36ec76789131b6a05347008edf1b8905366da891300da05346e18edf1bfd053603684771236175c704814d049237e20a6c06d00de246c2eb8dd11b6e11dc70481d10baa139c6da89130b0e0a7438582431b92384c9f5814c923711d46da891300da246c76f8e049dc7022414e80e70eed3b3e6d9807700e601b47118e211bf611d42eb8e269bb717543854dc9a8fa51ca6dcc07300e21ba43284db5804600642e781431235334e037806d1bb611d46ef49ad88f6505248dc06d135a3722489c06d00460064365814719a5053606a806d00c6008c20d8913072a0e6c7ef817b1b72368c6da81c9009602249ea814d27e1244ea4686171226110c48d4e1380da516c1c98fdf1b7209e46d14dbb9b6601dc039807100da008c00c8e151c2236ec70984751c2e173c2ea943700da01c466d870a9b6736cc767948528163b3e76784831b6601cca1e8f389dbf472c9334ed98eaa01ea768c27901413b3e6d9807700e641a47998d811d9e3b447ee91cb25cd3b4603994351ddd3b3e06c80c70a3e01cc03b8db30bae3f72763c6570cba197c46388c51b8f179c3084db388fa11e403b8db3287a3cd26d9cdb308f201dc2eb943d1dd136ce23e847900ee519a4dfc1531127164c41f87889123175c7e647478486185a03bc027003201dc229450f853a1894449887e83a301bc036819d1ba101dea1e8076822306742304077864a22440e8811100ee143c23f8f450bae3bc2287c4a509ce01c403680631b9236ec6e684b90c42371c432841f08472014106c813091d01de76c81d10872195c37d80770916203c43a86f7137d01de76c86fb064a22440e88111041a067427380710492108c28784c709823c1478c8f3f011e107c03b450f9cd2175c72a4423894a08340ce82490846175c1218ee301ca00e403880631dbe118476e44238e8e3c62106c06f1da2175c763411183a20c9444884e71db201c4037842308fe143c37d940b1da23c140ce8db31cd2130479f841f04923c640478077853a03ac23f80632902468403b919f022211ac008820d236d36cea0584a528c21d1e072803900e23c1403184611df5143e06c80c728c5108e03680d9018e51aa0e8c3251122139c76c806d08fa11ec6e681d10b7a43c20e8c06d1d9e108c0378db3033a1294031850f01de0742287c7470a1d3b3e044808f1b4613046e348919db20c940399489287a3ce476785bd11213b3e039806d1b8a121c79e8f170df601bc767819d09ba03b40388f0300c63cdca4791a10f5a1ed4796866f0c36090c10981c91df13cb62fc860f1df200f40e481ed04220bec7758323064e0d941fc8f2c9e6f157c039806d1b8a121c79e8f1700de3b3c0ce84dd01da018c79b8777107e164aa4ad0c30807100c0dd54938392084279bc0c700e60064044808f1cca3cdca48c4c101593c5e03880731e060a741248f16a91f03640398089011e39948e88f36a91b01cc037948b8d7e1ae42ac5489a8165216a1e80730bae3baa791c82b0fae0c0a76cd43d290a009c00c845309720c9406c80c71e46147c2eb943f25ee25f445e85631db1521e6df8f2108fa3c92a42d485287a3c92a42d48700da11f4a42548780e650f47905485a87a36faa41c74f0a695206075829d1092201c3aa800300f551fe6c684831b0151f60118019073605028c2c1cd10fd3fce15191849d3f03ac03980711fe63a7c01e827927622172a3dc25b215d484e0cd9212910322048ec54798b06114aa3bc39502f551d613c916088c30a740e4827908c151ce06380190155118644180a108c21d94a38c7b50425516e06b806d004a09bc136945b1b5609c46d6546f8da651a68d79126a8b709cc13c8e0aa82f009c00c86c908ad472e0118019286d3f7e011801902810c96a1e83249e87472c8804f3b9fa211f47e74eef9fba11f47ef4dcfa142175c7f04dcb8bd2185a6dec6ed282d18be43787d1224d0c96317832500e62246a1a8eea8c5f0c940398f3b0b963baa195c86f104614ea192c32528d2) (ReplayFast.packedGroup 6 0x3a3c12180bd1f610ffe1ff82431f610ffe0388fbb0076018c0e4877b098209247f58fc7011e107c9d491a8817b072404480e523e21d543bf917d27ea054c22f80bd04250eae37b852529050c9642385c2851701b44b98896827f01dc094813f287e01b4012806f0516376423e8dc328710a2e03b813f02c20a2c0368077025204fca1f802522ee11d46e18e26851704fc03b8129287e035406381bb05160f94036813f00ee0584094943f19be370c71383ab004a136c0388e11122617642e58e290bca06746d8840b1de60c9470d43ab827e01dc0b0925528b90a2e09f8077025250d4a1f413f804a01dc037806d027e3764084828b1c4e136ca2e871d033a223470d83ff12ce1294456806d027e01dc0378dd902120a2c713802509b611d4710871d033a223470d88910f021d8c1d5945d00e2384466f80d7018e018c92a8e0f03921cf420f8e25097e13042058db101d24adc050496780da04fc1458e27004a11d4710894f804e006422948ad827e01b4012828b1c4e11d4710808912e236c4252877a911b01b40378dd900e2384414e80ef12cd1c761d5813f00da00941458e2708f601c4708807300de38a42e59305026626a4446894f068a0e7c44089ab0e3e1c74716834b0c4a1b0432a89a6911b04cc4d4806d1c5201bc6ec80711c2201cc193888d1c3d22461d5813f00da00941458e2708f601dc0378dd9021201c4708807325f2387c3c98e290b964c1409989a9111b22044d5871f0e3a38b431289a70bde19521ffc047047e383a1d5c06d027e37ea145c0d9018e147c036813f0bae37ea0e2c5d70a3104fe09f80eb01ca009423e8479038a414c82786291d51071609f80e5004a11e406c80c7038a146c28f828b098e2242145c5d71d090716039802508fa516409f80e51d6e0eac79d8d7501ae031c20582d90516499c0e243ab804e00642658452827f01dc01d807b004a11fc23e80d9018e01cc3aa87fb027e517c841888d0bae146425284b920fe138420f848e827f1d543bf8757004a11f403b807100de0eac44688ad1eee409c08492f920c636cc09f85cb0f26420209fc077004a11f4a0b87630076009c00c845301aa008c25284bf09823adc04f8185038a3e8c1ff813e9b6701dc012847d00de3ddc0848071204e1d5401d907d011e107c9fa9255200d22b66e1888d911a009423e8fd0914b04240a9488d80de009423e88a511823d4c4468587285a443c31148a580de171c7a9888d80ee1d543bf81091fa61e4e0ce81528757009423e847920da2244012847908fa502c836413f9de605ea012c07700de01cc1d58f751b76058409f803b1b8641d40768ed9075636ec03b806f00e63dd40b08109027e370c83a80ed114a172c83b819d09ba22341cf85d90ba235cc06380190efe1e4c0a88323004a4f5c1b3870b1b660e547d080ab276e0614759402580e601c4811806d00c60094160829d1bb922966dd83ab00e601dc09f806f1eea05846e1907501da0424038902300da018c01288a520ee067426e888d115a414414e91a90eaa3776424808d0112022c8208eb31f42093c1439392915b0eac6dd807700de01cc7ba8161021204fc6e1907501da229483b819d09ba223406a80c725d1223603780731eea01c48118063068a41841538327111a461a452c5872219228613d81ea8ef7031c00c80ac8c53031c00c84c701590eae6ee941700ee36ec09f877b00e601bc6e18ded0df6090c1d5816100f23df47b78f65114a3de431485e51cf118a6037807300e205847b4803b018e018c04482790c5204b492093e91efe1eb426e93ec8c5309e40e4829d22ce140c1f287650f5a1ed49f4821105f60c8c1b245e581aa031c00c81bb037a02ac2e88ecc8a0709e404e43ab9b7601dc09f877b00e637746e18ded0df600ec0378e1301da01ec3aa877f0a060eac7b7810925f2229482b450380e6370c6f682430ef600ec038901d00de01cc0388f6901da222c031807b0eaa2294818829f0336212428184d911623a7c2609034875703b4466865700760a748d487550eae1d743bf917d0f561f3412188a10da61bc443a8879109e1fe445288ad07560fac16443aba2fa0a740e482131116018c1d586290bca17849fa81ed0256225a1d5c2c909be0eac42448ad80e601bc7b2900d02124be2452c0d5018e49aa450c07300de22948b5821106ae0d4c7b28011115a228497c90b09c2701dc6dd813f00e637746e18ded0df6233432b84390ef601c481b905b09120a74075880f10ea090c37890130da645aa6f6c77b01aa031c6f6816124d637b403980711c2640e4853905d21260a7407692129c2701cc0388487206e416c848829d01d6484a6f6c07300de3df42438f809bbb04fc06a80c7037a36ec039813f1b8651fc3dc4dc381b2031c8fa4d819b02120c24290a69b034264243909a911f08ec309477b880e035406381ba887712146c0413f9b7601dc0398fcf027e3f1421d8dc305161dec44780731a6a036406384871fce36f428c477b80e61dea6e1c073018e0064057877b8ef6223e1248fe8887701cc0378f59021201c47dc8129288200ec031802700323a2c04480e5111e370c3b2809f094a08ec7d791f103921d5c39e843b08a63f726e1c0731d16039409494411b85223e0398e8b01ca01bc7ac80711f7204a4a20803b1f1e223c7ec8ddb8336)) (q (ReplayFast.packedGroup 6 0x2343de4cd381da501a634c06927d926fe07693c2935b06cc9d549ab833a4c4a4d4c4e925fd269e0cd92ce8a071404281498b81fe4baa4bec0431da125ce23f89ac92e3066489049678b0239fa48ec65927a5246e074928c92270ac49f248fd81d24afa12ec2a504b9236e272849290d71384435486580d62192431c03910c507460d681d08e3b06b438e48d78b06235a469c1af23b9233615e93ba91930eb489a48c78366495a462c11d25f52176072885c91171cbc445482d85d220b2460c39b123915be0d6856e917b1cac88f48b5856a431a458c057041122b63128626912f022c0469330912b445c17f48918d7a0e1a446c66d1119223e1778346911b0d8ca2a488b878a1e6a416c393070d1ee637292ae8ef74c5c10a47478d8219423a1c0eb0c4d1cee1748393071118a607b80b08c4f4c5c39d462389fe06cc38f85ba8be707347c345e587423b9a299c5af2705143e39687248a0711f46c0448b98da4f44634446183920a9c108444981e24c22201c04f21c10ffe0d6814886fb17cc01a43778d9e42e4388434d87c60f841c8838c864b18d4941428b80961204302844883a313dc2b885ba839f0e6c9ba413f8bea126c33c40d780764eb206ac1d3044902f6133828e80ef0164055406380a6438a013c1bd1d9a06ea012c6252605005e013943500de01b400b80251ba250d4037847d28163d6a013c017027e009403b8027017a11e40318dbd00de505c69140638b8e175c031806f01aa008c7ae8199033e3d241bb8f5480c711fc23c803b0b8e175c037807100c63d5c7a78f5f1eba18a412484e71ce23d4404480e5053a1dbc42487630f561d5403d82431e9a072413c8503025a07a205ec0270bae01bc03680171ba1009e037801700da073c6ef813f004a02f4a0b89131bc601dc1248dd700e237541218dd30392035c3858027073623ba013c017039e009405e806f00da377c09f8de300ee09246eb80711baa090c6e981c9008e03bc013801928e6369413c8453094a115c76885f901b31d943d681ea81af03bc26d806d00de01c46ea85d90e5a17246f081d101ae186c44a938e81af01b403780711baa036406b86a30a1e37920e7c025002e02f4037813f08fa3d6c4898402817b01bc669847908fa3dea00bc02500e6005c05e847908fa073c1928eef0b96373c0ce828a864b04fc01280bd08f211f423f8017039e428c37d807702c20c920e7cdc301b2031c28f8077017a0584445802508fe11e400b813f0b8e073a145c5bd00ee02f40b0802508fe11e408484e70f261e242ad88b5107e23341d58592839f01c40318fe11f6e3f8c0ce84e7049252047e140bd802e01dc084813f004a01c403680bd0516073c1a685010bae17542e385cf19ae37fc1ff8df7291a106c02484771bf2188c14e870b06fa1d1c230434d80ee009409f8017017a073c039806f1b6a172c1a683f18d6a1ac42ac434d804a005c03b813f017a073c3dc8db4851701b437d891b0a02370c31184771bfd073e2ae806d0df604cc48d85870a0252346dc877a817b005c09f80bd0aba04cc0e785872919073e03686fb1b7222d44638611118a110c32d8e3e817b02f42ad88cc817b005c76380770212009445a86f710de208c05e847509b614642de806d117a167471e819d137d02f600b8ec70dee21d4407886d00ee22d44458109004a01c403680630916106c024853308862314364828b11a61b3c0e78e171b7a171c05e41cfa16e073c3a190f50f264be438a428b916a10fc4588443118a1b242c180170e5a169438580bda91a179430b4017905a009c00c8627002e50d42ec8913069a04fa00bc13f105a1bec32b80170872009403b802700320a2c46688c70da21bc4437887510ee208c407884709160fc422980bd116a12e497b88bd0a33149429a43f18b862302145d41702120364063807100da018c0b08df71c0a18a41248da91bf201049f583f10a32129414543f180da01c46fb829d0112018c2de8dbd0b8e50bc0ce84e71dc646dc41f8323064e16646fe870d07e120b600b802500ee23240b080270032115c3bd85e71b711dee038806d0c461dec3108e171b8637da3bdc98b025e23f2311c06d1c9a370c70443259182188c19288768bcb04fc03b831111dd04464168710802f009423e813f111e0444012813f00ee244c201847d018e01b400c8da9015a01b423e8da9098201c400b8df688c301b40388df700c619bc30d82430ef637d2145c28b0bc9044603b8025022204fa201c5d9069b505c201428b83920a7476884610eca053c1a6411181d2010404c847d0a02505c038806d00c6009c00c845708a61294446888f112e495430588911bee37d414585c90492381c0888df8851712fc86185dd0a7a15142ce86c512fa0c1446d828a912303540638890912f505c23e80270032114c44780d5018e515c448c5d92929223e2ae86fb286a515a446c0270032114c28080d5018e43a42ae81bd0df6515a00bc0270032114c25284db021201b40318e0328ae023c20f92551bea011c0e48017102e123a3bdc1c925d91cf6124888e8e3b15c40be45e5848637d21bec08b0112023406a806d004617946d38dad06fa05ea2f2c08b011e031c03680191b9202b425e8dee88bf0c8c9ca43ff80da37fc23b82491c1102f623c847d08fe00ec084807300e23bbc7dd8fed07fe) (q (ReplayFast.packedGroup 6 0x243c7fa548d812e5232a52c5bb03a2528e0d98388a9430eb41d38afaa93f0e9c1b6549da8c63b4aa4dc3a116753b4e2948ed2a93348ec2bc5497855a0acc33d5495855a09b2826d04d1d5e09e4802491b808a246aa47c2e9063552362138034886710cc25147d38fa60bf22b0c7e310ce15841b643b5854a0da41da548989f611caa42cc2107422f7aa41c3a707d552061738ed2a8fb12849ab4f3b9e7637ea3a8c6cf0ea244f2a1ec6eb28c61b125f6d43d17d951e6157864c97270e9c5c95477869604843625473819603241ef4e2388f6121c711546b8dda384aa33c6130d820c62a32c2eb05da00d2a31c2f128c5493e02c924e8a9b15342a086c4a8c70bcc01a50bb8d9e42ea088c6cf022151860349480a8bf0af4112545d8d4a14d25f6cbed07662ebaa2dc6ed0a5a0bcc36254598b0e0ddaa2bc6c3068d51061d08a18a87f2f8c1d98ba6a87b0eb41d38b9ea8732f1c60390af186d50de0ae9368a86b046408d86c497330b7c16e8b989b4b07346d254338b4e05742ac542f96660ecc59e542d96c6141c5af54258e361b12954c3bb2551505e1248650a82b1ba4326540b8d9e1b4c5ee54078cb22e22a02c0cb01920f829fac25724c609429f8c65b19954fb65ec86f0a7d71cd49b153e985620f829f2d3b906314efe22293bea7af0efc96053d5965a079c5c553d3845a0d2a9e1c35f08211c4ea0f8712a77f110c62951dd87a247741c353bb8a2a144c07043b582160ed21bec6e90d8a17c41be53b983e207f401a53b788e219529d6c52b273949ae2c5926b226644d29d5c5b70e414ea60fe831ea74f03bc1509160a727508c29c52eda5da1f3a9c8c445088631429bfc2dd026a0bfa8b3c36322cd240e127890304b14dd62218518a6a70fac995d39105fd373e39588bd09fe373a92cc07324b14c5e02a8146a62704d46e9530985ba50a2982c135207142ee85d86f4a6070ae43dc52ff8dc61c8a4bcc52b1ea1005e00b8978a5f714ac36252eda236159a897d12f0a313ec616d8fb0a5d70e349bf8388a5d319b474b52cf855a0e1a95fc875109e18aa2dfc5010b0e16fa95bc13511e54abe2c38724a5571b948eb48199032209a946c6d322aa146293ac01f0066114a938c05304a549ae2929404a4cf113430b432b97b20cac378526585ba1b4c1965257a4220e1a5ecc6cf0da61b445ec52558bda07cc30b525187120e2c04a9210a427024c04a838aa4230bd417b8034a4170efc20851e989a603dc28f51dd85721c8a8ebc72f077e1c928e5c6cf11cd46a636482f50bda1b128bcc23f0c2d45de37582230bce19a43264e1d8bce38728b5c66b0df9459e3358926a2bf0bbc1e78388a2af0bbc1e78386a28f1fcc1f750418cda51527e9c72b1fa537461c88dd10e5e41027a7cf4f060545160af8558a28704b4716513f8d820e1a894c5210de9225616e812d112a063a890c05d08a9447e2f681f30c25447637486c4a21f0bbc1e583868e9b1d34379510d87c20e1a863c70909a9383e2228e0ea17304d429b50b1826a385a83fc4430a6941a602f84569f7f088c7df505d826a39e282dc6df0d8941460978a00a09f1ac4359864a9eeb05f47ba838aa0830efc4485039a84a14ea81bc853101540d63708359068d40c62f086d91d3d407616e86d90e91404e30c8613089e4d4a806c39f22853fae375834a9fcb15cc3624fe183ce3d767ae90b29fbf39c41804fdd90561e440b34fd986b61bf27e9c6db0e413f1e02b80b29f8b0b7417e4435886610d2485c39112153f0e1c882ef07720e227dfc6eb111d3eee09c8e789f73015c0564fb785820a3a76ac6591da939e67648e789c5b0eb471643ed8f4e1fe41ca90ff070e05a41cf818d07da026416082929f63078c17e4faf8d7218427c3c16927053e0629881790aed3dfe1e78f7d8dce1c927bdd13f0a713de60fd828e9eeb05f4955489191221c927b7c2ef079a0e1a7b4d0ff1ecb0e1c0d5817c9ebb0b748eb4f5b81520a4a7acd33b2672225a7a9c139269d3d4637286c49bdf0e646f74abd82da2af270bce170de93d3e8a386f69e9b197c5af4f498cbe2afa79fc0dd07c13ce63f286cf26553cde1ab83449e6b0e644854f33822e0502796c3a127913c8e3958dce9e2f0eb49e44f0583560f7a781c0310042051a771c6cf1dc53bee36393b89df314ac01a4eefa3d21bd2771c13522ad3b7e36b83ad0e253b461e78ed09db31cbc3904ed18dce1ca2767d129251d3b1e1d391d922324a3a759d101228e476274fc2dd24ca449a745c3491cff06a408e817c9cf31bd46ddc86f0fa2208c6dd4e718d5a14da721d1d70ded38b63e991269c3b19a43084dd1877e374270dc52d022a15626ecc66d1bb1371e3338dc69bab0b446ea49e1827204d44f04e178ca621ba70ac03505ee384e29686c49c1f1494994911d0a69381e296815b26d1380e09c8135139d37e62c588809bef03bc9014df5825e455a6e8c72f1ba137be16882969bdb48444154de58cd2184a317c62f2165378e22782070c2d378657781391945377e0d080e09bbb445489349d9826a04e44ec4dd983f618626ebc1fb0c2537560fd82969ba73c8c29d4dd18cea1c9a6e7c6db0e49372627588829b870b4c14b4dbba27e14da6dcc6cf0da62cea6dac0ed24e11d9e14f87669b6715249df4da98dae45126d3c19722f136960cb915e8f7b) (ReplayFast.packedGroup 6 0x229aaf3c0d1019e229c1ec47478d7a1d1aaf2c0c50036438aaf1c2711cb9578672b86051cc555ee4a280d101a61a8c04b80950cf91e763ce88170925503e04b80950cfd4dbe04880952446229c1cc940ea44702540499222a65f0e649974409812a024c1ab840924470e441c54e19a36653c2705c09501260e4c9b74dad90ca488c4b849bb9b5a382c13c8e1893631b8c2f7957a92f725144dd897b0cb626c2aefd2a10cf9577622d92cb09a1576e019803105f15766018852f263e55242ba55d7872a0a0c158838d03560382aeac5e90062099c17b9337252a43fc27c81790945574e1338395017a574614a95cf81ea02b2ae6c3850d89572e1cd81f7051d57262d7925c8e270e9c389948282570b8c09582feab7b33b4ade8d9aab8f0afc33d55c589f249faae1c0f924c556c623e84832b61351623e8d44ab83161c9aa55bf8caa19baad8d5b11b2156f623e8d90ab77501c5c255b982121e4aadbc0ed01d635a2adad2190c9905560848154a35f1b4c8d78fc4a44b4894a875553897a03dcaa951e79ad6352c68191e71ab156ce1338acaab63361c02f95949adb0aa414e8d6cab5f0724ad6c29d042556ae0538296ab5333b4ad3c24319bd31fe65d868318fd435e26d90d72a1d56962608458ab47131c98e544f81d2543c255944eab431d8c04f559f844a093aacec19b11490b5607682d4ab370754a8d55998d6e1c1c0688ff507b1535636994d4ab2f014c91655958d9248b2ac9c65f193556461ab8346ab1f057c0178224ab1b326c32c8ca0818703bc061558b8dd60d3aac4c5ef0cf5561e0d0918aa99b0d7c6e7c3bf1b9e3c8c45e83910e5e5332ac2c363265d5336a66920aab0717bc34a867a9f6f0e8485783e904b63edaac0c72f07320f14997557f877e103aabed31f07ff0ffc2ba557b8d2a192aabcc0eb23e155de34a888aaaeb03e40de54bda97a00d29f0c4ff27c155ce34a8fd29fb31b847ec55718dca16e439254a3835a528aab7c6e30d2a1932ab6c52908650b8617082fe85870b0c8f8556b9fa64a9c45e55698b1650c2057c57f02f9013602680aeaacf0ecc172836a9fcb3f941c6471d84ce0e2c1c386c102461c7433f49b393663a12962c3532589559604a82b929b9515e35d9456915b13a4456556381ca01fa89dd0af074244eaa0fc22304a14a4e39794cb0e493e36a0f89649d133e340c28e889f274a4c35149b3830a3e224a0c1851f25248e4d9892303ce250206cc04304f203644be47af8f5e1da2ab0c0390139054e0878152aabf50d40a0555d83ba09b2aadc1ab07064bc2aacc41f0ac6124aaabc55f02f954ae307952aaaab077488942c3a3e60b0aaa9c4ed0a35554601c807caa9f032406e851aaa9b0b941b6554b95ee44045835549835a05ea061c2a101851efe0e582710f7d551e019803105f248320efc1df0cf9551630d81c90425550e25c851aaa83179c3338612aa7f013c0a3553d81f2070aa9dc61f26ee1eec42a8662aa73003ca9bc01510fd1a4e2758692aa6b021c12755338f062292a98c57f0b3e15daa22c0eb288a01faa97c1e31eb954b626c850caa57017c10452c786c207fca9583190e064b1c309552b8d82184aa94c393063d3f76097853a8be317c4237865090733f7429d459389ee128a0b9c59302e61e5441c55278a3e125c269551f872e547aa92c2d1017937962f48de4aa470e5c0ff951eaa4312842ba435186a24502a8fc3512589547607784dd22c5546e02f948ca6f712f49bd4743853a1d0a8c6c1a1012604048c65519837a06ec2c1840aaa2f03bc2865175834a45d28fec06523f9545631d90ceaa27129c1455511812a0ad4070550f89c2107c23141df84da077c33c550d823a1c72a85c19d02ad542607b84ed097a02b401084a2aa0f17a433d52afa55e1702a82c39f255d540e075807e8bff17fc90355018bde4cdaa7fc2df239553f688b818aa9f70e84a7854f9891a19e2a7bc49d263d53d609c9126a9e70b74a6854f185be0db2a77c169239153b623c90a28a4314848a854eb827214eaa74c1611c11539e36086b906951d2616f8748a9530b941d0832ca6670e54999548f84ce20b2a23d33704ce44fa3a2c1c90e8a11826eac3991ba9334e26d8cd2a4171cbc90540bd872a02f24bec0e712f94fee2bf94a8a33b0e4ca47518780d2511a2c8c0670b21451e0339186842f18949f9919d042d0b56241803f00f909f613e93fb228d0b3616a82cd01c1539602e910b02854e1e1cd93868d431b8c3508722a9c704e488054e187361c2aa6fc2ed0635537608091c4a9b7453ca6cd1172201477639182b923ba0e2c091817ca9af06e4a6554d5a6821bcaa69c2df29a304b447354cf8a4a04bc891c5372246453aa66c40f27c30acc9f054cb87920f1c070520b8722482a995d32b290553262c59134a98f19ec45a8654a98b024404b84d2a987024c04b857aa983116c96584cca97f0d24114834ea97b518ca3554bb8d761af409354b98f2e1e0c7ce40af81e202ba3b3c0e70ecd17b62f681f3043a0bc40f054b78d821ae41a454b586960d2410f83de8c8b19143624a03874e280aa59c1b307bd52c63758650a95f01740a354ad85e61f7aa42d485189d52ae2a4842ea5f71bb497d54a98b3a4e0aa1dd43b1bf52c2e28c8b0aa94f11cc2dd85589c271ba47094ff5812602541c6490fa076))))) (q (q (q (ReplayFast.packedGroup 6 0x68c72a565589d213acb138e64aca7152c732562fa3ea39a2af1c58f2bc558963308da2abc71984af1808b2c4a394aaf1cda31cc20aac0c98e5f1caa08bc11b8229034e39747368e571cd603ac01e84eb0e1e3e6c8fe883d08fe121424386911cca398c734861b21a157860758e5caacb537472e553bac2239b2a6ec22f1cbd163e0d28e548a230aa426b84fb09de13d43488e6b1cd2399c24380ed2536163c288477b88fe18843bd5493873645029bbc4d9083a123a42ac231047239744288e6c8ffb0854330c2351cbd0856a208e6d01f23964330924d042a3994a4990e524c6396c01080371cae57840e68854842b1ff4735924d1cc6198472c94411cda25ec07c806d0c4211dc20d84e708ca202c8cf9169103a3fcc72d82b9042a39440d191bd29ba13e47348e672c5e3974077952c842b3964a208e6d0c424934731847708361ff473584e708ca202c8b48ff31cb6202487a8661042a0c9c72f8e610482091c0d28e572aca397210ac2150022542a42ad2830c363fcc3d987ab1cbe07ac12395e28cc349347378e63288239b472c861f2b86395caf0953b26ee12043dd8e6910aa175c33096518dde1572a9dce572bc254eab27c2491cbd59362178472ac971214a86c473084a398aa49c4fd01f201b404a8ea10572398407091bd054e06847288e53064e3e743c3916929265432ab2c2b9012a03e403695651cd258d407056499cde137c077861b0532152c72880670336086472c82b51cb64fe441e86910e1e589e2a18e6a8433066c0338327233646848db87b5002208628cdc00b001a466a881c0ef05320aec15b8e591cb6585c72b8ff32206589ab23c08d039a4e3ab22c299055e0ac472c8e61039a0c9c10c87851f39494e728833f1cc147860af8e5085870a6c13882c324a64782983c19d0332394472993071ca9590e15d8cf1005e048cb2186c528d61ba41125643805e0aec31f9623044959064019623218242b4732861b0c6e11a423f8e6ca5734ae472f563f9cbe08a472b550daa1a395ab1ec47d0b8e39a2b1dc08d054a46829d2d20d274958de72f83391ca11ff69268e630b96150c73280f921b639a49318e570ffa58dab1cc47b2c6f5104736563583920a7407784ff09f239ac7338e55011e136c035962b2a1e202c8cf9169234208440ce8199064639449838e52ac6703e49e28da32c5658a601e9630aa27092c72e5037a48239aa3fec41b2c56136c23186050096106c40287fd2a26399c406875f1016214cb1596311b4640dcb1784f91cba58a4331563181da01fab14c61d1cde188472c82bd00e220343af919f12f6136c03580ef261e58a46d180f901c2064c0d291a1053e398281bd24d1cc6106c73788511cba08f481b562f848e397ab16c0ef0a2158ae23e84751b4649347315629811e399c0468e5b10a219d4737562784e20b1a9cbc3391cbd40de30e8e632bc211dc9cb90370cc558960d08e54ac470ccc72f5185811a4612b10d3951ca5585eb0e9616ac3f0054012561d81de0aa423e88ac90b3187c14e961b001a2162b0dc29d00d21dd4b0cc83d0d19585e6d1950d8482397a94dc08f09b21db24d4d2911cc2065c0cd8e532a1a394242cc68d2536084a428c2a10c3a136c42888590d19214615080ef13520b1c30e847b10a21a1433149a9854226a43e356139cba0a84077847d115a3964b0996158452397ab09ce5d2c2639b423e82a101de395c01e807f0eaa26a640889a8ac270a84077847d115a3964b08c2371cbd57fe15f871f2bfd583e72a87c92c1b0474b05ce53033252862a38e6aa90b00947325441849a397a7b1c625083613a42354cb1a6be53c2623c5cb0ab1306618c914100b6050a574ca5515d2327c60c94cf19612fa64f18685126126ce4d98ee497372c145cd868517572f5462383a118312e6e3428b1196222eac1d98be896230eb41d38b9a8a93152429f86c4960b28a457e8b0507662c42514d4a116060e845844a0b9406510451440d581aa0962501ca03141539de5f6948494ff0e5453f4e739ce609dc1388e769ce739cc1398f6296331a0c58c4a47950a291a4f2c5570d89278e4f189e514ce04d452f49e5825a04bc57949e393ca272409c89e296c304d45b056098e0a1bfc36385dd0ab9581e6d08d910c4a3562b02c0590d92569621395a4aa5b129ca9656038356049a6c9d6030c3e18846c956039ab618746aa51dfa3be1432b00c2a5240543fe2eb855ca0a30164aca4a7fa1fe06ac1c34a0593ba2b3409a8a7e9407280c5024a8593c2414454255ff8d8219cc1a655fd83c602f289cc52522721592585c68508862c2aa4cc5bb29320382afdc12302f557e607e92d493a7276c34189d297270eb45c955f7978e301c1d08c36a6c74d8c0a255f588fa11d471f55f3803e00cc22b55f183fe3792af7c525025e14daa06d0b3223242ba789c091012a5032785cf251dee3c4c78580ef0f7d57b606880cf07c64dba204c3f908113e367c688c8abd700a400d8142a933034c067809701265262995c091012a1c0c14a4ef584ee09cc77a521b87223fd248cce0b12313e3e04b809524353e0e35e86c10c953b7616f932a9b03195c23f8d809d033a047c181851db9383604a809305de43fa6d7c0d1018a0b626d5cf8f1dd526ee4dd8e0d1b5609c46d74e0d84e609dc706497b91a225eaaf4c3bf05a2) (ReplayFast.packedGroup 6 0x596a249c6610049119601f950c816f594c05b8e6f0052008c05d849301c2119472c879d0aae3952330c01508d5155e07187fd278a0d0eb1588ad1b4502de2ab84930d4633c405d811d023e048405b8e610686399c2ab861b25c6198473243438ce219d41a186c48cc300a401180bb0926038407180b71cc2119472c811d1ca61e7408384e1294201a4045819910fa1dcc191918107c60d9c4b845578052008c05d849301c2038c05b8e6108ca3964034811d1ca6022c090811f0f3a33c4386871b0e3e1b1473581990ce2399c27185630ee620ec2cd43438e360d0c1a64493892602dc73080bb2cba39a4b2c8da301d6397472a83fb232d124e05b8e610926397c19a960e8927135c2328e5900d20474729808b0f3a00743ba91a10eee45a48cf88170aae39bc24984f509da399473486252c3e033442f866089270474729808b0f3a135c2328e5900d21ddc40b8557092519868718da28927399c73784d701161e740348777102e1dd441e93570926158c73584fb1cca1894346449389ae00c400e84930922107425284551cc5155e26b84fd09fe13e47328e6b2ab2399a05bc4651cb201a408e8e5301161e740cb80b70b2e155c26b84fd09fe13e43bb8e651cd6399c40b95588aaf02dc08e8e5308ca3964090811f19e2155c30d86930cc2396a349c79d039a4b7a330c6732239155e05b85570b2e047472984651cb2047c090869300d233c42aa86c50ce627922abc0b70b2e0474729808b0f3a065c2328e5900d2047c09086930eee205c3309181020e33c47358da51cce158c4b883691cb619cc3628493083e155c7324da59ca601a433a89e59b4a396a349ccf10d2639ac27384e31cca399c42dc67113c91a4e67885531cca216c2708e668cc300c408f8121016e0474729819701161e742328e5900d2165c3b984d70d2639ac3db8cf10cc239942708e6710b6186c7f9967090b71a8c33887418e321b12330ccf10cc11a4e67884e71cca198697192828b2f008c01480bb01c6597407084f31cd102de08e8e53032e119472c879d004600a405d8e6f0cc2038cb2e80e11cd213bc2788e651cd6189438780b710b61a4a05bd65d1cd213c473584ed1cce158c05b883b0b2e16f487c8e548cc339bc08e8e53032e119472c806901161e7433091a1233e152c73286252a6e11aa330c11f023a13ac2748e6b22123992232d39708c9192627488551b46584c23e82330e82187473644658242047c0178cf1044a119473286338c821924362446599e2048408f802f044a18fc737861b023a394c3ce962f0cc2368c31984e92cba03ac7348e5d09da13c41198e671cd639b420f856308fe487423246338cc218cc6d1562f99e2048408f802f044a18fc7378023005202ec070962f1b46215407e8e68ac5f00a401180bb01c2038c090811f005e089408e8e530f3a18caa35c22d1cad18ce678863f1cde13a430d808b0dd21b143198e6d08fe583c3a0479d80520a6401180bb2c5e39bc017879d2c72089434b80e10c6e39b430d946b1cca0304b2c8da308fe11a472f8e55101a08a43af96331cad59663fe8e54acaf4f1472a56398f3a537472e829f2cad51ae3ce8cf128d6399cb1c962f1cdd58e601788cd0ce2516ab17d62f0f3951ae3ce96392cae0bcc67882ab054a39bc72d867328d558e6246879d053200bc11288cd261958be1509564abc725c473350f782ae43dca87464588fa58e46d1463f8c7e19123cece59054e398414e8e5d00521e7401189131ca91e7672c829d1cba0a9c73082992bc61e748ba8e548f3b0aa473784f91cce13f4732841f09fe39ac1518e5b054e3984060810706ce0e0c72985630f3a25c2af1c2a90d3639baaf0c7210d7219e2288c61f0552084c3dd881f0fde1442a89c61b0c8e217c73251c585664712900ce5b011a1db61389160842b45a42f940bbabc61db46d18215240239a4b2e96591cca58bc72c819301ba032426e926321c6395c010805308e6398c30d84810176452ca89476d842a480473496591cca037424184871cc639b486786352bc239ba10ad2011cd2085426e95e28b1f150c73240bba40239a4b2e962f1cb2022c05d8e53035206ac72882191cc1085672a92011cd259742c7962f1cb2064c10a81a1034a368c7298e6101160a9c3b6565d81da59722c7c61b0b1e59bc6d156718cea396ab37d6591cca037406484732cd30084871458f8c365964732819301ba163c239845b084a399c731808f2cd1163eb17858f1cb159b6046808f2cc2396ab34c03f23f95966b349658acd711d494e56699caa480473484db2c5e396410a81a1034a368c7298e6101da21a2a20d4411b45599e8fa8e54a403480472a458f854e163ab32c54b1ca1598e2f786750c99163e2c78e60acc319d473355e3abc639aab17c1931caa1ff40d081a7034a368c7298e6b1cc257840458e6f1cbe08dc11782291cda397472b80eb053e00f4b178e692cc247f427384e31cca399c323845aacc3121423f8e631cca191c868562f890e58bab2fc0eb2cbb39543fe8da2acb70a841645657ac463982b17c4dd23f9544ea898e6cabc7069c72a55e1acaa58bc7368e55034606840d28e511ca63984af18e5f1cb20924af08868ac5f064c06e80c92cb63964154861f2cae394472a81a1034a394c730808b064e21f4076962eacb7578cb2cce512caf)) (q (ReplayFast.packedGroup 6 0x217c73786250be602dc72880bb0fd6124c4d58323064e4ae473045f3816e394408382ad0562396c73083270be6542a3f5c85f1cde192c72e80b71ca2041c1b38f83056239841938fff0fd6542a7c1c64b1cba03fc31e8e6510be39bc31280b71ca202ec24989ab064e398472f83f70375217e3258e5d016e39440ce879d020e02ec15985972cda46dc1938e551cc20fec970468d8c4a0d32325d65f092702dc728819d0c7a39943ce834d0c4a18847378e6d2cda02dc728879d033a397c0e18e530246041c05d91b706460c9c72a86fb1cc20fe41b282bf07b2090ca94434da64a54e423541c38386124c7378023005202ec1598597069a03842cdc0ff1ca90d362498e6f016e39440ca808b0c7a3994033879d09ae13e427987771cce39a4406841f0c8a118a0e1ce5d2cbe02dc72881950f3a022c033834d0ede468c3258e590d1a397c1938e610646070c2cd8e5b0c9639640e6879d017609841b3864307b1166e05b8e5119e202ec0b494bb092639bc72e81c30d1a0c8c3258e59064e398442f8e6b2cbe06543ce808b00ce0d343bb883f0ede1e540838f830e1a166c2b196609f0702ec1f1867506ce578a42fc029004600c400e802f0e3e57fc70a83e2869b02dc728864b1cb21a341938e61064639740e184931cde05a431e8e650062007401180290176139c2708e6b1cce1c7c33a83e324220d32346ce5d038618f47328023005202ec42f8e5d2cbe1a326d6d2911cd5070eb2f84931cde192c72c80b71ca2065431e8e650f3a041c05d82bf0572398472d832706d2070c346817509ce136c2af8e6b1cd21a742e391c28927192c72c80b71ca2065431e8e650f3a189427484931b5a3974b2f9109064e48747304dad892618f4732864b1cb2189405b8e51055a591472d44938c7a39943258e590c4a02dc7288107004600a405d8f830926038cb2e965f135603847348e5d064e13c42768e611cbe39ac73383f724ee36b2249c63d1cca13a43258e590c4a02dc72881950116019c3ce87750eee45a44068492a21318f473284e9016e39440ca879d0116192c72c862510f93e0e31e8e6509d2192c72c8625016e39440ca808b0f3a0c8c43e89ab8c7a399405b8e51020e008c01480bb01c659740708e6909e213b473589ab1ccd192e31e8e65016e39440838023005200bc05d864b1f06038cb2e965f1cd239741579219238a48c411284ed1cde39ac19182331cce39b430e89aa9f0705a43258f83016e39440ca808b0c7a39943ce91091cde397c11b82351cda368c30e91f8a213022c05b8e51032a1e740b4864b1f06041c01782bd044a0c8c8db4f838c7a399405b802f09d239bc15e822505e64422325c64b2a751a3605b8e5101160654083879d236d192e0b4863d1cca02dc01180290176195c32582bd0d1a217e26b84db2cae0382346c0b70c7a05a432b864b057a165c30d80b71ca20654045863d1cca1e7472f823523f2368a325d4bb1f06192c35f81268c7b02dc728806722f633c442f863d1cb220ec72981950f3a022c91a8775107a191c737861b0d1948d642f863d1cb2088401180290176038cb2e80e109de39a241dc123024a18ca31ec0b71ca218f40ce96268c7b00c40148023003a02dc728883b064e39843ce885f0c3645ec90e83230176397c31e8e5d07ee0f6490888611cd259748c28e5b272a442629681268c7b02dc728883b1cbe0c9c730863d0c870fe472a463d90be48d431e86430f3a45ec30d80b71ca220ec1938e61243a0c8c018801d004600a401780bb19e2442291ac79d2cbe45ec42f861b230a396c05b8e5110760c9c73083231cde586c91a808b07ca588291ad65f2c360b2400694710f95487615882b71cba396cb2f9184a2f7217c41d8323016e3944018801d004600a401780bb19e2595472f8e551cde2334321863d1cb20c9c73082bf07f2442670a83d89b4b39849d78e5a945302dc7288023005202ec514485f8062217c2394081a1ea1d6c0404a29a54e040c7309219064e39624f2c3831cb525c63ce90ad1cb602348fe485f90760c8c05b8e51005e037c06682251cb20c9c7308e5f24da395241dc0b71ca21e74083883b09ae13ec27a84ef1cd6399c734819d011e59748db483b9076216e73480bb1caa4f1491a483bac4e597401884730c3614b405b8e510f3a041c678819d09ba46dc045919b1ca6396409186328f7f545473646618cc201fa349d5030cc3001410845f38f0a17ca2abd4dd1cb10e3e27d84f51cd6158c73341c38f2e1ed40e68121864e084205bc79d020e33c408e811f0242394c04580b72c1a155c73782b3057e0ae415e8e5d1cc2396c72c965f06d201a40e18e650aa639ac42d8e6712e2138c8bd41c3816e155c73782bd1cb2198415c8e5b039a1e7406582b31cba084c3108e6d057e39848b28e5f0646047472983692cbe047c1c780bb0486395c14882710f7e28a41f292c103863952330c0b70aae39bc15e8e59023a394c15f8e610572396c1b481cd0f3a4b722abc0b70aae397415682af1cb6396433087b30d26186c7f946938cc21ecc05b85571cba0abc72c82ad1cb60734a4280b701be490a330c11d1ca602dc2ab8e5d056239841568e5b06d20abc72c81cd0f3a4b5a2abd6532cb2368c032811d1ca602dcb2f960d0196022c3ce80bb09d21dd43e6855707ca06ec72a4557acbe) (q (ReplayFast.packedGroup 6 0x3944191960e80e3584c732400380060ad472d81c32cbe58549778e56800701c405d80031cd2463c733855708ca39922abc0031cd201c405d84ef01c200b44bd8e6d0c764b2a232c0031cd201c405d84651cd613c4070897b080e39bc73684f1038659646d1851f2c7a18f4a354465800639a40e180230176101c7378465083e1384150965f011e59646d180650eee205c288ce550bae145c252848e88cb1e1c0ce91e0800701c40e182c12cb2368c05d96111cda25ec24380e108ca1d0c73288511cde1db427f84f9044a39ac73383230f0e58dc87b950f000620343af81d088cb39b423284711cc911960e188510d2e39ba0e1c1c31cb9074623e9630838707442ab81c312f602ec30f86211cde39941599258838759646d1846500e201cc0e18e591cca11fc72f823b1cae072401e807f0eaa200c8be8213018211a2232c77b1cde25ec32b80bb08ca1e7472c864f0a2248540708e5b03860ac40468ff31cc21ed42a1965518d239aa3cec46512f602ec90c84711cca089c72b81c30f39119623285568f3b59646d1847f007a135c98a44658ef639bcb2c8da301760aa428892151cb6070c7f9917d0eaa119473284e90f391196b2c8da32c9659646d1846500fd1446154897b2cb2368c05d80df09ae070c3ce8e6510c213ec27a8e691cd6399c243929b0a2206640cf81cd1ca6398472d83830502072472b479d88fe189a3bdc97b2cb2368c05d80b7056639a4070965d09ae13f427c84ff1cca399c7359205011e202c8cf9169263200f472b82271cb21a6cb2c8da3017631a43bd8e6106460f841fd8e548f1310942168e631cce1204a9646618646192e19391e08c931374b1346459cca39643228e572c6a39bcb0e88510c91191614e806b2cba135cb0b8e6f09f213fc7338e6b011e107c322864b2342467c231464b804602ec0ce8e551ca21ff46d1950f101620348b4875f0c9619823b6ce6f09f2399c27f8e6b011e01acb2e84d703a6076c72b8e5b05361db43c393068e873974b2f874303a6076c72b92ef1cb51d0e27a8e6709f639ac27e8e6f2cbe008c11287872c4a121c3a14787833a067c929474380ca023c15084d71bee47f49e58037084a0762325c32302bd18fe22d86788c7b00f4150965f115a01fc72c875500e246ec05d82a1273222b472d95111cb1165e33a808f1ccd124e31a90cf064a19bc2188616880f0d0472a43439cb64f9c7294341820213cc8fa4215884a0c920e8d64f1cd9070e72a965f1cba597473480bb1cbe101c8cb41578fbe394a05bc1032389008e678863d1cca070c7298123024a008c27484e709c2136c7378e6b1cce39a433886c50e32171c0e84023804600a405d83411cd6055c10a8e6f09fe0384b2b8e5502ae0854737966d068239ac24985971cb218f473280b71ca2019c3ce802300521ff49f0962b1b4639743b88343101620348b4875f0d26053c04143438c7a39942cb8e592c5600a401182151cde0d0473593e11cba1ff46d187430c3602dc728879d00ce055c249966d0ee2543c4d48e66842b055c1a08e6b0046070c72982151cba48dc734863d1cca165c72c84930f3a39543fe8342842b18f473285971cb20d047358157004600a472a87fd245e368cb0e8e6882af165c72c863d1cca02dc728879d0c7e055c3258e6f0c4a086473082b1056e397472d91031fe639a43dd880d27e63d8c73390c91cc5055e06f85971cb20d04735863d1cca02dc7288107016a5974b2f8e691cba28a415982ad02ae39bc72d87870c4a0852325c5971cb202dc728879d020e0afc15c8e611cb6066c19392268c7f165c72c83411cd6070c72980b71ca21e7408385711cce023c31f864b1cde0afc730819b241d192e0e18e53068239ac2b88e670abe165c72c863d1cca18949fb463f81be0d0473580b71ca2041c05a965d2cbe39a472e8a2902ae1e04409863e8c93510473645978b2e395231fc1c31ca618f4732855f0ae221ac73345978b2e032c1a090368b2f0d0473581c31ca6049409180b71ca21e74083802f19e2124c2cb8e6f0c7e59b41128323236e066cb218e608b2f165c3248da30c7a3994a6e96128c9318f442a8e648be716f42854597868239ac01180291cd248bc72a4493804600a405d80e32cba03842788e688683124c72c83412cbe55921a0c1c31ca6161c2f98341064600bc2498e59057608946788125024618fc2cb8e5b011a39bc30d80b71ca2067431e8e6500ce1e7401187770c92203473488651cce463472a4597a72a474c3978ed68683124c72c85f3057602dc728819d0c7a39940e18e53024a048c3ce8107005e33c4a858789101a165c8db808d011e003c72d8e6708d6186c112867706821b122cbc63d1cca597c2cb89ab1cba1fac73745f38926396431e8e65004600a405d864b0be6038cb2e965f1cd239748e282af1cde26ac3f5c61d046639b22f9ce610be618f47328107016e3944325950b0f1220343c184931cb206740e18e530246019c3ce802f236e58ec0078e5b08d60ad430d9367044917ce325863d1cca041c05b8e512a161e2440684931cb206743ce822f0be63974231965f001e46da325c4931cb202dc728819d0c7a39943ce832329ba397472f965f046a08a42f98da31cae00f403f875f12e247f4406861b288517ce11b82351cda11fc6d144939caa192c72e863d1cca) (ReplayFast.packedGroup 6 0x394400180e32cb2368c046808b0172396c729845f22dd003e2cd80028017000c15a800301c659646d18065000e3944730819b001646843da8783001e3964193812100223d2a007c073000e3944730819b2cb2368c032800301c6002c4248755001e398c0e18037007a395c0e980030196031c06296591b46008c112861b006a52342128e67045a399443d8e6c8387001c7288e61033659646d180650006038c00588490eaa003c7318e551cbe4f1411482171cad002e73080071ca2000c0638023011a023c0068e5b1cce002c72b81d52a36398c007875522fa0484b0a8e58801f000cb2c8da302de595a005c00b000e3944730800f1cb20c9c23087b721ea3d2a007c00300e639549e296591b46023472d800f0002038c856861b1cbe08dc736848700fe1d543ae880310221f3442995130592199473786911e2e254a039ce61000601cc72c81c304c2398cb2b8023011a396c0ed808f1cce000c063951b1cae002c0008323000e3944b2c850129ba041410b87550efe3d2a10bd6591b46000c07180cd00fe58cc10b415182a245b48f842618006098415ac59b1cb9098600196570582000c07196591b461404241810504c21d743af87cd103e58b416485bd07ca06fa130d65902de368a0e1c0071ca2066c00180e32cb2368c03288490eaa216c0e1816f1cc5070e0038e51033659646d180650006038c4248755019a031c062802319e21404a6e81051cbe0cc419d81c31cae00f4b1991fd042f399424387be8387074c9d240738006001c728820b1cc2038c01180bb0dda21a41a78e5305de05ea003c0030b36594c72e81c31cb20a740038755100645f403982170c7a084c00a8466842f001c3aa880300e639740e18e59053a5964001917d004639a408284db08c6005410883230f9101ce003875503863964b2c8da308fa39a431e854700e639aa003c0230176057c72e81c31cb20c8ca50829d2cb2368c00184e71caa4f14b1581d10d26001c96c87ba82af000c07196591b4601941a6863d1cd211f40ab41c3804602ec9cb815e82af1dc400081d080e7139c40180032cb2368c234847d2cad00fe30d84688007000c10b8e65056a1192001c1571cd2117410b8e6500e6070c0018e59053a59646d1965f004602ec1308e5b071e398c01f848302de47f43aa808f001a45f4733821109ea0c8c9d7864b1cc10e3e1308e5b012a055c734845d042e399403981c30006396414e96591b46597c03280bb084a0e3c8d0808f1cce13d49d780e11cc20ae4b2482171cca023c73384f5219d0e3e1308e5b012a055c73482171cca01cc0e180bb071e11cc9d780e11cc20ae4b24438f8f6a59646d180650386597c22e80031cb20a7410b8e6509ea399c047876f0f2a13ec73593ef0f8e0b241f280df04c2396c05d84071cc2124438683e1269a0c8c1b383830422394c008838f02e912460e180031cb20a74b2f96591b46019422e82171cca13d4733808f0eee1fbc27e868f1cdd101e0e180031cb20a74b2f96591b46019422e82171cca13d4733808f0eee20fc27d8e6b27de1f1c27e8e6f05920f9438785991caa16f48ff426182ae39a422e82171cca070c0018e59053a59646d1965f00ca02ec04681cd230a4fe48d0861b0f8a20f48dc816f1cc6109494184731cde037c06182610d1e0f941d392791cc105be01f84832c61055e20382171cca13bc03996591b46070c0018e592cbe02ec2888627275e396c0ab861b21a2398c01f816f102a46e43da807b0c9e45920b7c2171cca13bc0ab861b08e610642cb8e671cde02ec288845d0046236c247855f094a4a240b78e6b033205f4729416f8b9a39520abc5971cce085c73284ef017601cc2888627275e396c0018e59039a11740e1829d00463fcc3d991a3102609841b3851b094a12442af816f02ad14462cb8e67011e085c73284ef08ba01cc0e180031cb20a74b2f80bb0a2246143308da48a23070c0018e59053a597c2cb8e67011e59646d1806508ba1ddc40b82171cca13bc30d847308321442330c45d0386000c72c829d2cbe008c05d866110f9189e730819f1cd6437472a4597842e399422d861b0006085c73281c30b2e398422e8e59053a597c10c96648b2f085c73284ef08ba01cc0e180031cb2597c05d93af1cb6116c30d96470aaf152c232c5431ca20674735445d89ae155c73584dd2cce39a215ad653042f165c01180bb042e0c8c8f08465042e0ad473096591b46070c0018e59053a1174734863d2cbe189c05d819d1cd6395472f963d2821193e19180230176053c8f0421788ba39a4b2c8da30386597c0018e59053a18f42038e6f0c4e11e473182171cce191627695428c7b18942038e6e8b2f139c7358557a4823952232c1c30006396414e965f08ca39bc274868c88cb11742038e6888bb11740e180031cb20a74b2c8da32cbe02ecb0e864508fa136c73786270c36119472d8095057203840378e510c7a165c2ab463d8336193c730446580063964b2c8da303860a7426d965f08fa189c30d961d1cde117432284651cc20afc31e864f1ca24b0c049960a8c9f06746d6463d8006396404684db2cb2368c23e81c3053a597c2abc0650ee111960018e59039a023426d96591b4611f40e1829d2cbe01943b884db2cb2368c23e81c30006396414e82b504221eec8be87552a06001c96c42b58336)))) (q (q (ReplayFast.packedGroup 6 0x9ccab04e6d80b25692735c0e728e90ff61f983fd0e15251e4a390749cd305847e582471bf9399ea4191db227939961ab88518e5e21421c2c3851eb6484241cc12f1071398e36e81130452504a730c5832495397e373915f05de0f3c7454e5d84463cda72dc6c9218539662c193429caf13cc0414e5587320b447bc4e538272062a728c45108ae01648744dad996e05b45784da581120194072915c9b4713cc28f47cb8f6a1f2c5364cf1986e04e455c4c298b6a30a42bc857503561aec3944bed97da30a638095e097db15e42ba92f10d761afc8eb8ed10e524e543404bdf8d2a4c325b6c49d2afa14c40a1805d00aa259a5b3c67f0cf229ee15c86a29483017422b481b903639cc73a4a2986a60512505d5db085d281613581e094070b7c18049fb8cda51324f2c24f05770aec11249ab8cda4cd24d4c16d2a992146428872492e30efc42891d68c4f0e7c31349558e5e0e44abf486785ca219a48ec5af11b714a49aa488983b621f635f94f682cb019c032816490f72224435c7f9290521a64aa913c90cb4e4462a844118e9217e16b841690b704b409a8aac850f03fca8c41c38bd2076c6e5896700ae0a1c0e148598e660e5c9e148558dc616a434fc69f0e4121463978411081e4f843914849910a1f8c4179152907f05ec0c081ad0ae920f602e8f0308ad206e04c8e731ec209e47b54817813209cc4874811803e00bc0a1480b81964ac23fec02f006649d480984568fdf017494b47eb8cd63f623efca050f8b1f14097813913f51f16520812d16d91efe07980b08f6f517437a479d8e6a3bca3c4c0f91d411e1e37187248f07497c392477b835e0aec1ec477787420ecc614477189da128a0e8c1d109b651420e0c1a50382032c1ec476f82363be23b6c39504ce57547b4475986c24e1a1ffc3ff0f851d0e079870f80aa02b2349c6cb28ca1b12348cbed17bd1a3e33f829509f24742003c0070d1e197c32e8cc48d1f4fc4663468d806609b415c813e8cc3099c1ca82948c9f0d5c1a4464b9f8a44ac76f46498736519418f46438e021352313c25b06d5165e2cb86268c7b419482383691f49189e3678cb68b370e6c0fb92c48b330f149604597895a32aa2c7c12f026a29ea2abc557025e04d45404557959e04b45b7451189222b1c0968b66892304bc09a8a78891718ec22d4467812e13dc9ef400d801a3ab474d82711d4d1196577812d171511867bb8f2502c2389a203cc790d0632b21c7d367080e0e3a22fc391082111760d09574880f52dc0d0840708221bfca2d818105de4d9a203c7070722516c0c0438f85de52b21a8c6bb0d860d221a6ce7f26cd0d0e2f785e90cdd0cee399944d206a08cc2074331834206f2164c2a323090b0e08190da856b04e48a6853a84c3160410bc6cb29c1084e25086788423099c33f41db893a19fa0e1c0ab01ee44420abc701099a466426940c78d821ae41a340c18e122444190811900aa050a05dc1fb1bc902e626e819f1091020e15f93e280e70514a1d4071822e05f2011ca0314160eb41d98a0c802304241938744801b003481f82772005003613c82731ff5002e1cb8350800f122c48e8c70800b1a8c27c867e8007125c98640019caa000400180ff1cba0a7c730829b1cb60a84737829d1cb20304b2c8da3000a59043aa4005800603fc72e80051cca000414e8e592c6658fa002c001053e398414d8e5b054239bc14e8e592c464302000c003000200147328e550c924f12002c00309b6595a000c0011cb2002c00180e3019659646d180650176397c72a833304520fe407f8e57280a0f6472e8005000e003c1b2800d1fa63994b1987552c824802007c2e92a510036003800b0002396400280032cb2368c72a80ff1cba397c19983f9280a08a472b80e300ca0d947e990c12401001e0058e551cbe0fe491e4005acb2368c0038e511cbe0ccc0018e5507f203fc9e2819d1cd6231c2ab80711cdd00060058e5f0c8659646d180bb0002395c0e4800301c6032c00580050eaa45f41088323001a46ec0078e5d0586396c10980071ca200449ca9187032a394a006c0011cae0724002875522fa084472f800b0006038cb2c8da300ca193c72a884907f20032002c0011cae0724b2c8da3007a002c0038e510006038c0668cf100fe397c72a93c501fe05bc0e884871cba398c7328e6d0aae1094867853f0c3618e49c793a32335000600180c72cb2368c0118e55278a01cc3aa816f1cc600043dd9169101a0014046808f1cb6566c7334005acb2368c00180071ca239549e280e31f3639ac2a18e6508fa4a140e84001800659646d180011caa4f14039875502de398c02f8005103603fc72e8e5f01c6084c108861b0c9e090c0ab8e6d1cca21643c492831cdd0016b2c8da302de398c00180c7018a008c0e38005006a07442128e6480e7002cb2c8da3000e39440008e5f1caa0fe400180e300ca008c8be800d1092193c0ca916506850036046808b001a396c729845f0421000600180e3001e397405c83e50eb2000c07196591b4601ec041800100e502e60078e5d0016001c7288003019659646d180bb002201cc0ca819d1ca639ac72a93c501061d548be85571cca587473788c70e3e0c8c1ef916513c9020e00180071ca239549e2819d1cd6038cb2c8da3010658ac2c74073801e39740038e512cb251846d14011800e) (ReplayFast.packedGroup 6 0x1c241cc8bab026615741ad94b52bf612743e1449988860ad2099c5e50932122c3848395175616c42d6859d0b0e0ca42c7886b07361a440a28399037e161c09983950e121c0c7ec835b146e50ec2248239068a1f94a3990e28fcb3a0c02880850522098ca4c4691990a32045628c7716ca314c221919b0b811796245859d2ca11266245859d0aba1c241ca85290bca00c42f5849922da19b468645e5891616742c381330e120e545d585b10652163c376852929860e642f2946306b652d22f2c2071355122e2f285290e1215d4194839527064c049b486ed10d60e6c38187e5068a122c37e93550d2121ee79c8ff28fcb0ca4384886b07361f92319c7070c660d3a3f2c5290aea0d6c24e8691946e2d8c2ab8c751cf232222f2c329072a1c249c193010dda1c1c0d595fb1da617bc751458f8a521c2438387030b5e57248e18b8286530e541cc87090e060ca42d78f3b0a650ca61cd8395073209bc19487e50b1e17941d083a7153257dc09c8e790d222edc15a84390886376458845e584de0e641ca839b0652163c16f87e50a521c241f587f30fee1f443f1884705fe53c40b493fb0aee161c2e085e502722b8443d8a908bcb326443d8bc08b1f1f941378399072a0e6c19483db0b1e2cec1d385e514e62cd40a28ba513d517965398b350ab605141b2888513d5163e3f2826f07320e541cd832907424f243f2826f07320e541cd832907b6163c5b98b8f0ab6051454281bf0bc9163e3f2826f07320e541cd832907420f6c0a2858f0ab627fc54189e116e1163e1cd81450fca09bc1cc839506520e841ed81bf11b227dc5b4858f1dcd23661cd81450fca09bc1cc839510d60ca41d083db0e122eac2f288d91eaa272c4f987e50a5257047c649cb87420b940b094831bfa1fcc04387e31d0e527a46cc5e50dae0e8446e88d91396520c3898f551cd21fdc0a78fc1108e3d2c2e147e584de0e641ca839b06520f6c3f28b5b166629dc5a683b314ea2d642ad814513de2e960df8c1494eb0e6c1cc87e516662d6c137839506521b5c1d9870922621bd42c3886f27061f8ca7749e186ca22160978f1c8fcb09bc1cc839507360ca4294870914ea09bc1cc839507360ca416f87e5175e2a245d3855b02722ea4442858728321702442c39910d6236c5d247e58e1222149c18169073609bc1cc839506521f9461b8ab913c233c6a6c8e528fcb0e648e487e5222a2ad48808bef90b604e450e4885873609bc1cc8395065216744424b918272273a442c587073222146264a218bd219b46eb488585be0ecc89a8887108e22143e882ff10b617045104a7594ea2a247dd8ba694eb1b4c37a8f4310de21b467887e3216e0ecc8e4917b22690ca63848bab06522fbc5c886d717c62cf454d813905ba051450694d1224e2c3c3ea855b17c22f9c0df916f1dca1bec778432987b60ca450c8b4914ea2cfc59883ad028a06fc4f68c15825e3b9a5d0caa9180e3eec6104a1987b605140df91871d960d9437d91dd174230545fc8a1923c3449c778916f0fa947768c38ee7238b0eb45ce516f8f1e211c0b384870b853b2e0df8ee486530f6c2ad836506522cc45ca9185173d0ca61948b491e2e2d1a194c14505ba461c7658f1d06520eb48b78c20a30f3f3c54e813513993f3e09c812d141d3f366018aa502722d1243dc87b11913eb609c8edc9bbb37743d14f3b8dca1c940d587828837008c7e54121853a07243e5812080973f347e78dfb1f5a3f4479d841b00960742741c2cb05a652624c6c0172939253e8568225057a541a435c395230e21ac252866d1d0521ae8c384a5072a0e6438487070e06253c6518c33180617a47418b830cae1bdc652886b10f1253e4c68395129e30748c2cfbb1549253e4c6894f18e24614577494f931a461c34184a5072a0e6438487070e0609bc0fd8de50bd23a0c32b82df0a522e0c30b910b24ea253c8b6948d006e3eec7218ab515d62bc436883a71d8e1d3414d9206a38719c42ba51a388720ad27c3d423060126361cd8b8b073626345b74b838a5216bc29986e50e4a3d440d595fa931b461c1cd85e9094a0e541cc87091d06195c37b886f10da21dc3f18823216e211c0fd8de50c2e10e429a86ad131a2d462d786e517563a8a4c6cb57168a2e344c68f87293d26362c3859d0b822d0c5a8898d17053a0e2f486131a1a3a0a8cdd12d29d546365728b8519363eec66351878d060e6c1ca8ae5182e2e1464d8c6b230b10fc15a4bab8a8e4c049c14b1196222eaa8bdc16926b53fce1d394f09e933d245724785aa9a0dac0a987851fe545d62db93c6a2df239c5a4516d907e15ea8aec1230301454e1d991349caf040472b4121854e0482895d5e926dd442623d95f489331264aec471d872a1c72881c3992b0943de70594cca1a3137ca8b4767832e1d9a860c4a726ed368e24396288f13040c6d1406d80da1e223bdc4db2cd50cfe19f877aa07f068c8cb5037819e5662801c3572b013ffe2f7956e9ff70394aa84f858072558a7c1c2b122e917c637485f09ef313b49bd4ea78b063a9a42ac72d10a9060e0d481829ed719b49634f6981ee568a7b1c3d123b93d8627b94a49eb70bcca3b4f4b89be4e9a77cc3c726053b4636594809d5b1bb4a194ea78e6a3e1274dc4ef2471224e44988a49ceb0e4492840d581aa095a739c0f32639054e0ca81529cdf)) (q (ReplayFast.packedGroup 6 0x211c2e085870e4a307a004c9f1053e180c17086f50d4e0bfc3ea87a5108e062c0c8932d0b82170c0cb84dd096639ac00480d885c321bc43b87a10fa2211c0c882e10b8612cc06c495d93e20a7c1ca826f0dee3d3c43788770f42211c0c581910b82170c0cb804301ce1374259895d110527b65c98bf886e3281c03c813307360e641d183950e060dc44f689f513ee27bc0b6818b0f4e1e9442587f729060fac500839f0dca4aba438c5870b810dc6542807907362dfc50383a302ca0e6c0998b7882cb05b48a787a30f3e1e9c438878d223646cc42586f50dee05940b385c10b861a94353848701da16342c4856b06da0dc404784a92c01284e0d295708c67060409280310c650e8e1d18a13073627f2509c39b0aad281e1cd8a808c671bb48ae817f1cfe03740d69437035618cc23949f992823a4a42dc85b143922ee246825b25290e8e1cc83a307362a0a3e2c3a714b9141642187f30a0a0faa313c7030d2a1e6c31395888a4302ec7a44505aa0a1702245c847255d0e9632f865d15b602ec56e43a3957209bc587848b0a0a14841d18f49136d0e8e1d18f490ded0e8e1d283a310de21dc43c87e30f1e211c3fc889702ca170c2e087c507dd14862828135161e122c55c826f0a421b4437a8eef10de21e43f187f9112e0fac1d183a50da21bd443b878f02ca211c2e185c10f8b03bc26e91608a4302ec566450593be122e5878ab9026609bc096850513f2284c55c8b0f027204b4516839907361c0c24580bb0f89122e32e91510a4226dc43c8587073e1fe45038f7d0915141651882df0cbe1bdc72189b710de21dc43c81e507460e943d087e3108e1fe499685c307de141428491ad22c24cc40b688ba961f01e45278079025a2b7a55cc395230e2a161ca839b1689284e1cc839507362a14544807906461c0c5098aa1216621dc9e48f17108e0e7c55c8aa894270e641ca839b150a2a2419180790e06284c5a190b327923c5c43b839f161e2782509c399072a0e6c5428a89064601e4381812d142642cc9e48877073e008c587c847157355c437285c10b0e1e0a544ca9b167a04b45064a8587320e6c7968a83956a2fbc5ab42a38546073412f4a5d87d6476c8ec4a47950a291c569812d16e5293636086bf1477056c0934a2797f61a0c60b4a1f8d0630b250bc13919e1283e34c930c93ff05b4976910093572cc454381391729258e02f923291df159491548b9a73e4982348c1ef03f200d22b2c6910aca2ae2388d10b295d15961d98a888923144451d813913e90f9e5a789ef299e2d321d8c3b1230e27b21d8c12d025e2cfa1d7c16d025a29d203cc13307360e542ad8a1f07ce01e454083af15b211945688ae1154d0ebe7339185153901e61f38a1f0ab60e6c099839500f20ebc4f68e6713fd0ebe1d783b1168e289c5a043b1a99e399c5bd43af96e2399c59f4079892204b476e88b922860ebc1d88079180a25645ff86cf0dea472c777886f10da21dc35682e30f4220bc85b878f0322058c0738591236e50c4272856480f30ec41d79143025a3b7473c8ec912c62fdc60688f3104220ac85b87910fae059c0b1812b00f216448db871109ca44e245cc12d150627c41f58c0d0fe621ee41188f2892312442328139230e21ec0b68a3a8923124452294ff141d124673c8a4d142e23cc16f816d104246cca4f43e7943e156c099839b072a0e643848703092223bc4d581391cf2297437285a50e4a0e7c09c8e7902660e545878c5f181a0ad488084430f9e1f543e88caf23661e943f9928f03220f9c12d8099058222e2587c1391bda23ca52eca5d1842533c65c49ab961e0e7c96089ab180e536c64a4b0f94862a0e09689f1180a536c64949f187d61fcc3fa87d110e24d22477cb6f150623bc2328a85025e228c37285a50e421c944fa89ed13e20afc1cf816d161e2d241eb89eb2a9a44648594b0f8a4a14d4414887722a22c3a5a4c439087e27cc9dd85dd25161352541ca83169227b45a086e50b4a1c94af7839f1bd92a0e2de8b4b0dca1694392839f15062deca6789fe96972df4a678a0095072a0c2cb8b54950723cc0b68821105246cc43b934706d912461cd8a810736156c50f8133072a1c0c2488ad3153a2b4437285a50e421c941cf8a8316962d569a086f496971b44587c6950fbd2a0e2568f42892316f45418ad913ae2a7c2cb84911e852a0e5419185154d2a0e5708a8308c92b868a688f2950739e409a89de943f156c099839b072a0e641378a1f15062ab455b8a7720ba273a541c70315c22a0c7dd8c2f143a30dc5f1812d0dca169439282df02da44041cf91b495c3156c5a78b5b169a2d644f78b4b0dca169439095ef105221dc8a8869516a92a0e2ad8703187e30d42328c4f161e23cc37285a50e4a05b4410839f1c31287e1cc839b15060e541378a1f169e2d345ac89ef144f04bc9c24a1f9506287c61f8c35161e533c5134a1f95061b3c5708a1f143a2834599c5250272448a570c12d1e8639e45f14a83955e2ab455b8a771dc6273a53ad4fd220129ce1d683a716612786a4d8b4893972cf48e48b32935704b4523446588ca296246cd311014122168198857209521ae1d0954c8fcb3d345c54691874e0e8454c45e5985610fc612448b89162b4ca418aac891704b4523948314390ca677894e91ebd04ce24585b10b3a0e54194858f0dda) (q (ReplayFast.packedGroup 6 0x23414d91a0874b040c28f437184ce541a170c6bd0d82193203bc4d100ee1332107c20f190a1a1c594420f8d0a2c6209dc6850d062c5a099c4f9231104c6373859f0a1d04ae0fd8dca80f317dc0f0400980f20024577813300f2002465a812b001201e4137816d21dd04ae2c8812b027200240998079072a394c3d19115104a23cca718c0c8257002409980790b220e546498c05075e0024522807985c2164403c839b072a0e6429c83a502561b7c38181bf028a04c40968ee506b604ec1d78b952286449c1f38c068277533c95b88230a0a2862098ca430272149429b882b0f4e453c50a412b874a14e403c8703072a0e6c09586df05c216441cc826f037e0514288813113aa27344ee89d10a4a1b64570813b06e2208441587d9236640743eb94a9215e17847e2820f240d0dc6292851920fe10e46ec89da82630b74a148acd153a1b641d0837107d64d4c3e987e30fea1fdc09890af0fba211ca5485c1041e17fc2b04511959e277ca1482df150e461c36643718fe614141b843a585c204cc03c8395073616441cc83a5153e0b7c56381bf028a275c09a93531dca0e841ad8a8e874b0e541cd82e10b2201e40998399074a2ffc0df814509221444366c35b1dc90e961cd8395028a164409c82e1073201e40df81331dca0d6c37d83a50d9a302a29cc13300f20e541cd8591073214e456a8c8d1812316424c86cd195114e629c8aa1180204e40df81451dca0d6c5cc85e58c4e0bfa29cc53915922764570453982da2ccc53a812d14790b862c8807902660e541cc870905c22f9c61c8ab102da30c4a7181390a4a1f3c3ea911b0f4a20a4994933b0a72123404c843909a61792170c133073216441ca82e1155e2f94617875318761264611475385c204cc1cc8395001230fc6178be5155e1644366d1a31bb10b86170839918650b861378399072a0e6c2c882e11c062b82170ca8911e620ac41187911086283498486cd10561e9c3eb8e0322020c0c1708a9a8d9b4adc5c888f28c4f508c4794591872a0e6c0998a07168a2de45b794cf13f90e8e5a78a7702da2cf20b2c4730ab104ae004807902660e6c38186e902560e8c5c08b7b02ca161c2c58f0d171d05961cd800902560e541d18b4702ca04cc5bd816d07322d643a98b4716b21ba4381839f074e3c245c743a38732002409583a318950f9e3e885048747164403c8009026604ac0b286e9072a0e8c6098c0d180a21ec3f9884307ce30349b98ba087cf1c0c1f5839f1e110e8e88087d50f4a062c0b68cb482570e8c0b2812b07ce536c1f3859182ca04b409c8a4282570f9c0b283a300f20e541cc8beb1f9e3044601934f11e620ac41187f90f221e9c3eb8843142a0fac1f78163032204ac89385c1053e039c2c843e787360e545a2816502660e6c1cc83e7073605941d187030fd605b431389eb299e2cd2313c3a10fc221aa1d1c70302ca01e4099839b072a0e643f5866b017606fc0a2849107460e945a08b7516ba2cdc4fa83a11de20fac8b787f6874b0e946048bf1142247845cb43a585be44043e887f30a22189c24c83a51761189e5e483a107d5144616f8bbf074b0e849a943a387360e541cc8be5169e308c4ae8499185d0596004813307360e541cc870302ca2a7c56c8aaf14f20b7c3f58a8f13ae0e84288935282cb002457787030fd605921b8ca9d29062b4a0b2c39b15020e641ca839b02ca277c1b88a8726122a721b8c2df28522a341d0855726a5059654d8a7705be29dc4e79429155900261d2816506e200241d1889f0cba197c31386cc92bb02ec61d46cd87323122313c39901763112290c6e5084a45d423943a586e2002416f83a300f204cc38191010f9e446c8d983a50a42189c75991490d4a1b34368859702da0db499885670ad60e7c12d8587091a1c9494f8cbe8c4f059432e870302660e8c1b88009074a148488087d710f21f3c8d9911b05be01e47a1913d0d4a1b342cb816d06da159c1cf85870e4a189c65f4521a2021f443f987d710f21f5442387a5227a062c1f58f430b820e7c36685870e4a36b21d2c3710746002488087d710f2059403c8521074a1bda290c3710746002488087d710f21f440b28703227a3d0c37b91510d9a14842828aec82cb0dc400483a302661c0c4ae8165138e27c488087d10fe62a2c1f586ed22021f54423839f074e4abc56049f1a2021f443f987d5108e1e9438183eb2906453c1cf8bb118c21bb4957416582660e644ae800907462aac61181651435257603c8399184a0dc400482df074604cc4ae89f702da27c24fbc079157525764ae83710746002416f813313e3165c473495d86e20e8c00491010f9e46cc16f836d073e3fcc998911b12ba01e4381825b18ce1b9439285870ad227be246929492bb01e463180790732310c1b88009074601e488087d710f23b5465e83710746002488087cf236601e40998adf0c4e05b4655462785be53ec7f98bcf0c4e330a46cc191053e12ce4be919114d900261ca807900123042170ca0d02ce058c0c581910b8603b401e8f9d09662362004c399072a2fac099839506e20e8c3818009153e27c41cf82e111ce0bfc36686cf0faa122c55442e18d4e0b7437a8a8710ee1bb442385c126e6161c3928aa880130dc41d1800907de3bbc3f986a7283500264f8839f072a1c0c4ae80091c2e0c0c36686cf0faa) (ReplayFast.packedGroup 6 0x99c5038c5d22ae31bc29290311769098655d8a8f18d62afc51882e90e562ae454d826104ce31741f6882b2bdd25e62fa8978888b11145154abb984e2aec63845338b0214ca55dcc6b151e2afc7dd8b5f07262aec5da915704ce2a6a55dd3c9073e523c54d4ab98d063142420c12d10812ac697885788c0317ec30086ae951f2a3c48e8a6c951721ac857816904b62222500c6e715151aee2cf8581093a28049aa857903b61aecaad850e955f0e7ca784aab8bde531a554c16d2bde4d64aa64aa184b619ea547cc55151e2fd254fcc6b15371a145894a8f98ba2afca678a309517005c1e28e64950f0d741cb82d103ee2a1a433c8670bfa1462544c2231ffd0db643787e3157a0db2543c33f04b246ac20b4a858732105a541c69b1fa529e62f786950d0129d6852909f0ac63ea2536cc510d0631aa531c267227e0842530ca3d070653da51ec49d03b619f42f79290943b4d5435f8581093a076caad85789437315c9df8c6c9433005c2b29521006928062bf859f0d7e1ae42ba86711401284600b9246941b07fc99a4a078d2a5402500c59f274127de00b93e48b23005c0f893b90bea16424fac3d10d3a1c8a4f8c6e52706231475149eb8d2a3b5a154d1370b8505460758150851b0aa414649dd840a519a4edc205052d275e25187ea93a3160c9f5414d9b7e37a46d88e211c4a053471449cfa16e454a0a7c14f033e50224e6c55f0945271e8b086872405269e2ce8ea2816b02d403e49718e5a4bfa4aec6cb1b79245e2f092be91df509c35f9354915b09ac1c6487b87220efc909897090772c9c3438c829043532c42845038a063934a7690a68feb08b4adf47eb8cf219fc15c955c8a07140c8848e448fc32fd42838bfa8fbb1b248d48e148f333a3c0c28eec8f2f4b4c224477d8126377a061c4df01851de63bc8eb701de3aa23bcc0e701d2414a3b9c2711d291d9e00482968ea70f6476c83e28e4f53ac09c8f868e33033c70583de8bff0e541c345bfa5f652f22c8c6c50acb14c429780348aab03fc1fd82d88a733fbc7f486251f7914469de94af0c2d13a63368fd88833084427c933687cf42b433d4369872a099c149433f8736245a193c1611b490a963bd931b25e50a6e0d583812bf50a3607288ac84bb032406e851e839b23bc2b28aa8838344442df9354827b039c91040d78aae277c09c89fc80df137c6fb40679dea000200ccf25233a0064033839b072e01bc19193610a723adc9808fa3030a3f449808fa3034643b440581bb1c4e4f6407180ff2086414c3b38e6f20c61d9419f87b522ca409a037c067072e0e6c381919d00323c94037811f063a14e475b80d7035e151c93040d7a6023e8c0c2810b20c6065c06b9181027a410c3b38369054a414c1138799204d04f69808fa301160a0445a93d90572414c8138299210a039c034877309d6151c84040d7a6023e8c8318197255a05c4821856527b20ae439385550e4501be1f3801880cf3c948ce801926023e8c037914106420c6c9ff82ed00ce414c8d38281044e3adc8219027008206140e6806901ae10649dc40d78216022c39f8797255a035a033d14106360bb400c806701af418c0d7815e80cf0c6c176832122823c948ce801926023e8c48b85391d6e06143b3904327b2036c0af401980ce00642c883208033006482980671fa23ddc8ce870307360e5c1468f950f62401c18e9361003a389c23086bd25ea3e8c06b9063034a0f6c0e085cb0f05035eabc8755237603ac6ed9027116a410c0e5827104b9006603380911fa23ddc8ce8f25234e401c190831d26c21c0c1cd83971f2a1af436082eb0f62006402c949508c241b430b9043276a418c0508b110c0a269c8418233204d028639193e10e49019e7e8919d1e4a3adc033900706420c749b0839b072e0bb417592f51f4606140509053292a410c13b8a6114c629941d093b520c502867928eb71fa24674033831d05da4bd47d181850d7a1b0c190839707364d848038f7705f609e42888a6114c629942ff83a1034a418a033c1f71e4a3f447bb919d00ce414c14082272086409c05080d7134e418a06bc1a507f60ac47c183d905ce1b9c1a540a1847a1182033cf251d6e01040448fd11eee467417d82c101ce019c0ea88b527b2444c15c90270196036c14c9063210a066c19380a11f46061406b85ff037a0e5c39a840e81af0424940917e81433f447928f770212467497e817f06360e5c2ff914709ca13ac38c40679d6e3c947e8919d05f6410c09e81851f464bd40d0812306360e5c2ff80d7208609cc792804101ce1d9405084a505f63f4409e81851f46467497a812306361c240d0817f024a00c400e8f7700ce1d4c83a877909d20a6c0ce90810ae241f4985906d0c1a1152274c31b072e3ddc8ce8d750d8a516c274477989ce138438cd0810ae241f2274d04300ce1de4831819b160a58ec27484e7210a1c648404779ab8e0f623a9c123024a00c400e8d750ea641f4978930b291213ec836883b25c618e422a860d28291d4e22d86cd8bde152206bd1b90d9a035c71346cd834246fa2ffd1bf08c104f613980e71e4a01047bb8109013a1d943be813d2b86118229cc0570a7202aa2c8c0570a7207dc055453981e63f42288c10901ce01046ba813d0ef21df43bf8765013a09cc82188b52aaa409c97c906287cf057c0d18fd08537)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x205e36994f28ffb0b0440b42a7803e1ff210cc2a7043136a624395b09b4b1c0c9b14b41a4262d02666c3951999360602e92a29a1b029c6e14cf19b7a1352666ca7f221932fe8498e3508f2423a287c6c30a1e54c265ec443088228ca65cc6cb0fde4ea494b471981a21c62657c2e70dd60d4c111834b0d96056c9d68adc995307f402e8320959b0ba436592970fde07f400743d187a60f445664b3f84420b623dcc7b90b6e2cfa64ccc1b0cb2305a64accc90cb2333242fc72d06ba217a646cc450cb2312242fc6e310aa217a4e3c6d3138d320e22493ce990332ec32c8cbc98df1f945e9865917ad31b66368bc289e313c4279875298db3eec54a4c6785ba2e72631c6bf0d821ae409381b1035e1c92630c5b924b92f4636986d117a1080e10180a3052d27761cd89dc87470e8c4e54149853606ac0a4831a971f0bac5c74c5f85ba316a600cc01051d316e09c903887771bbc1dd450f8b3e143a256c4ad2815143e14d850e92e736044b98e370902390262cce231c4e11fc83a4c578d923982627c1450001310e96085a51d4e2cfa61fc51916f12cd62bf916c90bf21444108b3510bd30e632f8cc8986b10fc6414c31aa0e4a54617c69b094530aea1a8142866709641998252984b16942ee4c238cae4ad2604c68716c52dce6048c2096e307fc96247e58fca1bb4364897b0cae17a499a92b51826375c88f8c2116e22dcc21482ef0fd5308610081f30069305608d94ae957b113455e440b88161772609c6c90bd2516a606d1550a69301e2128c06981310943084c078c224a643094c019f720a4a5fcc44d0c212b6630c844d15b12fde37383d70b561c924e3c6f510f21fe443b88470b82170c77783eb09ba03bc0cf829f138d2fce2bf870a97e302641494bef819203342dd4be387aa03825dbc3cb079a0382544c05f24e11f963778a890cbe2edc55f86cf14622f8c3f2859b15352f9e08b818097c704b43018e1697c30bbc1dc8e8b1f852f7e3428a6e97931a145974a898dde001c32b8a51151233245728c9b025e1bbc8c693850d960b9c65685ef1da52f060dc835717670b5c206445f8772117a5aec5ef16b92e8e1dc83571f7d2af657685be950f2b9464d8fbb170922261ca944687770db44248391077625ec0038a6d153e0b4444448e786ba4674174910503e207f436585ef0ede44721bec52b06f922060dc885e905b045c0a143bb87762a7a1eec4a104210eee5da8261176e2e8c43787d110920db453683bb11022d7a1ddc26727360e44174882d14fe0e7c1dd8acd07ba125ca00488984ce02f4a8085ef0cfe4e6c0fc869709362ca45a0488185ba0bf4433c1e32a4921266138bb71e2e2ed23c2c3b32992162c0b688488ea3069485e81bc8c03149443345fb85a254d46f7436d98e231545fa836d176e31ac5da85fb17ea0db45db8bb505ca1b3c55f8b5f027245222fdc7e527a20ecc17286cf0dea239c3a8886f10da04d43f187d90f0a49921b6cc710bf631541b68bf5176e1b3c6358bb505ca3cb4613835d0c02148c5368a9f0b021274abe833e8bf70db45fa8bb723b221bc2fd91d910de1f8c3418bb52392559c0b4825b111231422fdc7e317664724ab3816904b62224536436d98e20db4440865717ea2edc5da8c550d9e0b942fd8bc118b917ee1d98c5b0bf649ac6318735150e2a7a440cbb50da62fd41728bb723b20ecc43787e32a9a17ec62a888118b926a62c1821691032204378886f104614642fe856086db26a45da8bf5176e0db463845fb957a316a1b6c6cf05ca09843bb8da90dea21bc1b68c5d0bf615824d4cc7104c21ddc5d1886f0fc62ed45fa8c5d13522afa1b6c2610eee2fcc5d98c5b05ca0db25e0c5250c012ede1308c7297471bcc8ec86d3176d2e4e34b869901c127b62288457084e43a23bbc9ed174627b43bb8be093db27b41d08b93176d28ae7bf854714552ec677f856a975f1b942d7872497530d8c43d4ba785960b4c07047298dc61a543944ba5819a03740dd4ba187364d2a5ccc5b701c1028639783fb014112be2578b97972e12ac2538eb0972f41ac2588eb4895f3adc83e84af20d92e461e295e7167d1a7e37285b70d3d2e0624e8bde951f06bc2ac477d80a64a92130ca8f04c20efc911877d06c62e025c7c811063d1df63be855c96970b5c5a5477d951e4f5c13040b181ea02c200bc0170ef9208600b88208acb005c2b2487b802e21ea2dfc0170b7d1f7600b87dc8143005c0504691802e1a425c1c0171ce92e0600b8dce96fb005c72b4851802e21421c2c0170709192600b864888cf005c23347fd802e1ff23b7c0170edd0df600b837c8d27005c3494b75802e463a5b9c01727492dc600b951a816f005c05b4083802e020a5b4c0172bad2d7600b943c96b3005ca4c4b55802e38525a5c01724512d2600b9292968f005cab54b43802e43da5a0c01724ad0b3600b82cc967f005ca654b35802e535a599c01727c12cc600b948c9653005c9544b19802e5192587c01727752bb600b946295bb005c9dc4adb802e484256cc01720252b5600b8ea095a7005c90a4acd802e4f32489c01712252b2600b9322958f005c9174ac1802e43aa55dc0172461038600b80e0806b005c01a4ab9879e4b02130c26118a928ae17486db079e4e02130cc2715761cac3638a8f04c231ac55f8b5f02722a6c55c8395224a) (ReplayFast.packedGroup 6 0x547c376835d05ce006414d82b906960e5c39a800b082e1b2c11687ef0bae081454f42b9872e0b9c711429b81820d7437682e72a3e0e5c71182270695030606081f70182006439a835d072e3ac414d8417036e206c15c831b0d861af417682eb188e1cd41ae855b072e07fc56e846f07790ae600c829b1d62030402d839706ba1cd420b81b71036156c0ff81f10ede0ae41dec66f12e50ae637482b885373ac41de835d00320e5c18d8881059e03041768add085e0fec14d81ff047e089c2f8919d234e1cd431089d10ea518862ad836d0c4211442c18c250bba169c9c64621800e140c2a5943b1c123f8c4ef8e21090625047a2442f8d7a1b0c39a8397082206dc070881b08da311a1dec0c1003207fc1de89d108a10ef61ae80191d62030431083fb047e0b3c0ff855b10b2274447383bd000e2c542178fe31d42382242cc01906ba3ac40608621072e08fc44081ff13a2156c1b682050ea7553c28d84f324124e32310c23f059e0e5c00c835d03fe016c39a855b082206dc0a18031022e115c39d836d1d7e10be4308204818300641ae842f05a20302217c91912221af4361839706421cd420b842f24920ae61be8c4681830d7400c80c1072e43cc0a493fb059e220448c891105d61b0435e86c306421b2c4e88c2b0042188442f8e4313ad0306167835d072e0c84879891105d6525400c888112321b0435e86c30e6a104492481b7188e0384238845b08da4a0c340401986ba0e5c2ae86df124a0064a8f82e7057100662ae873300320e5c36591250aba3dac060435f89364a52060c35d0aba0e5c060835f195236040f8813e81833cd40fb80c11bdd0d7e1ae855d120e00641cb88591686398c1e383c912ee0d7c4df8e151592133c22d875292ef246436f89250e660e5c16b823f01c20c8448885b717ee45c44bb485992321b7c4928733072e1b2c42c82e9233a43cc711881103fa08fc3b78c2b06be103c2fa90f9077a529a42cc6df124a1ccc1cb88591d0e39ac3a886a3081e08fc5c74e878dbe24941cb835f047e43545c7c911171e1b04a4a867a920f459c2ae4641928a3bd2318c091012e241a1bec6cb1042016c18781f106fa18c432082569043096431d824e885f0e5c743401986ba0e5c00c951f05ce1bb42ae944d0573388c9e9414d85ce088c7118fea803315744108ea70e660d742a1854b0dbe249428b83970d963dac8b3823f03ee07f4228845b06be103c7e390f908e600c4217814305d20a6c3a882610032053415c8f7327b93a9e1ae85430dbe24941cb90f306424a8c01083251db221648b38472904320841ae855d0a2e3dac0fb8451128e2a7a3a9c35d0ea520861ae855d072e0c84951801b12221b043618b8f21e61b7c8b38ea7059e0b5c168826d000a398c41083c90b6e3c3e8b885589e1b0eec6384e7ba9ca140a4dfd0f9082e10343978e4290b3390c87c8858829b053400c481ba492537c0af40679376206c73d8e53137e05840338f0e9e1318c42a44e498ac63922719cf091c6611e424190909e134234717847d21153bd62f7837c9dd71ba42f785490ca13b5e6d5897508f23a2476b437d9c260df401a4ee388b64a0c9ab4edda3122d9a73dce7b02c2000478c82731e2139ee73d8f6d04e63dc276bcee908f23baa761c4cd08b6140a760c03108ad3afe2eb85029c6738c423a8e329d6b4f6433f4eb38a2e0812527c637049d0ae615c8a4e98a7314c7084eb19c16229a3a9c751128e098215cc507146d04fe2288457084e04fc01885f50cfe0ae41368143233918867588b910d360f242d487528c3f09743c48b752619187630e861f0c4241ea30ed0230c3a40b2750c4851d413ac6a4a8e4324fe19ea753c73322ce2792751cdcb16624a52750c4791fd1314e811847d204d2c561dd8c530d0e2c52002c0050cf53a5615c826c9d1f19ec33e809714210d7e1cb835f0e66105a745c05d18553a1e48882eb13c93a0e0188021028539d695183209cd7032c7354e6f9c86097485e851e9cd7036c0de4e6589de0e92729c03b007200024b9c2570576103a281c9730a0527964f2840e9c43388424184871d81388676184851d7d08161028e53090e12047104e539c56120c83848818e6a220262ccc591cc9251e4a38e532892389a734c1c90d1e56b2732ce2b210611f483c4e638e660d7c1cb88591e46103c07f9240924f199c4934e578a0e3222729d45308ea3882721c0df2361388e18c831b00b6438270cc05d148200c40a14e15a1f248fa102d0831c4e121483641cf839e08146c0cd810641380e36e836122d537de15e8722876f05b41db4601904618026f6c8f316f1377ead580e09183081418f88c10d82499a460c20511820c7c32486c11bc5376e1d094d490b7380c42d4557853e547206bc0d70aae290a5ccc5b917313766856824e9baf202c5644dcf855e08926e1c28f052e42b4a9a4db397ee36ca101c39b040530963968c2491cf382c4734bf98dde0db25c8c3bf172128ae3958a2a854f00ac153450f8d7a143a531c39514c51556158855497ef1b948ba4b6d8e66440a3e5c72d17ed17ae2f58bf88d1f0a743e5433b8d1e19ea034c3590675004603480108e8b01a43a243858b022db21bdc37b0709124e27e849298330b9c60c406f854201ba5b4c09116d136c606d8f6282e706640b94dad8cce398a0e8c47d03a1)) (q (ReplayFast.packedGroup 6 0x259c11088b50c862b224b3cefb1c4211b242bcea710ae41223bbd5f10eed11b63218efb049d0c36236804b061a0c2c0fe81ff062e0e6c1c980190d96283c4b392971b9f115c35c868c92cf2a7c5cd843107b6250412e91991d76259c08080fd02fe3b5c5ef8ae4941f0c2c0fe81f10d961902236c04b061a07fc23649419b9e274a195c70909aa134c12e80fd16e90c36186831d05d61b040258709065623ec1cd83930032244475f8eb5141e0d7433d949712813afe3d88053010a3aea564ca4f0cf525ce5ef8ae728122a4a3f7c49d092e0184052950912e638cc070949710410c3675a804b061a0cac1cd839300321b2c2ae8f6b0dbe1fbc3848efb1d06530440883851d7e2b2277dc7b12bf21352564c90315923c3a75fc70911f61afc3b7835d00aa032c75dc7092a4e135275ac04b0e06380c2ae4643a3060b6408184d48657012c1cd8643065507660ec8a109d6704bc011432b86560c7417682eb0d821af4361804b07260e6c365813b1d634cd43348dcb129e10bc1ae80531c43525c1274777809611b61cd813a8657145c00c804b07260f6c1cd832b0eee10c423685e91b9601742299275084e3882236c36d0cde11444e9443188b62cfc218846d16cd1dde025839b1bca04ea195c04b02520e4c00c87771d620cac99a8bfa865704a432b866f1b9610e41954eb19bca2fea753d049201609dc75d4ea1a576517c1284a0f9bb24aec50782bd049d1cc63988e029d0f21940604dc181be3cfa295c52b20b528de7978dc109063caa4e9ca3713a6422c2409090946f424c51b90949cc707fc6e54e438bea1a3634688589c432d9c06f835c9bb3032c06686a29b9f0914719432b9cee0cac5ca4d819c6a425423e9092886f1b043618675086e1a8a654c66f000e425a527ca4f04b13276ae8828e97f72c4473b8b950cbe110c29d882910ee502c378444188822fec64e4c9588923762642d58d19452e56afb943f074e0eb45ca425584b2373c12a41d9812a03440ec4c358cfe3a5433c4bfb887e110c64244418882110c63b442f885e372a5f7ccad193637d45724b8f8d0a2c745919385165d2d0e2ec85d1042d0ae615c89e6962b32546674ac9920616ec5f780df141d240e06d80c9141d0596825905904e63af2025c1650536021473a81f702ca0a6c0428e7503fe07c407e80871206012a51bc475211d274e23d8477211926fe41692ea920704ec09f90de8c3f187c52c41658096156c0b2431ba70e04ea0b2c16505d2467487981fd03fe07c49c38e0b00321b2c0a1811725d63bd406d89d71205059618d801b005200641ed80cf018a06ec0a18164920719bc06a431b80961b2c18d92e7067e07dc6c081cf0032012c48189a906fa0f6c7e54903a54601541ed87010baa13541be8fca913728dc3418a5086fb2c443418bbb19160ecc5fd431b80960c6c36592e68637012c1be832103fe0c6c09d866b8b063bea18dc37d06360bb419081f103fa00d40ff804b00321b2c1b6889b027e19aa44dc31b0d7a1b0c19083db2876008c44d915d12223f1c7c589d29137167497b842d0ab119ae462854b02be03240558dbd137d0df6365804b06fa1cc4861837d0c873dac09d437d86fa07fc6c08dca86fb38641b6813b0096160c3658dbd128e1354266918306fa116a30fc65f14a110be59887ea809700640df804b018a382c38c829b2bd605969ff8091012650ec0118f8b1135012e0b2938703ee0cfc36186bd0d820ba421792a31b02008402a8295052e098c169801907b606fc2ae804b0cd6187c48186431591240e86d92cb0ab1190e267845b128d187e701861f0c8519ae2ae85171206251c58a866b064a18fa58aceb312070f6c564404b803245c412e854b037e012a217c29b010e03ec14b4165920607f421789110636388c0ff81f1027e006436581430236045ca7b8031037e157436f8ef502ca0f6c59f855921a62fbc9318b1492230ba458c868d122110be217890282cb4bac06e94a302c92cfe239928308b6037c0ef4b358bea0d724ebc0db01920b624dfc3db1dae07347194977800e19bc7ea49039b020c84951804f00420064879831905d61b0435e86c3023206fc48180cb01920334136815f12ee0e144df84730a2e0f6c58a49bf8a2e00640df801921e60f6c2ae866b04aa19ec4668b1492ef16ec33d855d0ab21a8c466866b04a9240e0df8903070a26fc4bb851707b615744eb8a0f01be11cc58ac94715931ddc7e54a0f85b2567a4ebcb930cd6505459f825892ef036c06e85b105b225dc2ac49bf92e6057a481c97302be15744df80df05b2240a4dfc5bb01c21564a4b8977904211ca4b9c0db01ba09b416c867b04b2093c31b86a2928322d412749198dca1a6c9d542059232081415c491993ce29bc5838b1d299e2c8a488c6c110b22c62483c4a11669239e35e86c303662a3a42fd40f0b7d07662fa8e8f03b21a8a42cc49b0cfd20ee27b867c8d0317d4340481b8bde283c75a4753993623cc656462199121a0c663442f83fe04ee09d883a877b2bbc6518cb5183a533c52c4397965a1a14663435d84da001215cc68514a108163428ae5182e326ca678cac8033081400c839706ba220414dd26321c6013c190420586ba0064102824528561572102c019072e1b2c1908911009e1af43608c2a818330d464d40198182166c06095230182) (q (ReplayFast.packedGroup 6 0x3c3470c89d3018a36f473d40c5818a0334a558472818b116c95d82d901be0ab4340847280cf012c03382350482091c12687ef06c2006404380c502cb0e6c14b40c58d96031400782030d861af417086992aba021c30d836d07b6259c0b281b526e204ea0dac1b506d9080e3658eea836b1a4c1cb40c5810e1b2c02783090626438c06489bf10ae1b2c50740c182064b6c96782d880cf031400c80c107b6012c1b0806718e2259c10187ef0d9617bc0da830508a213147b484b90cfe096c1b581f707360a5c18f85d305821b0c176883f1f162a9c54b913b156d0dae2f78c3510360a9a182c1b5018a006406083db00960d840338c7112ce080c3f786cb0eee11bc1cb81f70736251432485d306e601820dac0c50032012c1b0806718e203044b383db04061fbc0da86c30d7a0bb41828307072e25141b585451632241c4b94545804201647288295052e08bcb31436b8eee0dac2a58b430a8a0ca21b5c61f1282423a0dac0c5174206d2062c6cb0032012c1b087ef0406019c060831506120c4c06241b580960d840338396818b31c41ed89671c321ba43bb84710bde0dac61586c500aa14a42a7855117ce0e5c2e98297052a06d40818ad28183012c1b080670182003c0fb83968183012c1b080670fde1b2c06083970baa173c9a140c180960ba470c836100ce31c410186cb0bde0daa033c01900960d8410188490c8603141ed8967018211443f788d70b061b2c9b88067060a1c2c34985d91fb51a4e30f865f28162fba033c6e908a217bc30d83610d96384c9068cb9252e2b741cd801f00b230d425c8eeb0a92153411788b51b02187c32f8067164d0316321804b040628b2060c6430032012c1b0884904061fbc3658a3712ce1b3436182eb060e00641ed804b06c2259c3bb846f0dd217bc466822f282a0acc06282d9128a2d0c32480c100c1031606280f500c21a4a466c77708de1ba42f78253119a3e3c34980610cf622d45a180c181523f6c32f80c11fad1b361ed86cd0eed28de0258a2d8d960ba400782291dd5190e365804b0406006442485ef0612386418987ef1b7a0dae2a48502840700640258361048628b411b82490fde1b2c101836b060a36f400c804b06c21fbc1218237145a0924101800f06da259c1ed86431c6611449b8896712e730745778bdb14b2328c5548cb48c87012c00c83610fde090c11b8a2d0492080c1b583050c6a190a405c0a90069190e23782ed05d6003c1b68f8f006a190c02c89728c87003c1ed896700c20e5c5a18373815211047eb436b863e0e6c1cb42038dd2003c1b6896707b61b2c2f78a450d860b6c1768305040642fc1b584511c66171caa7914486d7160c38585c90ab2052ca048bdc8407003c1b68967148a195c36586350a86152c238846f1f1e2c646de8f8f05d60b6c37b886f0fc6003c1ed836d12ce1b2c1b58451146e04ecac482631686080c12d80e1036a05a41b98a5315490dae16d85ef06da259c1ed9371261a19ec8ae825b06d6474414b880a86d71bdc43787e307b6274c51b80a906d6190c529cc03025e2852522c6570dee21bc41185ef001e1ba4365831f0d8a3c241cd8529217e26dc5748b0b186d28b6025824304921fbc00c836106260c243658e19145a0f6c1b689671e1236f47194a2d86260c2470588111c321b2c05e8ef500aa283e09d89d38b0633c24b9c297072d2506529844314892216a028dc10a351fbe02583610ab91dde65f87771c5e11fc8454777890a11dc7184445945a111451745459fae12146fe430d99761a14592430b827653dc10242218bee0762025c30d0ab60c2c025839304420db40ff85448617012c110839b06163dac54f430b80960e4c1108e6306d9088600c804b07261ddc1cd822108621b2c0ff81fd0616215c186855b07b62e6c33780070fdd215e94b8dcf08a11fbe4a08cbf01fa498a3bbc7770ab60c323bbc7ef0a8b012c1cd83930d961ddc2f48545063a1b0c35e82eb05da3ac22a2c7770bd20884186804b07360e4c3848703003215149ab929516ce376495d88b509e613fc12791ab0bb9151602e804b0eee17a4110830d07360e4c38487030d96109c22984b910ae46ac2ee85451d15215e40885e9129e38841ae47778442012c1cd83930cde11443bb831d1c8629023f7c22100960e6c1c980191cc619bc0038777063a10c4398477780960e6c1c980190d820bac1ae80cb292e3a841f382508e630f6c0948bfb13a657e465f422180961b2c4a2822103e207f41858ef482cb0594442464397be2ad45518f2d15250886af8801900960e4c18687310bde25141cd86cb0c860c7436182db0d7a0bac17687eb0eee244424e915d093a0db42f783db12ce25cc3f78221116a19ec466863710ae43240298a4f1b02275c86c861f02be50ea42bc3db20bd1fbe1b689670bde0f6c3f78053049e525c86c8fca8fdf0db44b385ef128a186c1ed87ef205e1ec4405885692e70db44b385ef128a0f6c21c87ef0f62021486f8973116a08c433d86890bae3e2c53890bb141d25ce21c90df06da259c1ed897294e32b9c2218ad0941f413453849738bde251440589730cf5202e12d826d10163e2c5ef8ab515ce2a8ca068a9292e74aec5c982510b4e124c2ac814b207e3e2c4b94967839a2e547598bfa8c8757c400c804b072617bc1cd87090eee1a3452085ef1df6) (ReplayFast.packedGroup 6 0x166c99a8e63004a0cfc12495cb04c60e6c4ed800f0dde04a698e80c907b24b042ae411b825207fc08d835326c21b2c73185e90dda3a2a101c1ff06a64d840c0d4e51cc5046e09481ff0d9600944688e63266a17a4201844d089e2c640c090f3001e08dc502803502363d420c0c12911a2398c201844d089e2c640ff85e9004a1b2c0c0831d0dca3a2a0c0c12911a2398c201844d089e2c640ff93350bd2009437786cb046e3d44296820304b615749048675003204a4731844f11a2113458c86cb0bd200947a8852d0626071c0ff86e518560c7c381891d0302148c99a865708721c342fc86ef05f6157429e86f70b7a1e0c43780c90326284c41180ab0a6a10dc2178e80886f2a3454e940d155910be217827f163910be000804703da1ea441b8e911d1a39f42b18594880704a40ff8e630806539400744038252398c01286ef06fb1b2c1be83e9a41215721bed2750bd21a7434d826d252a55b48c48f5106e7143c2ae436d80ba17a4468927522161dbc217436b8dca1b2c18e83210d861c0c2c787eb12324622196c7190aca0c1a18ac1fd03e20b9c00c86cb0dda217c1a583470bea056c38c8adc85c30b9c1a591ed05c10c4e508868d00690c1e78294b30aed084e74780951422084c01a42e185ce0d1c00c936121e6478c10d42758dce0f5410f834684370d2c201824e82530c1c10d87e505c204ec37b886f104609d41c9919d183204a408d811729ee0c4a13ac21b02760b8413a820486272e3c3a9427585ce1b2c1c2849d063a07c461a86bf0d7253dc9aa930104ea52da183c2e104360c1c102891d02750c1e1c98e5f22be05e460c430589fe2d9a13ad5551479086e10d83070275086e012821b1f2e006410d802502761aec062831105ca1bd443788790fc61fe41828bd3281a0e8443583e904ea29ac59043058d0a2c7459186011601086e00c86ef04360c12188cc170d0a2c1a182c313018a0c141884313818a0c1460b4307804a1bbc36583931cc2086a170c01906a61bbc1708307018a305c188cf2d17a50c1e00c83530dde0b8406283058d0a2c1c7968b0085cb1b443698bd685c31b2c01283930436398409d421b84360b9487981fd05d20e4c1cf8389105a467210dc2e907260b941cf8389118a00640df802505c20c14183800f0482090c10d82b90652196432f8c6f190226e44da89c6860f0ba41c9839f071205a40948bdf0d0a062c580933f0f450c1617483930712231400c81bf02d200945288bd319762b94859886f10ee1e84423818b0b8204a42c3800f0e520904121800706510b9617082e50d0a4f2458042e5a7922f4a170c0190189086e12182291ffd031610d8b0c81871494a364071871a01840384025804a006402583612be203140618ccb18962f6c6678c1d0daa053a101c5e903c23a8a0a7d4830e261fcc34487e328f6541a061c019018a00940ff93350cae030c60f8c4d1bb62f72061c01900960094af88bd903fe4cd432b80c507b6398c2f481b5049210e4061820314b9030e379886d0fb242dc43a880f184e31245d68beb12da28944b78995076644d4172814f065a189424480c320ad0a0e24a849d16cd03160128e6303fe00640258361001e03146258bdb199e04a421c89650fe6208c29d8ca2818b00940ff800f00320e4c2f482e9018a4cd432b88d11cc657c45ec86f310de208c170805d050626da170c129087214ec6194283873e0e2408b8e830069086e3428c4484070e9c8e241e98b0e1a2447740c5940a09ac10d80668167128c33f4067870e0f84030c38703560e32012c04b06c2019c003866f00320bec0598061010e091c1208235001e0f6c0b280c500a610c45cd90e32126403c75e9059206637640e4868f004a32a2062c3db1736403c7988ebd20b240cc847804904f207240f487ad0eca12d44be40618032012c1b0806701663c34003866f0fde1b2c03080c503ee0e6c007831f07b61b040da89671b7a36020dac45b24de19e2062c01900960d8403380b31e1a01843f780c503fa06d402587ef062225720dad22d018a0c1c1888f0d000e19bc36581b513da39b44a680ab0b061c2c06480cd0b924bac5b388c5291506d61ed8b9b1b01031678680070cde003c1ed8b9b086236042eb8fda80c302cc025836100ce001c337801900c207dc1cd800f063e0f6c36089670eee031422d84ef16cd018603080b300960d84033866f0fde006410186292332144c01081fd08e6003c1ed81b4840719bc09d85831d85018602583611e1a02cc025836100ce19bc3f780190d96080c0fb839b00c20c7c7898297052a192436082cb1b7a10dc31f850284071b2c1018393141d080e33783db086206d64b38776818b38d48478483212902ce025836100ce006418483130166013c87180c9019a3c3470c80070cde03144df8730818b3a0c23940b380960c4c184831506c2019c33787ef0032031411790ad036a0154ae58f0d015602cc8cc8dd90b063b0c736867c836b42b4003866f0d960a4c0068f0d1c3242b44e981b51cf622141c38b050eed06d6741881108e6037c11240c580960c2418a836100ce001c33787ef0032094c062918300aa0a0c16595cf199a00142c1836d0bea3864a608730818b012c1b080670cde0c54129831306121fbc00c80c51c32198436589d3168619bc1ed800706fa3f6a062c66f0d96)))) (q (q (ReplayFast.packedGroup 6 0x208c1b385e91b96113c2268c570e5a10e499a88d1001e1b243728f51258227d45aa8523182a0e7c1e98375161e281411989b71e16216c29a8b4c84371bbc1b242179b9610e400781f1042e1bdc437882318ea2b0ca758b62842f1bdc43787d1042d02ce6e585e924ea442c0ad869d016609b475140d983920362102caf714de0814580421782521a1c57b8a6f040b22ac4f3420390f21fe443787e3179a303c7db8c4083fb1cd45f941f78a320ecc1d6853517ca148c9b241f18cae4cd20ecc17b136505f60ce889282b7541c9ab826d01be46220acc2650675055e3d8832a829b45948d282a28137026c59641498d3a1a6c070414398ea1a1c58e413f9bce3042094cb010d0e2eea08dc68318e9012e08d8b2c804b3be49ec400f801e012c1b08e030e061cac0a680248097012c1a982e7001e088c09486e9068e006409f8095012e29e438c413f801e0b9c36580190dd20d4c1118feb275a056c2cd8caf13ee1c0c38482e10dd2088c10d8feb02ba09d434f80e121b2040c612855c8253003c02582e706a61b2c9b081f103fa1902025c04b0ab902ae39686952b1227ac4b8826305c9012e0078f970049003e007804b015628ac36586df05d2382c1b090f303e246740fe876f0d8a1d641c98f6b0252080c416822d071a3f6433b8e1902ad02ae365804b001e1b7c1748e0b06c243cc0f8919d03fa1dbc36287590ab63dac0948019004a51543958261048a2b346d9817d073e03144a3850105520c32025c13f01560094173804b001e1b7c1b08203043e166c00c81fd028614b40ac413f801e3dac02580ab004a0b9c2cd86df06c2080c10f8019258a0c1c102404b809602ae00780ab0b3604a47b5891d040902ae007813f1ed602ac0fb81fd028620b4296830a8157003c1b0813f0e563a0c7b58e190ab60984a2a80ab0736085c6e1831904961e2419289468157003c1b0813f10221b7c39582251d063dac70c80190ab6098459f80ab009e240c12787830586251a055c129001e0d842ad80191cea1c2405580cb08d904fe00783610ab604a4365833f027e0b9c8a093610e12163c31981f103fa23ec18e8312827f05240fe81f1001e0d8419f872b0dbe156c7b5812900321b2c721891d027e0a6c3188add122214b41848f508293003c1b0833f1ed60c842c78204815702ac75d40c3961e43a2007c1d90726003c5b8859b0291003e01281d905d20e4c09480c303ee003c48e807184ce01c20ffc5291ea105f61748393123a01c439d811702fa20b4a51915b2ae2017499387010cea134a061c0c3072e00940ec83930252315c2ae41d9862a00941a9859b0252030c37681ff072d05663768143022a0d241ef81b3086250da025c0250dda0b9c1a986cb26c2012c0f881fd10be1afc0ec8a4d02fe0564b0194be863b29342df431990221b9400c87010e12089463087231cea0f64158804f049d07fe0ff86cb1cc617a4468844d089e30ac18e86c116320c5e2278616862b04a448e80c3077905260618396825305241748129063243ca183c5290e120c1c5d593668097012c8a0870928064d840fe81f10dda0b9c00c86cb062a164410f815b065a4d9a101c04b05ce0b841a583171c45052609481490096166c09d81290292080c025436b8882286a0e7c35d01be3b720b2c21d043e0d720a4c12900320dac2cd839b270e0cfc0b285af0d861b945a8870112321c943c1814908e6239a0b2c36b039e05942ad872b0b0a085a0e7c129039d0dae094813b0dca1b2c0ff85e91cc60db41b5437d89f21c8218fc67f0cf21a749ec41cf8736073a18dcc31084e4a5218cc1ff06350c26631812705db151c3c1420f9d123ba2094c20f03ee04a41b080c3266a1882112c225057637da107c3610186083c0948a0c85cb16ac1ec4181a57a0b920b2c0c30c4104a61b080c30c42090c0c082492b96098c0b280bd06a600941b080190252398a0c0c3090302090c007836105da19ba184c0c306c2083a176ce6306a600941b0837c8167008400f869d0d3609b405942eb8cf619f42fa84a285cb4704392429b82fe06ac0d6872482371a1c64440c38236166c01280c304ab1a5437783e881871b2c08d859b004a0e6c0618e612ca1052625081488187046c2cd81f70736030c17282d306320bac176829b04a90b96061811b0b360e6c0fb8297192a572a061c11b073607dc061830907fe00642cd80250d96140c20182c105a61c3c14a82e50a5216bc7a886770ce630a45f642e585ca1bd443c87f908dd0bb637783ff0cdd030e08d81f707360c7c17686c105b6003c1ff859b004a0064249850308060b0412381bf05ca1bd443788790fc61fe40618495085e32646468fb718dd030e24480c304b610da281c6ef0cdd030e37b874f018512560af91c117561c04ab840c391360b945f7840701861a0c28c8c7489271af436186ef0e5a482496085a5117224648e085590192284c2398493000e0084871842e8913327433f867b004230ba061c89b17de101c2fe8683018631d2237c89b05ca2fbc1f78a1e886f3264646913b18dd10be194889a8807046c2cd839b03ee0a5c64195ca87ff046c2cd8f13004a0e6c0fb86cb1cc64cd42f48403118211342278b19270e09244ed84cb098210bc615414987fe16d43808725029215f2201c181080510be9ab87172689100e08d81f70032) (ReplayFast.packedGroup 6 0x376c24a8b088a072c0c57e948315f50eee5458b4483d33b7c0f488c887470e8c5ad406784ce019a0fec6cf0da6140a09fc13f0cbe17e41dd413f801e153c2c88399027e1cbc1c981fd0da631b20fec0d703f904fe2cd813f0b2a219c8d7459b827e3294a058af1027207f22caca99042e2f1a2c8c54f07321644397859507270efc1c945958b2212245b78b39168a1b4c379886f0c0224745bc4591827e2e322c7c7351232310a2a7c5450d0a2c7410b8a6e8a8b1a1457b45038d0a2c0a185d5690616268a1ecc49d0422298c35f83d88693099c999841927362ca209fc00f027d07de133948f147a287209fc54503ee140c8ec886d216e21bc3f1849507320d248d781e305a202f4147825b2ace04fc608434995022de45bf87852ad253241a48b448a8b07dc2818bcb179e162c6f3452b96f24dcc5bf41f7892a14ac244849d23b221bc41187d10a8a1afc108850f168a3f340fb4545a3b221b485b886f0fc61b3ca7b935502d2161c8e4871506ee0e7c3448889154a2d147dd8c028a572a5459c8217178514663428b008a07122428185831d9a1acc39a8399218a14444e891d910de208c36785f905a2051406b8d111a32090c05e83bb03fa2de49ba8b6e8a23509c9aa868928b1143e8ec886f0fc62654ab386891541140e24489d1092b4764102c20510dd12262fc84888927099ca80869900cd122600784410d060d840f18f5d177510be16f8c6686c3003c217836088db1cb4236446f80120e72236c7cb0dce0524390879b0b522f8a22fd333201a02f2222c1390606181c7bd44318abe176a055ca07015510be007868316c62b0c7dd8c7486c3008c1b0844086e72f4400786f510de1f44218436d86e60db40118cc886db10bc1688373001e008c22080bd06d90dce1b986cf088a008c341813b15860b4405e8a2729a6226a222c00f067d110619f8b84886f28d451f843f145d10d665e8444840b1f443428204886329445728b8511562f4a217c0230275106e16b82cf22560382205c6c70a55100e3848da487ff17d442c43e98e6a102a1efc00f24e500460238010865b0cb450c43d994c228721bdc09306f503d607a8b688727099c38e8890871b1a544b843738d06322a1b6c89b0d9e289ca698ae486c32b947dd8c9a827f302c2c5813e86a7099c99b8a7f172600121a4c39f0d12222219fc68316c50ceeaed8434865b024c04b857880473794011430b8d1253e2170c21d1409008e377855d0046304c6e582e104ea0cb417081f10dee21bc411830a865b4bdc9fd852908b63ab40bd430b83e2003c6e5827508720b0406b889f0615073e376857f1756073a170c00f1b9610e40f886f710de208c170432184f2278a18ed4350a210c6e334941e85cf14f42ee41cf8afe269a059c6ef01661572098c165049d02ce39a8dcb004602cc168835707320a5c739841681671b242f48dcb11a2008c6f2835722160c6c0e783c5026202ca0e7d27506ae05940e7835d05ce0b3c029824e86371cd43ce8fc308be06dc0574319878a1b9c4284315801e086a185cc0b0a32300a160cc3f16dd086e6048af6842f04e47648dbb0de1080e09c939329e907f68a4946905be2e72011c6ef004615720fbd12705fe39c45e141eb9bda2dba011c00f042e02ec0118e5505a237bc364839903fa1cd42f48dcb04ce016498e8e7326f2114c066841326ae551c38d8edc82b30efc1c8872f0bd2482c39e8412808705b45bc40239bca372c01184a5043610e499a85e903e217e40ac8bd90de221bc3f18823060e084c1ed80090676096c85681f7008613049ab868921760b02021c26f052e092412590051d5e407c70f8043039207aa0fbc5e91b96086c109886d216e21bc41180230872003c5ca81cd0a3253ac10181f7166d0c1e24e94270b0208445b384ff01ba2ac2160c2030a3250e20acc5e91b96008c6f281b5089a086c6f188d10d9207fc37280091a1a0cec0ac8263006a2e642968559023e3d42109c39504ce0cea0ffc49d284e076c13280350aca4c7c9aa81230e8107ae0f587af10b9008e007821b1b9649d436482c10a5217a413a910b05f21b14374894f036a1c4400481ff266a084c14a82970492092cb2883db27f64bdc98092f50cea50ec011901f1e3a419c83086250fbd084e02c80ad1bb2084a173d10b24ea114c2b289068583372c10d8275001e442c2f4800902b20be40ff93350d92379476e80cd263a0a5c124824b07b615345d28073083507fe6e5821b03fe09d6ae980590cc107fe36485e904ea372c93a800f22160be40ff42758436372c18d8267001e086c6e5831b04ca10e42f481f10d92442c17c86e51ea20024966852300b21bdc14b886f10f20b0441187f90a6a0fbc619421ba66a19a40078dcb087217a40f882e704361af4361800f1b9610e42f488d103e21b2413a844d089e2b6c3f5849d0dee21bc411830b060e30ca185c53b0a323f3456b82b516f10c1e5e18f2d180509d66e5821b087207c437786f710de208c1b981430a3209d210dcdcb087217a400781f104360b9e18382170b020b9a183d3ed10de208c18383098a322b5ca758b78860f4fb443787d117b2329458e8bc316de30cc1d68fc504f61d32173c49d284e2d9c6ec82e589e601da170c1430537035c29d427598f21a1c591421baca2003c10b821b18ae0e740f886f710de)) (q (ReplayFast.packedGroup 6 0x31cc7c689650b161fc43418c5d216e07a46284629822629b225ac113153e0e8463984b5176a0eb437344b5873e12d45fa811318d614b454d44b5822631ac1d08c73074e309c00c8b5f05be28c462a813528521a1481c8c5d162617ec4324113822628c213ac6dd0c51084e2f482671b96084c0ed827482271a642ad84b517ea199c03482fb0226315409a86bb828a3b2a333cbb5074231cc0898c55026a1b7c7168c270cda249225ac2df02260e8435d8c270e663154a2581350cce40e4a14910118ba1f543d286f3157e2c4c2fd8191096a314235dc3a118e60b7c1d386ba82270d6c0898a211625044e518811307422ed40078b5f05ba3154379d42918ba1a1c2f4828318a11bc60f193348dcf0e7c5b68c268227199c08981e3001e2d7c6e3843914624c4c62a43a18d320e845fa86db0dce2ea461346e798aa1b6c3958a310d9a156c63246cd826a1414349c7d110461a4a1d0c00f16be0b7c36d872b04c213a43368bb51d2e28c461383a10d774d4c09a8c548d33003c5af444590461f44222469385fe1ab485c4691879e07fa347c72b09d11a36729807c80f7394c03d42ed8db61cac2a382ed1e450e4e7128e290ac637a20eac1d5001e08221b8c3950e5e0e4a183d35d0d8208420ffc3950d920f642f4837104ce378c1ff8b4115b60afc9ae8a7f00ce42d4a1240bb8256113405d85e903fe0c1a176c1af05d90c2e437886d105e42dc185468189b2129c4394673834a069c7914669803a3b0232fc789168d195627986a283af160c0eb4649a0aa402491090468c871c049fe43b5864641948238f27076a3e92320c8610ca918fe017801d0411139e81184e7205118ce337800720ca41549fa8259210e420c715829f01d622d4303819f09ba019482388e3011a458a2cac7330b2918a633386fc8c2f1e647c845fb8b023cd22f3c61726e508762f381fb0bf6087436485e90256378c55e4617a25a23ca2b2c56526c907fe36485e91bc607fa2fec4f316cd179e1cc8dd511024c7409545d38dee21bc3e888230286086c06b8fde88cf1a6455542f385e6119a178c5e90ba6372a0f0c55b0096179c036c5830d921e742cc86ed0e6a17a460981d702ca390c2fe8b670b363084178925500f207845a5824f232612e403682e68c2317a4002460780ae3e52300d36b26ad17f672180351842113c6e545e78cd2179c8bb8223296213f418d859b16950c6e11185e70dd61b243348f5b29622dcc18d45f584ee40f22eac6110c26017c2df45d3a4ea0d722e7c44d089e2bb21eecb3109a101c62fa83dd00e1172688b81908b6b05a4557431987320c622d4d5270a2d166e1e1815d068916569c485d11e6916460b694f08a9f153c50181e3052e0a3c04c825b03224ce4947454f8f9e1f548d987a5251e064412d8bf083a3107c0e842e5819a125c17281de80d30bbc1dc839100d1128e35181df094600cc59a451385a20e5a052cb93276d021604280a50209075e06684970a2601da03cc2f1043a075c0ee80788a5b0bbc999451980ae4662287ccc11cae31c21e7c2ef079e4cca281d355093a0c1224dc2231fd5125602d82088913125c0ef42e185de0b82233c52d147500b600d802d08ae53121f6c3b9111d0f4602984568777501456a43a388ae53021bec20903aa49ea182c3050cf10a8e24d8034840b14a40e04149a2e6104209fc46706f9010e0078149091204fc1028043054654bc03042a3808608147f08a6f102e279a021c043029204fca038a070a89081602181490bf204fc6378685140e2c0209fc0430bf204fc0a4897b09121bbc10282a307460eec1ca826701ea0ffc0f183d1162a1a4417b849287a30b741d687d287772f245ef91430d0a279a1d1c13f008605244bd8489280e1a140b58af68547010c2fc813f029225ec2448c6f0d0a05ac58042058086052432c897b027e12246248685161a05ae1ca826701ea124c1ff82a28293010c32f85f917f1010e244816b0746010c0a491af03c6018436982050de50e8e0a483a3008651bc096813f144a376c50a43a3829204fc55a8ddb1549010e0a486d3027e1bcc43c816b0912010c5408685127a2d5c57b826700c20ffc1f682a385ee1a420e6cdf513f9010e09f814909122a0436986f310de1f8c5ab8b451516010c4354149967205ac0e682a280c30e5413386610152029c1ff809115b62d0403083d10292125c33e41cd827e1a1454a8bad1602281c5eb8ed510de21e43e887f903990a8e0b58b39152a2e74244891d17960ebc504416b827e12240b582a307460eec8d781e301ea2f221ddc13f02d60a8c1d186d3027e1bcc34288790ff212248d781e301ea259458640f5872a099c05e866107fe02440548adb1682370407a43a3971a1b4c37988790ff225945ab42a397ba04fc0b58b39152a2eb48ec886f10f21f443fc8519039b073417f830305b607f60f1845e839b04b4504416b827e07f413783a307761b4c37988790ff207340b58ddb12ca307a0b5c6d30de621bc43687d928de2fac62687e30fa222ac16e86d30766559c8e49265065e0a8c0b595330f81073609f86d30de621e43fc81cd07d62ad21ddc3bb173a1f145ee43bb827e2eb21d1c13f091236e4379886f0fc62ce41d183bb168a21ac0218a8087472d6c59e89cb0746143c0b4887c83fb04fc0fe86f310f21fe43428503161a) (q (ReplayFast.packedGroup 6 0x20041c7404f802a384480d8e9d06be12c43b28815103a21748688273205a406433a93772049005674e83b500360084028804f1fe23c041e1902b0c0a12c40228fb501e24fd40f683e90f5a1ffc145801508950fa625880e91f6a1d9440e891b0a1606142de845d1f310f0e258824b203625f43b2876b233e207c868902d064a1dec81143b581e2438a0f6c4df09ba40b45999028802b005409a81ec854b03c403190210a9609141259023010e3fc480d8e9d04f20a921d8c00f02890e86252836084db467c94e409d811209b433a826f205a02741558ae2871f1d7c7c243858d821af4745437b8a963d9a1b5c427204903c6078811286bf46e47c240f186d6409c078902b090e0e12078c38f06d6409c06683a1042a18d4810835f08b603ec0789025172e406c74e837b0ec21fec86043a1871e03341d083b12042433c30d854b1ece0ed480d80ff1f690ed61da8e9d01e63ed21dac36b204e40b4150902909be038c04496191f350ec61b5902709060e161c28e108743150c1c7c36b18a60e1607c8fb486f725f41228ff086db151c7b3436b82023ed21afce11204e314c24190cf20410d7668c870a86a307ec99a866d0d92157400490c2869b538c3e7911b23664ca445d9330868b149409c8e9e8687525c60041f78f461e9488a87f703ee0c0a18dc6231ec219f2189c3992666099c4448a630e3a0ffc35e838b273613e45a490d506f50bce1cc82671112298c38e8dd109f2376486a8c0085e3048c17c42e7825a172445542bd84b627bc2b5428da3e64c3a140c93100861192134ce77043b010c58841e1928a2e4a0efc2bd215a00120c1c5710b2505ce35f86c1024d041636889171da9031e3f2804281672f6c052c04317a5025603689fb0ab902162b1817280db0d5c00780b3078602542ad806d05ae2d2c0528145018e02cc1e1809500da0b5c5a580a506ae0b441f983c1078a1cd405881e11cb61844140836c80db025405983c1078a0d5c05880850bd20c6c10e800500da4f641784085801e0d5c04a81450ab602cc1e183c1010a0e6444080e1018e029637680a4810b025437680b307860f0404280e1020a02962f78223014904161ab800f0ab60514063c0d7068502160078357012a0514376855b01660f0c1e083c50e6a02c4066888103721c1c38481830bba0b9c2ce854300f205fc17980850946031c2f78223020a52c2042c0850625031e0a28451018d060e06686ed0ab6003c58780fd0306093c111897683071c1c142818324f655b41ef4183803a00840bd93fb09461dc440d4105848a22c408240c786c20dac2328f1e812b02cc00780b1003600a40a080c711be02c405983c1078a0252063c09101260f141ab8f831366240204ac0d3012e025495081de81672f041ab86ed04d2060c14681b701663cdc1a88c47043e13d407040b3851a06dc1ab8735265e09a40c185990dda02c4059840f059e2d2c27a849709f22aac06383610689031e1138281018e00121a2c00f06ae05142ad8735265e078423283438cde0d12059c0b106ae1cd45e0932f0b3209a40c1828d0e0e10141a1821f0dda152c9fa84670cae0d5c0078735265e09a42ad866f00da078405981e30ba50d0e00781450dda156c8de84f509f22aac2a080792aba0d74a8380d706860d160038f26851b0d5c39a932f04d2060c2cc8bc1082210343838709059e0a340ae8b7501c213dc1f4428d86ae02c479b94b71cba0592134c00f00560d5c39a932f11a2006c10480290ab6228c0a088d71dee0d8449141838dda0d5c39a932f0162060c36186b70d821faa0c1c00f06ae051439a932f25ee1664376855b178202c41f29367068e060c0ae8223043e22d407092950b4609a4206841503be0b9432a87bf0c6619bc003877924c61922134c2230ab6003c11980071e4e18f41d883b481630d5c1c280b10dda4bdc5f040b187220bbc90d8a01070a0d5c5d18fc3077202c420a82690cf252dc2a3838e84d30d5c20681a11bb206f2058c0692b663f0c1dc80b104d2012c1f68e7f1e6e08cc1139335072d09a6ad9806901620e44177921b14020e145d1938b26ae0e5a058c35f05ae0e141ab839105de486c5008ba3159609a4ad98fc307721f941a294a327162aec5a584fb069a15b403b80b106da089c11e823f20563164715908920f20a3475c43458fca0d5c7e183b9210e08fc1198361068a0fb473f435f86ae0d7c7e1958707410fb61c2835707220bbc90d8a01174616041c782828743161c16b838506ae0e44177921b14022e8c56582692b660ee403484110e020e3c33c865500ee0db4025438f8d7e1ae42ba8be0870b0bbc1ab83b926ce0e1437f8acb0cee0bbc7e18ed31cfd0d7e113835e870b0ee41c8835708223f0c20782ef243606845a5849f1cfe0e3a1afc6ed07d90546084815086ab1b9476c41f784f60fba089cabf0d32044c6388c55042e044c63887e503ee2ed21a4cecf220107de62a8139022618bc63841e98bd2378c364839507b2099c99b821106be2d0456d95c526ba0d2453f8493216a2d72089c62914620e84639855b18ca044c62a8abf025e179c62e81e90bf62a7a0f4cabf18aa12d40898c6b184e07a45af83eb088a1fca0f4cc271462156c6328abf18aa0e84639812f0bce3174314811303d22ed454f8355292607dc1c241e98ab631940898c6b0742) (ReplayFast.packedGroup 6 0xec02780b52a1d013e1d88f01017e3d9c0848013204a408c20f84e10016314c02790290f26036e1068780816b202440690f50ebe02d445240bf817e409c25292d11f6902fe2528013204a3ed425584a71d3a39cc810409fa052013e07892e4802b13ec93e40139f6a03c400a8e9d002613b425e81c48027004c813404981b6409c70880ed00ca03c4027901f0336095c0f68ad32c764062009c0132042002c04f875505aa0124708409f80264084401877f0ef6408c2a1806f2051012600a80871d390056009902107623c0402480152046027c813804101d212c43bd84db08ea06148cf8f99103a17cc22e409f89da045200ac01501d204cc813401581e2152c7b38543205213d41d88f01013e061400a8f99204e137409f404981320224009902107623c0400580f11c22039402481851f3202fc27a842d0a86152c00b90291ece0a640378109033a43d4403875b09d646548168325205502fe708801320420ec4780800b204624d4346875510061dfc94e80bf09ce22941b640499c2203941d88f0100264084024800b01e2010427685d7013e24d490f8106813f01041d88f01002640840248e9b0a861294814809f262201ba009c14700263a720a3c05901e25242099cfb509ea04562eb923e8107489403e4041a04e03a41d88f010082002c08a8e11010640949d893c08107004c0414115822a020a05cc5070225020e8139021001623f470883b11e02010404180b92045020e26d8082817303a41d88f010082150c814806f0f021d8c48d809f204212940299286810712c423a82c680df0ec4780800b0a9656e47b3401387623c0400580f1002601bc2a1854b20523d9c0ce88a521ea1d6c7fd81468027004c81384b90379004e00981151c21004e074817d2046136c1d88f010082109c0058cd300fa46043aa87570ebe200c3b1881f08c6004c0c18f670a8e40a47da80831f3206640c28ff7013e218c0b8855f094a09bc1b3927508a204cc0ad4083884e408c0be80e900160ec4780804100fa1d7c40f84db0eaa200c231801303063d9c0d48547205215040358089012e03c4462826d09f2038404182990172407a136d02309b6002c1d88f01008203a403e8755100611a40358089205a1874815826d203e0aac05c426d81e2354414341838016334c87a84db02a61e4c7cc902903061294286417d8a0203c40318c5280df150c078902902fa018c037417d89ea03c413685db0abe05f4322902682fb0ec4780800b01e213742a58f6702fa142409f931d1d3909b627a84b90982409c74e80e909ba0dec09fc08907623c0400580f1021206744038299002e3ed2037ce1107623c0401d800b1f3209b425284b90982409c09f8e9d01d23d9c0c2806f013d09b622d842701e2176c9fd928908a61144813805f2a82008c28741bd89da03c428d41bb8ac63fda0cbc2d523f61a020a3c0631c2104fe2a58c52822b03c403141079ff603948f2406fa622054a01fc30f2779009e528865914b1002e7da80f10016409c00ac5d704ba06f2005cfb501e2002c00a80271c2211243d88583220e0b440df4027802a3ed407880270ba206f2013c01500163ed40d281a3004e3d9c0df8161082a0a24780401581e23ed401f8027002a06ea013c00b010e3ed40d18f67001638440b085d91e021d0c8e389a90289005601f85bd002a408c26d800b0a023ed40788d51036e01147088c5301da009c3df8f95094a0164285902104da2072013cd5101e23ed401f81b7004d011601387b0807f0054811806b00163ed407881bd037e064c0d081a7034a0f947cc9029203e022c01f87b1256609bc2ab901a807f00548118fb501e206f40d18f6703423e6404581a5203e064c87c81bf1cd6136c035800b0a0235447088c5301da05847808743238e0a2425290fd203601bc14f902d23421a8c8cf803e802b002c043800b0a023ed40788d511c2200540228f010e8601548e3810708b6130c37480090e1617640df85ef0032557a083c0550e864c842669107234e4a8a022c0451c21013e4898256802b002c7da80f11aa2013c2128743238e132c01380dd070a290429f81450c722772005c0f1002a40840058f6700c638440b083b11e01027607881bc80531b94392400b8a963a747da81a3001645c47808041118a3e640c2814702be00a40f6801d01d21404078902300d60274812944f21c6314a04ecfb5034645c47808041118a3e640c2815f020e00c400e802f01e2045480f81971b4e4064156809d170606ea08ac1a302be00a415883fb1226262c6e086e50e5a04fa005c147022a002a143c1a3067a182c14584a508a1002e7808fb5034603c46a8918b0376156c00584650fca40ac11f828706c1045600a9021001e0454a574147802a40847da924d028d0b1e07491df013d051e00a902104ae093c307805f1c22051c0078e9d1f6a03c441e8f0102c23d9c0d1854b2046136c14584a509560dac22a428b807236d42de81bc828f140407893f500c6314c4b1824e809f3c04022c16106f5005674e80e901e212c400a8475090612048118e1120560914871824b1fe2008480d827912fa0c943b4902d0f9a0a8416340159d3a12c402284390a020054027828b06be025c81284cf083a111c0078029003624bc0a381351e010d7e70884b101d23ed40f693b302dd0a2e00a8e111d3a))))) (q (q (q (ReplayFast.packedGroup 6 0xb060448937117e261c09a82c112b601a44a582e711e90b069af8896856706244cc801916fe325c46182ad826a4d3a0c4c9c103120ab40078899121616044fe82b312fe1a1c341891500de2622159c08b011204e499d87a3104a14ec0f488b283130ab4007806901160224159890b0b020b04163812f03121e8c88a88251fba14dc35682ff125610fc49642c7811e022446e88eb11da04d4283843f0a76206425b42c1811602245bf8951112a23da159c2ad001e01a4044893312920b9c47842ad92be003c4c7808b011224ec44b87e7267a23fa155d1590819056e007815a854b09241a342a3812e0a8a13fc27f158907b64a38112802f07b43728b49002e1a745cc428b85020a2a14cc4150082190a145cd110e15069e0d395748513032c8f5405988ae016414b42878a5242d213fca3916ca31ec1d78bfc84db196c0894221801e0712013c02714ad086e3399196841b19cca9e420797ee5932102cf571bfe058477441ff80be0f7a0fac5e90cf618446ec834283db0334069869b002d06865d281a083d7003c1b241e9887e044a0a0c1e906e21a4202ec05d1e060504890860b2869077600c89fc839f189c893406f91a201ba0d0c1a11bad072e2148456838717dc170411981ba070a01fc119007d07160358b8a80071a5c001414f8dae053a0e1c0df09e107062f78220837b04e4292816d13fe541465841bb825a062a0d4c2db26b906662f485d4832f1f9437b419383f60d44011418d86d208fc330418586260bca0c1c359063105f65db852c80cf0e540334171878a40d20add5db12f105562b795cc82a70b441cc8fc307720d5c207840d1bde1cd4079833080df01bc10941478df63c9208ac72d0b3e27ac08a413f95d6196c5724115827e167c3968114827f167c2bf89f0826f33b4099cd9108f2361a08acf7f039d04263f280450212332c09a802682131f94651410790b629da078c27d032103a60b48306817702ec21c830881cb02c402140db93560c0a05fc16d069902d638586b7070d027e0078b38813b09fc180409397265402042c465189d020e2b990b480fb07ec109406b96de01ac5bc807d10de208c06b88f280df17a410881f5040e5754250803480d701ac0378083004501be48e849d00d617a40ed85810d9224f40e1844f089a14a44c682830f861ba43ee86c503ba0bc2035cb8500d62dfc037811316de110c37b886f10461a0c160937116c501be0638b8480d702140358b850d062d8c0218b891daa21dc423886f10461a1457b806f20062e32037cb6f00de10e414d406b970a2e2476a8877108e21bc411868316c616f4377806b171a1cdc3428af7001201bc21c82c10a52140c359912480df16f4102852a80d72d5ca03868316c6010c376806f00d502165c28f4d170a1a0c37b8b6310de208c2f7809308720b042948b810109024e5b78b850dee21dc423886f10461a0c5b1811320fe110c29181c1058102162888b8c810707ec10d408185d63704444407d8dee42cc3f28b3880df1c34380872f0e5a2dfc48e8b57150224e449d8b7900de0c8c3f286f7136e21bc43b88790f42208c42387f90582170c2e083ef0872140426e80ef0b1a0a7c26a877501321fb41db818c80df2de45ab8a8116de24ec49e8b3900861b4c8598f2d27924a345c291291dde37d44378877168a067c1d484390b12208c42381ff256a372c0f585c3026e140407791ef09aa090c12286071bf501ae4db86f7073e122c43b404f80aa3cca024c03300420822022d5bb171501060d29574802f1ee41aa401381960accada400b808238440228fb501e2004c810800b0906409c00ac4ef23e9002e00a902907623c040208e1100760114005808100dd00562a1804480270ec478080411c2200ec022800b0026409c07685432052485c0374013808a03c4277851b01e201140278e9d09de004c8128015042a40b427283b11e02129426280171ece154c2a890290aea147c2de80491cfe3e62024c10b030a021200bc0f1008a013c74e84ef0026409400a8215205a139404f80411c2203941d88f010076002c0ce813f114a3e643c081852b4100560208e11008a004c81283b11e0203c400b902709de01247b3804f1d3a039400a902909c60674037813f0f023e643ca81ba809f131c9ed40498a96011200bc04506f6002c0208e112056121c1d88f01007603b403e87550efe46e4280897b008a3ed407888a502a606747cc902909f6012400b4041809e3ed400983b11e02002c92680871d3a12bc267800f008227cc09c8a32809f01147da85d72199011602790231f6a004c81283b11e02002c0499027008a439c7088c53007603b404140458126409c7da804f0346408c009902501e235442de806b008a3a7407484ab21ae11ec152902a808b112402284cb0f2d01ae04990270026409481184e11c22314c03540939f6a175c7da804f03460272035cfb5002640941d88f01001600ec076819700fa40843af881f0a1612942558e731d39013e05f8013204a408c20f84e101b6004c81290231ece02fc05a841f09c211ac02783b11e0204240358fb5011e002c07888a502aa1e4c0a9959d03260c8c8148f99203e024c560861d205609147f88047091e205439f81cb20322b548e983830b6605fa05ac013204a107c2708422809f3d9c8118013204a0ec4780800b1c22) (ReplayFast.packedGroup 6 0x13636d887b037201b42ca85cb114e2a0c5a4402b804a188200dc01b0cda0254364802514b200ac06580c903720b5c07c80f30202143c4aa8dd50dca056c59f81ed0d92003c307805d049e563c230402b91a2005a00dc01b266a570c00d8095223e253c468825504ad006e397801b0732400c1689421265e0f1c06a80f9002d006e0129455001e0f940fa801b12aa4154015813d04ae01340288eb90412075407381c7208e238c3de413d83a622d445888e3165900ae82a825904a2402402688b51d7204f4823401b83ea5154012800f05ae006c8048923002d006e00782550056006c104425585ae005a0fad455000d056648781f50ee63aa2012c2550e5e064c012825511a21bbc2c7855c804b0d6412a802302b2009437286c9001e17a418f8c31012a0cea0acc25502b21cbc36483590b0a3bca0acc6e50e5e0efc1af91d7244609541c883590b5636c407081b902b10d968bc92b486bf1c9427f8722862301ac18880d722010166834805884ab0d7c021825506e502ce02186ef00d602cc572881714a10d7e036965083632d2c0d8864e86b31bbc08a855c86130724184434d834a4fa213acdad04e90d1e0cb93ec868716e45479570862f0c5c011431d8d920c72040c6b30d9256fa008c08100210cf60408744866302047a5432f8102452a192c0811f350c660408c688627020439c430f81021cfa184c08110fd0c1e0409160860350ec52c42bda366446c0b682bd2661081e09c8627060106b639586db0d8e081a0d5c1ab035a3c8a179c0b7168d0bc62ad82f3179632dc0078a4b16f21cac36d8cab05e230f428287d111562b5a178c2f1195a223465b42f3996e0bc43478cac85e332dc0078b790226324422182f114964c4c98281e705be2c8c1e78c0a85e3003c5bc8bcb05ba044c6488443260a292a175cad705c33eec64842d58d0a32b2163c72d032506161df8a0703090ace09a8692855b09cc13c8ff884ef0ab413b82791ab90ab669e82731a7d07d648787fd04ee3ff20c4c6ff0e0e104c93441878c6a19ba097c335238249a408f854c825311943f28280811f1ccc9c4408b9eba04a2044d2cb01fa59a2030c06101e901be037876c8103020404589530da6022437a408b8102065c044c00f10de1e8404580891276263c99d88fe811b099c0a081f4810304bc4b78081011a023c0078908811f023447f8081138204bc04482fb031222740df812d05ce24341ad808b01123a147c4804f1dc90236465800f127623fc0458089025a07dc0c34081801e0bac045808f0112020449b88dd05e20c3a040c1891382020439586db001e0bac097808d055a06fc0a282b3130e22dc09683af1dc2099c4ac42b39ea6266416a896a855b0bac47a88f1055a2262040c2eb0116023c0448081134a0bcc4824081858e0bac04082b3192e2664045808f01120bc2159c9c114420204175812f05c225ac4cd82b307360e5449b895b074e210445f42b385d6270433582b285c30204045808f01120b84341898905e314945d842e18116022477f808b011e4ca400489c10cd625fa040c2c711ee0b8441982f101010b86175830711e9020647082c711ee04bc47482eb13821f9c44382e11dbe0e5413386890cd60202178c2eb11ea0c1c41982f0860f022c047932911e10bc64e082eb11ea022c04787e705c20e54177866b11da1db44788e0f11f10b1e175812f0116023c17888e9120a23d49a882c7106a23843fc87e905c20bbc78a933285e30bac045808f01120bc44d282f3976214944cb42f18116023c996879f22364d444ce82eb85d60bc418482f1138204bc007811511ba24a41798b7e85e304bc0458089060e0bc41898969267604e46ee4313860e0c4c4e0831905e74cb43d387a510961fdc1f5839f05e50c4e18c82f1060e022c04483250faa1e94189818e864b0c4c893431985e20c1c175808905ce2352178c2eb138a0bc44e086c7022a1cac1928c1112a20e5418c9342864b270439586db05e204bc192895712b21b34454432593821cac36383952686254c18cd15f0ada3dfa183c12f11d20bac482811511ee270439586db11e21b3444c42f185d60bc41838905001e237444b87e3022a23dc4e0872b0db61412189c115001e2dfc09688c2860f0c1c04580890626003c08a8b7f1eb2325a189c2eb011602244cb83130fce1e9499d830886270bac44b8308860f0bac4e0808b011a4cb43cf91b3112e0dbc1cf8306861f003c4994307860e0c260078942860f4cb43d3884b05e721c479142f1825e022c474800f05e224a2175c12f12de022c04682eb265a1e7c8d9936d05e6260c341895f00de26ba179c08b011a0bac996879f23664db41ec895e85d70bcc1ec806f05d50bce47282e10fc61fcca4142f1912e1f9c3d281bb115d0bae47c868311d90b86097808b011a23949b688e885ab1b3445f42c7875a022c047935122665322160c1351c590ace341898083830704108412f825e06262ad89c0825f0624159812f119e0624159812f1342003c49f82ad132504be00782c1025e22dc0978933011e022c16385690ad61ab435286a90a464d442c387330d8e1b7c4cb91d706aa3b14791895912920e7c2b087db065e052c2ac89190d2a056c23942c7811620d43d381bb11e104be9a782c713fa04bc46e42c7811e022c9948831104a4d3c95b81391131)) (q (ReplayFast.packedGroup 6 0xa7c0cf82791b91014601c86ff0d62037439286c90d661b1c5b38e430972044c3378b3f026d00e625280dd002a004c36486c709ae13bc089866f00a233b46b58d4b1afe367c01c80e704f2019414f819f1105037636486c70cde437469c40158d921acc35886ff0d8e1b2c00a80dd00be56540ae8243045219440e88ccb03a613cca07837d0cfe2d9c13181cd03aa1c945638d3883ab005406e824304521ac4359805f2b2a19440e886c71996074ca0781cd16fa34e20e9cd932c0d074600a80dd04521ac412186b300be5654328815d0012061e35985fd0cf1037600a81130486037400a818704861b1c2ae81a58bae34e20c3c54b02261b2436386cb0c3e15742eb80ed828a03b20aec6c9084e12e422c4015802a337c6b8805f02ba08b46bc95951ae6061623f811282bb00546b8801304ae258c0ae813d868234c200accdf002a35e4094c4850225005609480150d921b1c116800b02ba13bc337861b19be004c6b180eb1af61ac435b86ff0a86152c3908d7709363484275819d04320b246b78d310776357a00ac12900261c1c37f83e5082e04046b18cdf1af604f46bc801502bb1b2435986b10d8e1fd209ec0eb051a596a094c12919be35cc099c479022504a600986c90d8e045412b8647000e35e208ac6c90d8e061a07dc075018204ca028c051249e037609b80c1818210ec67240c188ee11fc67140519a0633fc23f8cd0805b12142408ce8804f044c38286c91b3633b423a8d8708a219a4153805307b9004e00986b10d6e0144060959100260fec02883c101ba057406080270a8e00b4b0440dd8182014400980270d621adc1a583f72b1503060288223004d0146028822f016d01460608013059e009c35986b10226014406980dd08e2074c32882490309014600986b70e0e03ec5a5841b00a103ee363855d00261b2436386cb036e05141408d0681db08142428cd68183091c05bc7050d921c1c37f86c70d96051414540138252009c36486b70e0e1bfc363813d1b5e275c0098249046602dc08180c103a64b6c3508114816f009c0098113049608cc124813d0252186c38286c71aea157466f800b01da11f40d28d731ade18d42a58d7b1a42137c10c4013827a009c6d789d700260b6407d80b70252044c9348d791aea121c66f40138d661ac406f8012816f275c6d786b30d62040c05b947905b106964eb82b10aaa4b6c1f08103184904f609480270dfe1b1c09e903703a206940f58d3083a30b2c5d3869f07c104f609e812924d104f616582d3004e1bfc0e88787173225ec09e823f1af1074601381291ade1adc38386c703aa07420ebc6c70ab907566b786c90d6e4ccc10e41d1892639da094c1d102ba037406780270d921adc36386cb0446126cac58249122628a469c81291a0d074601386b30d621adc0e880d101be0ac415782a50025074697080270d8e088c016855d0e0a1bfc0e885dc805b1c14364810303a6034c016851a83a71acc35880b70c81074601382230d661ac435b85470a86505c24d4027804e071e36386c90cdd01467fa95ec804f1b2436380270a261acc02881cd1af2071c1238ced007a525c0e990d50caa13f427c8d9b1b2207446cb41d38d66009c0e68d79045e35643638ccb1b42074c33c41cd8d8e1b240034051839a1b2436381d5258248240038d7900a2091c1eb80b70359075636380270d621bfc3658ca3038a330462586cd14b1009e01381d503ae1acc004834710de208c6508683190e044c14193751965075e01386c91989075636487e500863312013c1d50d961b24363802683ab1acc0049497000a075c33a8da103aa08bc6bc41d780121acca4b8b671b2e19e426b865509fa366c6c8841f03ae201440984a9091d075e6c88d9b2a1e1decade877d1b0d07566ac81d38c4a116c6c841cd8d66503a0e3cd4b047635e20d6cd9b19da044cade926f0906361a0c2ccdf02b735d423e8d72827b1c1ca0e8dae822b09a46b740f384c6525c14940e1a85a2dfa06ac00f01ad030e120824d0c2502ae1008316814b0bd4456400980125942050cb1d01371a1464d4059a0ba226a028c1eb1af1002600780250012014402c8ab9073a315c0cb886f0fa20c4202cc04300b201760078a8680b34b0408980510e5a396c0128009001e0e7402c86e513ea17a418e81d711ae160c37783d306ea038458783ff2a0e3b8c38f85dd01f207ac06b948680b3560c1ba838c80a30144004831480a3003c1b081e300a2065c43787d101ae0c0a028c00900a20d82004c09b0f961cb448c92c10b4a00241ea805d0b06235c62b846d161e029c2ee90df0186244c213805880bb026c1e7872d06c2003c0cb886f0fa201740f1800f23aa3f34181409b858e003c01286ef0156026c0508027990a56ec82e80268143010c0078bd1022a02845b58a7d039a2dda050c00f0dde0a04a37409b858e0292045c14100dd01760c9844080a3078c045404d801e01aa015c6b90d7a02f41338a7f08322e9a00dd44d0c6e222a00bc01722ce009452c80170dc61cbc34a872307ea0efc1cf8f8f014255dc012800f038a003c00d95c904fd006e007846517b62bbc60e82e70a9e026a00bc01706c600941fc84090e5e2ebc1de81850095005e00d802b00361cbc36d887b04c2013428b891908a201444a380f92bca005a028c00f035a150c2398ec52bb5) (q (ReplayFast.packedGroup 6 0x342411a8d0b053a12ca01dc03b03ad011664b89d916fd00ee016801500261c1438386ff0d96177407e92d50482093411a808700c60a5c1b083a109a619d402889e31a1e344c1ae8d091a16000430280d8807300543649596805b0054364813d1aea044c016848108f635c4acb8d72805b004c6b180150d921b1c6bc82450cde350411c861b001639a40438cfc802b044c01d8039002a004c36486c7005a33a466d804519c6013c1298cd90cde072430d95ad1cd21eec668880d20a258146728ce709b6107c235404f8d9200b40228ce3002a33a4834842519ca11ecad44045802a00b4674848119da569c00a802d19d211d4672848119da1b24363866f0c6a33bc26f861b007603bc01c8cdb0026093c66c854b065e33540ce8ceb19ae172c878402d807600e400a80130d921b1c36595b7008a355c0278d8308f200b46c68d9b0cde186c6ba82430a96351c69395af22fa1d548f88161028a345a027c015008a013c6c6847f1b36017c1218d7480bf1b2436380151b3619bc30d804f1b1a00e46ab803b1a8e56bc73487bb1a022034b028d95083e1384235404f8d92114400a80391aae00ec382842520a241a4aee8d011a8e186c7344045807600e4364848308fa121c0228d591aa63554228905112c608542528cf71a7603046ad404588fa120c0228da9048635c44b18d72808b00ec14e84830072005400986c90d8e094c127866f008a04dc6a1842520a208542a1854b148233d46a68d491a3a342426f819d064d011630d829d08fa120c00995b72b5e1ecc3da917d22d21d8c3aa91f1008a51fc31a854b1b12150c69184df064a3612022c6c90d961144334883d094a25f40228d1519fe0584b028d251b16151c8e084d91b1e0c646be40458d961b2441e90510002152c0b08cf2807700e400a80130d921b1c6b48cdd1a9e56dc01d875522fa044c241847d090e35946b38d6b12c608543378d3f1ada551201ec6cb028900ee00986cb007a01fc01d80fa807b004c0b78d650d9211f46b3842520a22904687807b0a96058468f4039802a00f436486c7007201140038d9a808b08dc6ba40398026011401e87050d6e1c1c37f86cb00be038c11b806504de039c85688b506460d5c1998339071200e46b58d4b1afe34a413c819b1a06013c0d0835d0652054201cc6c90d8e1b2c01c810901d503ee0a28d0e81d71b2436386cb198e4f540a28d0881cf09bc11b86c90d8e039c01c839681cf004c6b58d4b04e23582032c0e3046e017c0098045007a1b2436386cb01ce42b4199833900ca00e408480eb14523422075c6c90d8e180c6634065802600540328d6b1afe34a40cd8331035a3682073c0e3046e017c0098015008a56dc01e8707051e039c6b58d4b25de3582073c6c700722cb2071c05f002600f436486c70cde096202fc045045a36a40894045808a08a466f4045807a038c67680390d8e1b240098cdd002a33a466389bd0d960114077870704b2336407593d503ce0a5c1479605215a339c199833909b2338466a829f03360c1a01ec0fb00be005407381010c76191c6cd8da1007a352c1148d78807b0a84364803d0906361c2289051094a12cc681403d807a0a8413d944482030054073805f020208dc08a41379a8a351a08ac15b0225039e02f80e6820356f408940fb80be00540098d6b1ad2337431d8d6701db11f4089405f81da004c02f82291ac503b6009805f19ba00546b484870c3634fc6d1875d10a603ea02fc0ed002a017a07dc665018e198a02fc6c9022600b423f84871b1a360c916864708a2414402f8d9d094a34040608d4681db00543648ce9022600b423d8ce319ca1144828922d0c8e1294668805f19de3364060c2a1096500e635980090fca077c1f340158072195c00a80130d921b1c3658113000e02d412c82530446030407d80ed0c3d03ee3648039016a195c00a80130d8e0964129800704460304364845109721b1c00386b301ba191c33c40c18226004c364854b0182062433491c081d733643028ce280a3004c13b8cfb19ea09c467c40398202044c01c801500261b2436380510cde0ccc12982bb00660a9c96580fa80a3014409b8101016a005430d8d391a6202d4009815d046e152c6978d2b01d613ac2718d5b1b3239a4aa98d0481d703ac6968d1b033a0cba028c187007202d400a801309e649fc5278d3909e649fc15f89450c36004c36486c70d96045431b819f01ba496c96180f70502343c0288d08833f0cd406e4187826e161c35886ff0e4202d436486c71a721a54337415d8d621b1c11b8080826f02d469b86c70b8e1572080c0b519ad00e636390ff0072335a073cced01c708dc66f40b58d8e43fa01cc0b50072005400986c704b2094c11190ff0026062205ac039002a004c05a80e3020243742eb851f09de0fc2071c6b10d6e037431d8821069e062206ec6c70aba171c1f840b58d8e152c2ae85d7022602d423c8d34816b1b1c2a5855d0bae00e400986b10d6a02d411b818901023ab469986c908a214540f040b5807200540098a4f1ae21b243598451097219e2028cd0b1cd2000201cc039038e069201cc5170dfe1ac406e8725002a004c3838039052e3de40c34039894a1bfc35880dd0e4a1c14383803900a202d453d80dd002a004c36486c70a3e19bc07180f719da35ac6a58d7f1b3e340c6d08065007a) (ReplayFast.packedGroup 6 0x99c07940b581ce005202cc8db0029010e05a8136804b010c012800f0bf2016419f40438236009602682fb01ae0134021819710de194c0f187d1220212940128047159e300c0c381531865011e73c804c804b1a140968025165e1b3c48f89210dde003c0e2804306ae065c43a884f10de1f8c3e8886d0fca0f9403680e5164a2c1caa591d5008e1a0c0f28b170216082c45a821f0446059459585df0d821ae4082862d0e921a24345810d084219f42448313061e12743e387c1002a0b1412f858b1bf240ec822839f0361042e023832300160534998928f02d2042c1cf833d28ae178ca7b87490a4e00520c4c575002904b600785f90086065c43787d10d0615145ef80c5057204b41818187832e21e43fc886f0f421f944db88d907dd03c609680f082fb14cc00a40b78b0602da0bac197002105be837906b0ac63e7a0b0c241266904565448253039604520aecaf702722c720adcdeb0ac638e209fc13f0225001e00381fe82ab001c5054151800e055209ec00721f501e60038078826f001c5ae4121800e217a08ac00707bd044600385be821f001c1fe4109800e1e72080c0070a9103ee003924a81eb001c5aa40f3800e3f92077c0072a8d03ae003955c81cf001c76940e3800e263206ec0072869031e0038f508183001c9a140b7800e3b3205ac007273902ce00390c2814b001c87e408b800e1c2a044c0070d890216706852d04ce05f4560883a81030bbc037407f9eba2f0a035c6ef0aba00440f1800f00d501ee21c83aa80d71bbc0e284ad1eba385c5e181351411004600881f10dde003c0e2806b01ae51ba035cbc3042e2a52032c5810029014e35386cf0da60bf459d401180862f4c029801080c7037c172405f82da32c2029c019016501461428004809f05ac20c933701e61a8a01cc443022500565258ad7009e003c01c85bd002a12440288b4f16f6165c00486f5196e21bc43b8e671e2e1e843c7818b02c60654087805280a32b5c0078491007216f400a80510872017c2cb8009196e44f4a69886f104653ac6198bff001232dc89e88790ff20fac1cf8817177e21bc3d0818b032209f40b4937d1635017e028843915ae003c248804f192640e415982b529d60b74171878b1056058c3d3818b032a014ea5c817480a3013c65a8ad7001e124401c85bd002a165c0048cb7239644f4a698e1705b621bc43c81e30ff20144222868518662ffc22f8b1a80a32b5c0078491007216f42cb8e1703c6372c82e8c8e809f156c01cc00f00722de456b804f05c232d2027c00f16f2302c00a8c3d15ae0bc41d38841149500e60078b79009e0bc4028804f002a00e43368c3d05ba0eb437887d28073014456b8015007230ec8a18a488073014c386805105ba00e400a83ad0fa61a1420381e301ea2c8a029c0151879014601c8bca809f003c56b8039179632d403586d305ba53445254039809e2c8c16a899f007232d400382ef0cda447c0cc404f822600e465a82ef06b6013c24d8e7f26b9013e02780510e020e5400a899f05de14b4045826707960f3418d8f75003a00c470383a3080d014656b800f16f200e465a8015187a0bbc2748cad192204e422284431ba61fcc0fe404f80721c341788cb4804f001c72c4015804e00540268cb4804f00541758cb4802b00540348733004e13a40898c0b15ae324424c8cac807b0acc421403b8dca21ea00ac015196a00e61758026806f54bc0f84027801e2de200ac6df001e292c5bc801525d232b200ac1131796324416e84432609004600783230022010c5598b53102e288a009c5f7005e09ac17a80a503b63d92008c0090646010c664800f0646010c3778ae5038a450c5284007802a1b2436380070cde093411c82450c3600ea003c0130022005403a87050d921c1c37f86c70d96021c2a5904f000e36446bc8241004e57e406b835c8027004c00a8039006e00f4027402d805a059a027c011209e005436486c70226001c6cd8d9108ea361c9268d38807b03f49724037806e00e62a18013802200543598013007200f406e8235282a022201ec013016a34c201cc6c90d8e19bc30d8015048a093411c803a8027005436486c7007219bc1268239048a186c00880131a8235ec6908d771aea358c00582a109d6067407783088077005400980871a82358c0058e6919f900e600880150d661ac41f880390c9a088c11a80b6807300e408987050d921b1c003845b1b0e133474340378022005435886c704720202016c2b30f150046008802d002a004c38386c70d960904043829708ca00f40428d091a1e09e45964011805a005400987050e0e1bfc36580090076090400880372356021c12682971a0635ac6a5835d04f2013a01bc009002a01d436486cb0fca031c64f8a55170e2f5409a81670f22473a008c689005a42ec1cf80150076090407c81132356438c043801d006e014c126823500be1f2402180630cba01440088d43016a12046a34011802601946b28d1f1a1e353c21e801080cb0a7c0328d5319ee10fc2594065839256b43d987ab1141018e0098d031ad6352c6ac81211a51017e00a80130d621adc19187e523ce0d3a027c9e9163e04d457c403b8076161c00486890d92044c02781111871013e027803b0b0e002434483770d96291a027c04f005901463649592809f0054009808704820e8401e8d0f0002)))) (q (q (ReplayFast.packedGroup 6 0x4cc83a407f8bd203947d8821280ef003c079804b038a01dc12d8267006e01fc0cb80b580f602fc008407f801e1b940e2870103a601fc1cf81430e4901fe088834880ef012c079870903f601ce6e58295051e0b4c98e406d939a577a026d2b70235011e0cd81b1039500ce0ca8015033a067c5ac402583e241f200fcf411e8e158c76d4003801e156c0e2800300da00942ad801f023603542c1873501160e4401987d51052011caf78010808f071c0ff4003821e000c012c55b00f5000e007855b038a035439a8003004a4404893830303c6011c01381530169011e05b8046804b035439a87d50f4a04f405b819701e6453c03e8046800701b42ad8003001e071406a8735009a00940cb813c809b0c0cafe8032804b1f543d2914f006e01f4096401f8ab6003c0e2855b00ee01cc01283570b0e035439a8023003e01fc89387cf223604f405d81970a4a4b244ff8567091a03a4023401f8ab6000c03b802506ae008c1cc858701aa1cd409e85c508260e7c89385a50f9e1f5485b8829003e44d402640778ab6012c039c55b004a0d5c01185a5001e156c01283570b0e035407381c500661f3c02989cf006d0096001855b0e6a00942c18073265e10340dc85cd01ce01dc11081c701aa01eca6d8036806700cc17f40738b4a009405b81b3004a156c03680e707c60afc15b950701c500962ad804b0e6a4e242e2813c8007156c16880030095007e0f4853a8007061c084855b01aa1cd42c18003036e169c2ee801f0802022a00fc08b036a1ba416782d705a2003c08d839107e6100c78e80250bde081400f867f0c8a387478f80390011007e74a80eb003e15048718072840b17bc374867b155614fc07541b58446166a001c55b021604240018b4a830f042416b82d110aa2e44960410982120b44087c55b009504260848583021e4b02084c2d10ab608140c3804b0cae160c16882cf0212447ca4a8610830f08142ad810d059e003c06a806d0bd2061c30881450e7a42b4793800b049606d46df8f2101da189479286551e5108162ad82d101c505960b28436840336fc0998f2083ff06540c441fd9c9e39246f941f583ea3f9c7f681851c0907d60fa80ed03c238220face0103b63fa20f9ceb720a609e480341f1a102158c7d1406b9376061403541ed92ea06146d5402f838e019461a81cb031200bcaa441a58d36070c0d295e083cb06540a18014822711d408941e188f6044a0efc4830225076e243811283af120408941d588ee044a0e9c55f0b0907462af85ba82ff157c0bf40158aee00520e6c5790029072e2bd8014839315f400a41c7893a00520e1c49f002905de0bb80148363128400a41ad8b4200520d2c5b30029067e2d68014833b16c400a417982f200520cdc52f002906662988014832f15fc00a41958a5200520baca0702e9064e37283428323156c1064093928a024a0c5c3fb0699061e2f4836482eb0e542494071872a01c20b2c5f9086905064688140826f170c8968fdc80d704dc0358ea504e23aaa035c2ad0be90096026806b076600920aac6d90689045683482a7044a04520a6c15508e500ce16f82dd0065050e2d78014826f3fe474c8273200104b634180098012331a090c0090601046e0048a5882230024232410d8012332a085c009138504160048de08097002402540f380121882071c009072d036e0048c4a8177002463b40b580122ef2055c009191101fe0048ac480f70024577406b80122f1202ec0091659014e0048cce809b0024653404780122ff201bc009183900ce0048b9e804b0024602402380122f6a008cca300130044004802303f607c402680d5113e300c004807d0021008e004801103f605d4437882303264cac011800f017604aa008c02500b90026004832300210026023803703e208040f981e3006600243f285e912f601340298c97178e2bfc367806b05fa1ab437a886d06161a1c85b80150aca2ee2035c0370fca00248e68bc680a7011c01b8c230872014c3ea87d7105221e43db4053808e00dc0f881e3184610e400487e5009a003c02982fd0d5a303201bc06b032e21bc3e88047009a17a446880ab01b6011c46885e9006e008c6e584390b9e0eac05a40378012329402381430bd2234404a80ab186604140f18dcb021603ca008c01103c63d740264033821a013401b91d910de1f4401983231f8a078c0084033821a00dc8ec886f0fa201fc023804d00660054071807b1b95038e03585e90156234406dc1e303e60bf416d81108067043401b91d910de1f4402385e901562344026800f0afe038c2c38033023600440f18c211f02036a019c03300620cb208dc11b008d038e086803723b221bc3e880470bd202ac468807f009a0ddc344942728fa008c0f183030272038c54a411b8bd202ac46880e2806f011c086807f009a00dc0f881e30d9e42c43f28a08821b0024026807f20ba296a03fc009194a01fc619810d01ce050a086c04d001e01fc619806d0022078c8e680da80ff011c468810503c6008c03f8dcb0b9e17a4055810b0221041603f913d10de1f4402385e901562344026886905fa0b6c6018105022101fe026801103c601fa085c0470fca01342f681c304b63b1c60140478142011c02681350571041613585ec81e7173c09040db9f8a475406d40e78b060422072c0890832084421983950422) (ReplayFast.packedGroup 6 0x46491f8a8480e3001c00b85c3007e210c3f1859080db00ec036806f800e003c5528ae5159e0b7c01c80d7207101b6820800480bb001436d92e90ab600ec6088adf000a156c64b86db000e1ccc0de82b5087200e40f48c7d025a071c03281a50099015e33680048043459c002400b800a4ba43368fae800f0014007855b16fe001c36f873325d23a5c8b38363170a195ca168b6f171200e42f0800b104e2134304854503c60e6479a82d127123434883400b801e0a6a003c005001e156c36f873300423a5c1b18145000e09740d18147271200a2003c005001e156c0ee802106c6002c0a28b7f000e0b448c58ee50053001400786df25d22fa2003c0050dbe4ba41b180290a8e152c2a0814b000e170c422878d02c6003c01980b72102114402a8a46806700142ad8e14800f00141b192e9001e1ccc9c48417081a100c1c888d3049e001c06b801c805300142ad85470a96150436f87331d8a064c1aa93ff02be047c3348089016e19c4541805706820096321804c8017001400781dd06c61b7c74b823900160914125808725d2156c5bf83e51bde009475b905303e6401c5798af500ba47da012c0050dbe3a5c125808706c6156c86580fd0a3e16a487c8642804300140ee8363000a003c0a2855b0dbe1ccc37e80212876021c12582991fa2432c07e85a88043001400781450ab6008470a8460804300142ad90f91cd61ccc36f86fd010e092c020845d249a069c872957501f20a64207802900420974019832b139a009202ec039026d016e528826d14ad015e32f800480a7404480b8113202901368f48516809704a40ea8e40806f00dc0ed81d703c238da01bc0371c7e044c7224047a14e04cc72640438086011c025804d025202ec6f8404da13a158c7d3404b83b6075c0ad4047808e076c0eb8e3c808f392c09490a0808707f453a81df01cd00de0ef80ed2135006600c816e806300140348c1115c231fc186802f80ca3cd2016c00f0d75009e0a28ee4804704d40164019872604cc018401185a209940f7924480130e64a0e82cd1bbd0016004804b0012006406d8043000a00dc07980530022053c01140118012006407985e90022009c0ca8ed1038a010c002803701b6014c7d6807a803300240798095001202ac008802303d200640e282dd009a40e2013c221001200bc0138036805f00442928009015603cc037808100f60ba401181c503d2080a013c0b501e50026013802f00120044071803900ae00640e2805b006e011c03d8c5f0045016e017800900ae00640e2801100720ad403d4057801e00bc0718027000a01ec01b8009002200e415a81c4808f02c4002402f80f6004400781c50222011c059805d006e17a416f802f0a4a05b415e879f0f9e02740c7404791a200440a0800f00f600dc02381c480ab161c2c58058805f06540174047808e02fc03240478bd2378ca7180bf0f9e071c8d9867f04b609949988169008e072c0cc8034804f1574001855d0e5a010c02a8027016501562ae80430b06003c23780fa809f050c0f285b50e49010e079804b008601f401b4043801e01dc02181c500f6004450b816903c9013609a811a8087010c3ea88290022003c02681c480870044372804b01e6003c0e2807b00fe02fc01b403f80ca0292018d0771f42158c839401d84023c7a00ac197035a0052009c06509a1001601f82ef26ba00143308013022e016c0184013800a0da4330823b000a0da41338395007e443c330823d05de55ec009812101fe0d4c11394e680270014330803f05de4d7408e81f900610016039804f007e004c00e82ef26ba099c1ca910f2af600c4092811d00860014a7380550342048202ac231045602f2018c2ef26ba099c1ca910f1ede55ec50881c1000a020c021401385de4d741338395221e55ec08b807100aa00d45088013000a1bac072401d807e0bbc9ae8267072a443cabd8057003a00c40bc8085015a03340364085aaf600fc02b82ef26ba0494296833504ce029c5db8085092e19f427e936880af099c1ca805700260ffc405405785de4d741ca82671ede555c296833701ca1afc50880a3176e02140e18189015e1572027c0a901e500fe01f804f280a01cc133957b00120e5404980bd1802015c00983ff15b600d49ae8175022e05e408685e103d646740e2807b004605540084093807e01cc8d3806101e500fe02782670cc20da40c593e914fe06bc11e823b007e0482027c267072a298c44485ff071619c427c804f011b099c2ff82f505ee222453184f9072a0e2cabd808d012605dc06480a90545032605680211399024e13385ff05ee222453184f9072a0e2c049955721aa071c600408d84ce17fc17b83950716298c06480a32aae06c456d404faaf60e543308369044e4354169804f0d82099c33f809302ee0634218874680e7088417d81410102014c08581c5072a099c0a0808d2b1201cc06d868903c6192c01140e983c6081a059c221020a017403d80f1072203a439a80b3009503a60878023002208840828109039e03a2084c221021e008c0828011039e0422096c065038e1332087c22105f60444058805d044201ec078c0db023607dc078410981c6012c2f48059038e01940ce819f24764a5418286e902a103ae02c81c70b0e1802074c1432555039e7d590ab0ac642a205dce470ac6392a05bd06d1c4e)) (q (ReplayFast.packedGroup 6 0x14e29e80430032151c0078145024e00dcaf280a515b204ac0034043803200dc052801100da01a40b488c500861afc6d985590c32050c2c3800f005214942b38831104a14dc29a80391261010e0348089007a028c0ca4019806e02b40528087015601a436186c10c2a010c3288767016602dc04c814300a601bc33a800d007a028a006c0a5010e02ac04a801b001e01b40348017027e003400c8a5f139201743668a6880a71b0c3608043013200dc05980ab010e0294008800f015a01a432887670c2a02540388073002e04fc02985390e95026603480770132156205bc037010e133c05580a50ece001a059c00f00d20374a9f4043806e029404380ab01660a4405a84cf000d00de03680370a7e150c6d9810100fe010c05ac04708b5010e02181c880ff01dc008806d00d20e0404d807e816701b46d981010a8601dc5fb8011001e01a41bf80470299024e05e8889266e099c04986c114fd002e0b0800a8163030c00540998132002a057c181001502b611a800a8157091c00540a9845e002a053c23b00150296120800a807700ec00540318062002a00cc01914cd01f6016807d03c2076c6e2407d9b9a03b479e406b80d60032023c9b10a8601f2008c011001500de005803b006e011a051c09b2aad01e62db84f300f102860b2803903d22d82009c1ed0025013e081804e807b04940918088804b00944f0803c80af2b7c05c8ac28097015c88f40478142012c02340a19c76428c0c290988007000c083409d800605aa002c2750009026e0d580048133000c09740978006086c002409580060644002409380064fa2048c00500060bb2033c00300cd01860018060811f000c237408580060312041c0031b810206205800480ff000c3c1407daae6001203dc003280901e67e9800480ef3c8c00240738006231a038c003135901be45e800480db1cac00240698db60012031c0031865017e0018c2c80bb000c532405580060f6a028c0031889013e00182d88083000c512403f80062d5a01ec00316b500ee37d80048067000c62640318df20012017cdb30a7e031a016c0050006156c0df8eec80530064567402780322752012c00314e650ba010c003037d0066002801900160d6c5e1400b800a156c007800a8037156c00240198006001461980191486450c45587d10dbe3294395855b0a0a325a00cc00f16dd00461ad80048017000c06b802c801301547c64003800a0d8c0014007a56a04ea001c005001600840048007001e1ccc0a2944b0cda035c0018acf15ca2bac54a8af10d0a00e436a85e105ba29bc78f86af08a214940174003800a1ccc001944b0cda002c003801114a2326c65d8bd300320b7401181df18b50046002800f0006035c0a2800b0012001c0088a4317861a141738b1d1dca02641cc82d116da0a4c13387508023001400187330016008400380390d0a006c50489e705ba0e649c482d116da0044393804103c6279200dc00f01ae14ec41587d70f4e001c00581bb11560ad481c8169160206a45ce4019800e00f42e1400b800a01a40058009000e003c0a280d51e4a006400d8a150fc2300c60f82b3108601542e0401b800a003c03481450016035479289fb00de001c88087d50f1e20a401280271e3e14ec3428451003600bc58e40278072077c0b38a42804b001c64d8a51056a00760ef80228033001406a89fb0006001c0188c96801700cc0054017841e36ac0ea801393f23bc2005c003000a0024399851704ba002c2628013029239bc1cc840d00c60e92009c0050a2e002c26284b9098e0974004944d1e6a005c1d28013124e182c5b34013881a19a4af9817b2226004a00bc0050a2e002c2628f3500c5004e00786692be652bca9589b302b229ba005c00504ba145c0048733001603f428f80df0026105c0a4824b2899004e1cc8156801700148b3800b09de399422d8024801700140098009002e002c37085a902060aaa005c00b002f097428b84bb00ca190c0bf82c30031002e28b800b0026097426985a909da032c0818bb3038e001400483e30e66105c9c481d1002e009c00287332712003c03c849500520072013c009049e234c2ac40178d7e0144098401384ba145c2648f7901ee013486d84ef25e200640e64009800a5154336800500260024036803b0ab6003c00b8027028a3c9477b825d1c2a18fc28c81d8804f001c00781390136057200bc00500da002400b80130ab6003c0a28f251c2a3b9200bc007001e04e40ae81e71935004e00294550cda017405c8013002e0024050401b800e0ebc5214017800a001c03694550cae00ec09c8ec9002e1aac35682db05be10bc29b888b02e2209c344820b0036213c3158c1a802f0014003806d027200eca2a8c5b05fe00e43e787d5236620a447980650cda001436d80070e66013c60b4013800e01b463a8139002e003c013400980ba002405c8070801301cc036803b000e00fc0488097019e03440698991130a2584009800905be03a201fc0050e66017c01f80172711017e00286db073221441cf805f000e00ec0c1842f01aa179202fc0d500da00ec0038c0318ea017c01f4071800a0e64036805d00761b6c003800f00ee3f3409c899110a20e7c038808f000901de002807328aa003c0a2814680e700142ad85171e6a13143188183000a1b6c1cc8851079200ec2ad873305e6) (q (ReplayFast.packedGroup 5 0x14000957b001e00440018007059602a405382d300ce0184330809300561b0c36082f70832084498b8ba71f2610c40bb80150a3a03840164007800a0004008800706d2099c1ca957b0022023403d80831802027493f400786d2099c1ca88890cfa01ec60084c300620302002c00f003600040018b7f15ee2e3401f868716c60044004809e8007001400d800305f600445e182b300461e2c421807502c6170c0a280210296076c19440058036000c0088bce8007000c00080330006018c00287cf26fd001600d90b70dae000c03182dd039e40e421c80050256001c02f868300a1001e03281c700b204b40cf804c800b001c0758084800738b40008ca5224e1f5442382dd2072000400d80030582330a001c01d0b85000600d8003000a002c28b802103ea0004001800508a201b46d98c0680170004001800500161142001c00101360a1c00681430006555a006c011118a01a403f80170ab10016000806d000a011c2904005800a006c010800f000210e401a800d00ea02ac04380a5015a00a42f887670026016c41c813e802705147788e931f920c847d9400d8032006c01b8001006a10a404c85b7010200140068021001e051403690cb098e13141d2802f002603041bc8049003d00d6002800d00360004008806d00d20f4400c8079098a0e9401a40378002001421583d100320014000842b07a2006c034801100da19a405786bf0ab2003426282c3006b03040238114803f01ac5374005801a006c0be8001002201b4034804b089e0d442f5801f000a089401a90cb0512131402788fb04a6183407a403582fa00340258001089e17ac00f85e90036008405881f4803f003c0a2806d00d2150c6d980b501ea25ec451801e801b003c0a28001002201b4048808f005e00d40258351001a022c0b984bf186900d6007801100d2000407786692be60f4417c8017003100be03684c501150066007814501ae01f200bc06d005d0036007801100d203bc025844f11a200d2001c0690cd217a401e40018036000403c851f01fa025c0078145000600a401c92b5126236dc0948ef08007000404b800f028a035c7744001801e006c0068037010e025402180170052004405680a50156000c5bf8045005a000400c803903ae3c1c77e8f1b03d2036200cc20f20720b745484003801e003403b839f006e021c04a8043002e006401686170552000a00cc037012a003400b800f01ae3ba40eb8ef0802f003c03680692a7e02cc6d98e1a801b006400d853d018e150c0a18587008600dc0528087015602540078145002e014c0148057099e431c0238677052e003202bc14500ae00b4050912f0089) (ReplayFast.packedGroup 1 0x3b0002000c00789fd004e001409c8a5b008200447168a08800b277c001c00f01ae000c00780010022001402a8025003605140108ee6800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35051 : (runProg 6 (evenMask 217) (s35051,get4 s35051 0) p35051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h56 h64 h76 h78 h84 h100 h106 h107 h108 h117 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35051 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,Z7515,(R u1 Z4 1)⟩,⟨(R u84 Z906 84),(R Z4798 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1643,(R Z5544 u106 106),Z1643,Z1643⟩,⟨(R u54 Z2572 54),(R Z6786 u16 16),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R Z165 u20 20),Z3880,(R Z7760 u28 28),(R Z165 u20 20)⟩,⟨Z1103,(R (R (R Z4949 u56 56) u78 78) u120 120),Z1103,Z1103⟩,⟨Z1830,Z5736,Z1830,Z1830⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6932 u16 16),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4112 u56 56) u78 78) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5219 u56 56) u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2030,Z6082,Z2030,Z2030⟩,⟨(R u126 Z3202 126),(R Z7097 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z650 u78 78),Z4523,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1485,Z5401,Z1485,Z1485⟩,⟨(R u126 Z2382 126),Z6602,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3424,Z7276,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3707,(R Z7589 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z950 84),(R Z4831 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u1 Z1674 1),Z5586,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2623,(R Z6840 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z270,(R Z3986 u76 76),Z7809,Z270⟩,⟨(R u7 Z1139 7),(R Z4972 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u117 Z1914 117),(R (R (R Z5780 u56 56) u106 106) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2869,Z6971,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4244 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1340,Z5286,Z1340,Z1340⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z6194 u28 28),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R Z3258 u125 125),(R Z7130 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u71 Z733 71),Z4643,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1554,Z5430,Z1554,Z1554⟩,⟨Z2431,Z6710,Z2431,Z2431⟩,⟨Z3452,(R Z7355 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R Z7645 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z1010 84),(R (R Z4863 u76 76) u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1724,Z5631,Z1724,Z1724⟩,⟨Z2655,Z6864,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z316 7),(R Z4022 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,(R (R Z5001 u78 78) u100 100),Z1182,Z1182⟩,⟨Z1957,(R (R Z5850 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u121 Z2962 121),Z7014,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z4308,(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1385,Z5332,Z1385,Z1385⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6362 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3322,Z7161,Z3322,Z3322⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4723 u56 56) u120 120),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1584,(R Z5466 u106 106),Z1584,Z1584⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6739,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3521,(R Z7435 u16 16),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z87,Z3825,(R Z7734 u28 28),Z87⟩,⟨(R Z1049 u53 53),(R Z4922 u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1771,(R Z5686 u100 100),Z1771,Z1771⟩,⟨(R (R Z2688 u20 20) u56 56),Z6892,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4063 u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1244 57),(R Z5041 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u7 Z1990 7),Z5994,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),(R Z7070 u16 16),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z548,(R (R Z4412 u56 56) u120 120),Z548,Z548⟩,⟨(R u84 Z1435 84),Z5367,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2308,Z6486,Z2308,Z2308⟩,⟨Z3372,Z7203,Z3372,Z3372⟩⟩,⟨⟨Z859,(R (R Z4750 u76 76) u78 78),Z859,Z859⟩,⟨Z1604,(R Z5509 u100 100),Z1604,Z1604⟩,⟨(R u57 Z2509 57),Z6761,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,(R Z7465 u16 16),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3647,(R Z7529 u28 28),(R u1 Z10 1)⟩,⟨Z915,(R (R (R Z4810 u56 56) u76 76) u120 120),Z915,Z915⟩,⟨Z1651,Z5559,Z1651,Z1651⟩,⟨(R Z2584 u58 58),(R Z6791 u16 16),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3886,(R Z7768 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R Z4953 u78 78),Z1114,Z1114⟩,⟨(R Z1839 u44 44),(R (R Z5750 u56 56) u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2825,(R Z6938 u16 16),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z389 1),Z4191,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1317,Z5234,Z1317,Z1317⟩,⟨Z2048,Z6114,Z2048,Z2048⟩,⟨(R u126 Z3209 126),Z7107,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R Z4567 u106 106),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨(R Z1496 u125 125),(R (R Z5409 u56 56) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2403,Z6626,Z2403,Z2403⟩,⟨Z3430,(R (R Z7297 u16 16) u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,(R Z7594 u28 28),(R u65 Z28 65)⟩,⟨(R u84 Z998 84),(R Z4837 u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u65 Z1694 65),(R Z5597 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,(R Z6845 u28 28),Z2634,Z2634⟩⟩,⟨⟨Z292,(R Z3995 u76 76),Z7835,Z292⟩,⟨(R u7 Z1148 7),(R Z4978 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u54 Z1927 54),Z5817,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u57 Z2945 57),(R Z6982 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z440,Z4263,Z440,Z440⟩,⟨Z1360,Z5301,Z1360,Z1360⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6226,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3263 u125 125),(R Z7136 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z742 71),Z4666,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1558,Z5436,Z1558,Z1558⟩,⟨Z2435,(R Z6716 u16 16),Z2435,Z2435⟩,⟨Z3488,Z7375,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,Z7652,(R u1 Z44 1)⟩,⟨(R u84 Z1014 84),(R Z4877 u76 76),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1735,(R (R Z5644 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2659,Z6872,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4038 u56 56) u76 76) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5014 u78 78) u106 106),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z1965,(R (R Z5861 u56 56) u120 120),Z1965,Z1965⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7041,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u106 106),(R Z4331 u106 106),(R (R (R Z492 u76 76) u78 78) u106 106),(R (R (R Z492 u76 76) u78 78) u106 106)⟩,⟨Z1390,Z5339,Z1390,Z1390⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6390,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3327,(R Z7173 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4734 u76 76) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1589,Z5482,Z1589,Z1589⟩,⟨(R u108 Z2486 108),Z6743,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3546,(R Z7442 u16 16),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3840,(R Z7741 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1064 117),(R Z4930 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1790 u43 43),(R Z5693 u100 100),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u84 Z2696 84),Z6896,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4071 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1268 121),(R Z5046 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1996 7),Z6010,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7074 u16 16),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z599,(R Z4431 u106 106),Z599,Z599⟩,⟨Z1461,(R Z5375 u106 106),Z1461,Z1461⟩,⟨(R (R Z2319 u46 46) u61 61),Z6514,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3378,Z7220,Z3378,Z3378⟩⟩,⟨⟨(R Z885 u20 20),(R Z4783 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5515,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6769 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3596,(R Z7472 u16 16),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,Z7544,(R u1 Z15 1)⟩,⟨(R Z938 u20 20),(R Z4818 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1655,(R (R Z5569 u56 56) u120 120),Z1655,Z1655⟩,⟨(R Z2607 u118 118),(R Z6808 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3947,Z7777,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1125 u118 118),(R Z4959 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1895 u53 53),(R (R (R Z5765 u56 56) u106 106) u120 120),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R Z2850 u56 56),(R Z6943 u16 16),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u1 Z401 1),Z4212,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1325,Z5246,Z1325,Z1325⟩,⟨(R Z2055 u56 56),(R Z6130 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7113,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z4580 u56 56) u106 106) u120 120),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1530 126),Z5418,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2415,Z6646,Z2415,Z2415⟩,⟨Z3439,(R Z7302 u16 16),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,Z7598,(R u65 Z32 65)⟩,⟨(R u84 Z1002 84),(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u65 Z1701 65),(R Z5610 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2642,Z6849,Z2642,Z2642⟩⟩,⟨⟨(R Z297 u78 78),(R Z4006 u76 76),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1163 71),(R Z4984 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1937,Z5827,Z1937,Z1937⟩,⟨(R u121 Z2949 121),(R Z6993 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z454,(R Z4274 u106 106),Z454,Z454⟩,⟨Z1369,Z5313,Z1369,Z1369⟩,⟨(R u121 Z2128 121),(R (R Z6310 u16 16) u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3302 126),Z7143,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4684 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1563,(R Z5446 u100 100),Z1563,Z1563⟩,⟨(R u107 Z2440 107),(R Z6721 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3498,(R Z7406 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,(R Z7690 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z1018 84),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R (R Z5660 u56 56) u100 100) u120 120),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2663,Z6884,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z325 71),(R Z4044 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1219 84),(R (R Z5019 u78 78) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z1974 u118 118),Z5954,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3020 57),Z7048,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z514,Z4343,Z514,Z514⟩,⟨Z1421,Z5345,Z1421,Z1421⟩,⟨(R u107 Z2230 107),(R Z6410 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3339,(R Z7191 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4739 u76 76) u78 78) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1594,Z5494,Z1594,Z1594⟩,⟨(R u108 Z2493 108),(R Z6749 u16 16),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3564,(R (R Z7448 u16 16) u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R Z7746 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R Z4936 u78 78),Z1077,Z1077⟩,⟨(R u107 Z1808 107),(R (R (R Z5705 u56 56) u100 100) u120 120),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u117 Z2757 117),(R Z6902 u16 16),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4083 u78 78) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5055 u56 56) u78 78) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2012 71),Z6030,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7080 u16 16),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z620,(R (R Z4474 u100 100) u106 106),Z620,Z620⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5380 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2336,(R Z6538 u28 28),Z2336,Z2336⟩,⟨Z3385,Z7243,Z3385,Z3385⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z4787 u76 76) u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1633,(R Z5524 u100 100),Z1633,Z1633⟩,⟨(R u121 Z2547 121),Z6774,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3614,(R Z7491 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R Z7568 u28 28),(R u65 Z19 65)⟩,⟨Z943,(R Z4825 u76 76),Z943,Z943⟩,⟨Z1659,Z5576,Z1659,Z1659⟩,⟨(R Z2612 u118 118),Z6818,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨Z247,(R (R Z3975 u76 76) u78 78),Z7798,Z247⟩,⟨Z1129,(R Z4965 u78 78),Z1129,Z1129⟩,⟨Z1902,(R Z5773 u106 106),Z1902,Z1902⟩,⟨(R u117 Z2864 117),Z6952,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4224,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1336,Z5266,Z1336,Z1336⟩,⟨(R Z2078 u100 100),Z6162,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3254,Z7123,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z720 7),Z4623,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1541 126),Z5424,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2426 u43 43),Z6670,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3446,(R Z7322 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3752,Z7616,(R u1 Z36 1)⟩,⟨(R u84 Z1006 84),(R Z4857 u76 76),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1712,Z5625,Z1712,Z1712⟩,⟨Z2647,Z6857,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4012 u76 76) u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1171 71),(R Z4990 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1951,Z5837,Z1951,Z1951⟩,⟨(R u121 Z2955 121),(R Z6999 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z459,(R (R Z4301 u56 56) u120 120),Z459,Z459⟩,⟨Z1375,(R (R Z5324 u56 56) u120 120),Z1375,Z1375⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6342 u16 16),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3317,Z7153,Z3317,Z3317⟩⟩,⟨⟨Z804,(R (R Z4699 u56 56) u120 120),Z804,Z804⟩,⟨Z1580,(R Z5454 u106 106),Z1580,Z1580⟩,⟨(R u107 Z2446 107),Z6734,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3505,(R Z7416 u16 16),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,Z7703,(R u65 Z68 65)⟩,⟨(R u84 Z1022 84),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1763 u106 106),(R Z5680 u100 100),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2668,Z6888,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z329 71),(R Z4057 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1232 u120 120),(R Z5034 u78 78),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1981 7),Z5974,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3033 57),(R Z7058 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z531,(R Z4383 u106 106),Z531,Z531⟩,⟨Z1427,Z5350,Z1427,Z1427⟩,⟨(R u107 Z2241 107),Z6442,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3353,(R Z7195 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4744 u76 76) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1600,Z5502,Z1600,Z1600⟩,⟨(R u108 Z2499 108),(R Z6754 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3572,(R Z7454 u16 16),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z159,Z3864,(R Z7752 u28 28),Z159⟩,⟨Z1088,(R Z4944 u78 78),Z1088,Z1088⟩,⟨Z1822,(R (R Z5729 u56 56) u120 120),Z1822,Z1822⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6910,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4099 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1282,Z5207,Z1282,Z1282⟩,⟨(R u71 Z2019 71),Z6054,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u108 Z3116 108),Z7088,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z644,(R (R (R Z4502 u56 56) u100 100) u120 120),Z644,Z644⟩,⟨Z1478,(R (R Z5394 u56 56) u120 120),Z1478,Z1478⟩,⟨(R Z2345 u125 125),(R Z6562 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3412,Z7258,Z3412,Z3412⟩⟩,⟨⟨(R u84 Z902 84),(R Z4793 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1638,(R Z5531 u100 100),Z1638,Z1638⟩,⟨Z2560,(R Z6782 u16 16),Z2560,Z2560⟩,⟨Z3619,Z7505,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z7520,(R u1 Z5 1)⟩,⟨Z907,(R Z4799 u76 76),Z907,Z907⟩,⟨Z1644,(R (R (R Z5548 u56 56) u106 106) u120 120),Z1644,Z1644⟩,⟨(R u54 Z2573 54),(R Z6787 u16 16),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R Z166 u20 20),Z3881,(R Z7761 u28 28),(R Z166 u20 20)⟩,⟨Z1105,(R Z4950 u78 78),Z1105,Z1105⟩,⟨Z1831,(R (R Z5740 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6934 u16 16),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4116 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5221,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2031,Z6094,Z2031,Z2031⟩,⟨(R u126 Z3203 126),Z7100,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z651,(R (R Z4543 u56 56) u120 120),Z651,Z651⟩,⟨Z1487,Z5402,Z1487,Z1487⟩,⟨(R u126 Z2388 126),Z6610,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3425,(R Z7293 u16 16),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3708,(R Z7590 u28 28),(R u65 Z25 65)⟩,⟨(R u84 Z952 84),(R Z4832 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u1 Z1675 1),(R Z5590 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2629,(R Z6841 u28 28),Z2629,Z2629⟩⟩,⟨⟨Z285,(R Z3988 u76 76),Z7810,Z285⟩,⟨(R u7 Z1141 7),(R Z4973 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1919,(R (R (R Z5786 u56 56) u106 106) u120 120),Z1919,Z1919⟩,⟨(R Z2876 u120 120),(R Z6972 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4248,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R (R Z5289 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2083,Z6202,Z2083,Z2083⟩,⟨(R Z3259 u125 125),(R Z7131 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u71 Z736 71),Z4644,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1555,(R Z5431 u100 100),Z1555,Z1555⟩,⟨(R u107 Z2432 107),Z6713,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3454,(R Z7357 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R Z7647 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z1011 84),(R (R (R (R Z4865 u56 56) u76 76) u106 106) u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1726,(R (R Z5635 u56 56) u120 120),Z1726,Z1726⟩,⟨Z2656,Z6866,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z317 7),(R Z4023 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1203 u20 20),(R (R (R Z5009 u56 56) u78 78) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1959,(R (R Z5851 u56 56) u120 120),Z1959,Z1959⟩,⟨(R u121 Z2963 121),Z7029,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),Z4311,(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z488 u76 76) u78 78) u106 106)⟩,⟨Z1386,Z5333,Z1386,Z1386⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6370,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3323,Z7164,Z3323,Z3323⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4724 u56 56) u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1585,(R (R (R Z5470 u56 56) u106 106) u120 120),Z1585,Z1585⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z6740,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3522,(R Z7436 u16 16),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z88,Z3830,(R Z7736 u28 28),Z88⟩,⟨(R u117 Z1053 117),(R Z4923 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1787 u43 43),(R Z5687 u100 100),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6893,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z334,(R Z4064 u78 78),Z334,Z334⟩,⟨(R u57 Z1245 57),(R Z5042 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u7 Z1992 7),Z5998,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3055 121),(R Z7071 u16 16),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4415,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u84 Z1438 84),(R (R Z5370 u56 56) u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2310,(R Z6494 u28 28),Z2310,Z2310⟩,⟨Z3373,Z7204,Z3373,Z3373⟩⟩,⟨⟨Z864,(R Z4768 u76 76),Z864,Z864⟩,⟨Z1605,(R Z5511 u106 106),Z1605,Z1605⟩,⟨(R u57 Z2515 57),Z6762,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3591,(R Z7466 u16 16),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,Z7531,(R u1 Z12 1)⟩,⟨Z917,(R Z4812 u76 76),Z917,Z917⟩,⟨Z1652,(R (R Z5563 u56 56) u120 120),Z1652,Z1652⟩,⟨Z2589,Z6794,Z2589,Z2589⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3895 u76 76),Z7769,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,(R (R Z4954 u78 78) u100 100),Z1116,Z1116⟩,⟨(R Z1844 u44 44),(R (R Z5751 u56 56) u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2843,(R Z6939 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u1 Z392 1),Z4192,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1319,Z5239,Z1319,Z1319⟩,⟨Z2052,Z6118,Z2052,Z2052⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7108 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4570 u106 106),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R Z1497 u125 125),(R (R Z5415 u56 56) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2404,Z6630,Z2404,Z2404⟩,⟨Z3433,(R Z7298 u16 16),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3715,(R Z7595 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z999 84),(R (R Z4838 u76 76) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u65 Z1695 65),Z5601,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2635,(R Z6846 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R Z294 u78 78),(R Z3996 u76 76),Z7846,(R Z294 u78 78)⟩,⟨(R u7 Z1149 7),(R (R Z4979 u78 78) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1928,(R (R Z5820 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u57 Z2946 57),Z6985,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z446,(R Z4267 u100 100),Z446,Z446⟩,⟨Z1361,(R (R Z5304 u56 56) u120 120),Z1361,Z1361⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6294 u16 16),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3291 126),Z7137,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4670,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1559,Z5437,Z1559,Z1559⟩,⟨Z2437,Z6717,Z2437,Z2437⟩,⟨Z3489,Z7390,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,Z7658,(R u1 Z45 1)⟩,⟨(R u84 Z1015 84),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1738,(R (R Z5650 u56 56) u120 120),Z1738,Z1738⟩,⟨Z2660,Z6875,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4039 u56 56) u76 76) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1209 84),(R (R Z5015 u78 78) u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1968,(R (R Z5866 u56 56) u120 120),Z1968,Z1968⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7043 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z493,Z4339,Z493,Z493⟩,⟨Z1391,(R Z5340 u100 100),Z1391,Z1391⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6394,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3328,Z7176,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4735 u76 76) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1590,(R (R Z5485 u56 56) u120 120),Z1590,Z1590⟩,⟨(R u108 Z2487 108),Z6745,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3547,(R (R Z7444 u16 16) u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R Z7742 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1067 117),(R Z4931 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1791 u43 43),(R (R (R Z5695 u56 56) u100 100) u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u84 Z2701 84),Z6898,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4075 u78 78) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1270 121),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1997 7),Z6018,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),(R Z7075 u16 16),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z602,Z4439,Z602,Z602⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5376 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6526,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3380,Z7227,Z3380,Z3380⟩⟩,⟨⟨(R Z887 u20 20),(R Z4784 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5518 u56 56) u120 120),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z6771,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3609,(R Z7474 u16 16),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,Z7547,(R u1 Z16 1)⟩,⟨(R Z940 u20 20),(R Z4819 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1656,Z5570,Z1656,Z1656⟩,⟨(R Z2608 u118 118),Z6810,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3955,Z7780,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u118 118),(R Z4960 u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1897 u53 53),(R Z5766 u106 106),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2851 u53 53),(R Z6944 u16 16),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4214 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1326,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1326,Z1326⟩,⟨Z2058,Z6138,Z2058,Z2058⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7118 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z705,(R Z4583 u106 106),Z705,Z705⟩,⟨(R u126 Z1533 126),(R Z5419 u100 100),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2423 u43 43),Z6650,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3441,(R Z7305 u16 16),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3739,Z7603,(R u65 Z33 65)⟩,⟨(R u84 Z1003 84),(R (R Z4849 u76 76) u106 106),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u65 Z1703 65),(R (R (R Z5614 u56 56) u106 106) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2643,Z6851,Z2643,Z2643⟩⟩,⟨⟨(R Z298 u78 78),(R Z4007 u76 76),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1165 71),(R Z4985 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u54 Z1940 54),(R (R Z5829 u56 56) u120 120),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2951 121),(R Z6994 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z455,(R Z4275 u106 106),Z455,Z455⟩,⟨Z1372,Z5314,Z1372,Z1372⟩,⟨Z2145,(R Z6318 u16 16),Z2145,Z2145⟩,⟨(R u126 Z3303 126),Z7145,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4688,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1566,(R Z5448 u100 100),Z1566,Z1566⟩,⟨Z2441,Z6731,Z2441,Z2441⟩,⟨Z3500,(R Z7409 u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R Z7692 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z1019 84),(R Z4892 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5661 u100 100),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2664,Z6885,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z326 71),(R Z4046 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1220 84),(R (R Z5020 u78 78) u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z1975 u118 118),Z5958,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3022 57),Z7054,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4359 u56 56) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1422 84),Z5346,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u107 Z2233 107),Z6418,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3341,(R (R Z7192 u16 16) u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4740 u76 76) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1595,(R (R Z5496 u56 56) u120 120),Z1595,Z1595⟩,⟨Z2495,Z6750,Z2495,Z2495⟩,⟨Z3566,(R (R Z7450 u16 16) u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R Z7748 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,(R Z4937 u78 78),Z1079,Z1079⟩,⟨(R Z1814 u100 100),(R (R (R Z5706 u56 56) u100 100) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u117 Z2758 117),Z6903,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4084 u78 78) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1277 121),(R Z5198 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2013 71),Z6034,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7083,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z621,(R Z4482 u100 100),Z621,Z621⟩,⟨(R Z1473 u61 61),(R Z5381 u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2339,(R Z6542 u28 28),Z2339,Z2339⟩,⟨Z3386,(R Z7249 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u84 Z894 84),(R Z4788 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1634,(R Z5526 u100 100),Z1634,Z1634⟩,⟨(R u121 Z2548 121),Z6777,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,Z7494,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R Z7578 u28 28),(R u65 Z20 65)⟩,⟨(R u84 Z944 84),(R (R Z4826 u76 76) u100 100),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u1 Z1663 1),(R (R Z5578 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z6829 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z267,(R (R Z3976 u76 76) u78 78),Z7801,Z267⟩,⟨(R u7 Z1132 7),(R Z4966 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u117 Z1903 117),(R (R (R Z5776 u56 56) u106 106) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2865 117),Z6957,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4230,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1337,(R Z5269 u106 106),Z1337,Z1337⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6174 u16 16),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3255,Z7126,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z722 7),Z4627,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1544 126),Z5425,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2427 u43 43),Z6682,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3447,Z7332,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3754,(R Z7633 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z1007 84),(R (R Z4860 u76 76) u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1713,Z5626,Z1713,Z1713⟩,⟨Z2649,Z6858,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z309 7),(R Z4017 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),(R (R Z4995 u78 78) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1952,(R (R Z5840 u56 56) u120 120),Z1952,Z1952⟩,⟨(R u121 Z2956 121),Z7001,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z460,(R (R Z4303 u56 56) u120 120),Z460,Z460⟩,⟨Z1376,Z5326,Z1376,Z1376⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6350,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3318,Z7155,Z3318,Z3318⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z4700 u56 56) u120 120),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1581,(R (R Z5461 u56 56) u120 120),Z1581,Z1581⟩,⟨Z2451,Z6735,Z2451,Z2451⟩,⟨Z3506,(R Z7418 u16 16),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3822,Z7713,(R u65 Z69 65)⟩,⟨Z1023,(R (R (R Z4902 u56 56) u76 76) u120 120),Z1023,Z1023⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z5681 u100 100),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨Z2669,Z6889,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z330 71),(R Z4058 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,(R Z5036 u78 78),Z1235,Z1235⟩,⟨(R u7 Z1984 7),Z5978,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3045 121),Z7066,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4391,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u84 Z1429 84),Z5351,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6446,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3355,(R Z7197 u16 16),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4745 u76 76) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1601,(R (R Z5506 u56 56) u120 120),Z1601,Z1601⟩,⟨Z2500,Z6756,Z2500,Z2500⟩,⟨Z3574,(R Z7459 u16 16),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3866,(R Z7753 u28 28),(R Z162 u20 20)⟩,⟨(R u54 Z1089 54),(R Z4945 u78 78),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1824,Z5730,Z1824,Z1824⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6912,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4100 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1288,Z5208,Z1288,Z1288⟩,⟨(R u71 Z2021 71),Z6058,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u108 Z3117 108),Z7090,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4504 u56 56) u100 100) u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1479,Z5395,Z1479,Z1479⟩,⟨(R Z2346 u125 125),(R Z6566 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3413,Z7267,Z3413,Z3413⟩⟩,⟨⟨(R u84 Z903 84),(R Z4794 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1640,(R (R Z5539 u56 56) u120 120),Z1640,Z1640⟩,⟨(R u54 Z2561 54),(R (R Z6783 u16 16) u28 28),(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3620,Z7510,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R Z7522 u28 28),(R u1 Z6 1)⟩,⟨Z908,(R Z4800 u76 76),Z908,Z908⟩,⟨Z1646,(R Z5549 u106 106),Z1646,Z1646⟩,⟨Z2576,(R Z6788 u16 16),Z2576,Z2576⟩⟩,⟨⟨(R u84 Z179 84),Z3882,(R Z7762 u28 28),(R u84 Z179 84)⟩,⟨Z1107,(R Z4951 u78 78),Z1107,Z1107⟩,⟨Z1834,Z5741,Z1834,Z1834⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z6936 u16 16) u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z386,(R Z4119 u78 78),Z386,Z386⟩,⟨Z1315,Z5222,Z1315,Z1315⟩,⟨Z2035,Z6098,Z2035,Z2035⟩,⟨(R u126 Z3205 126),Z7102,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z657,(R (R Z4544 u56 56) u120 120),Z657,Z657⟩,⟨Z1490,(R (R Z5405 u56 56) u120 120),Z1490,Z1490⟩,⟨(R (R Z2396 u78 78) u106 106),Z6618,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3427,(R Z7295 u16 16),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3710,(R Z7591 u28 28),(R u65 Z26 65)⟩,⟨Z969,(R (R (R Z4835 u56 56) u76 76) u120 120),Z969,Z969⟩,⟨(R u65 Z1689 65),(R Z5591 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R Z6842 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z286,(R Z3990 u76 76),Z7815,Z286⟩,⟨(R u7 Z1143 7),(R (R (R Z4976 u56 56) u78 78) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1924,(R (R (R Z5787 u56 56) u106 106) u120 120),Z1924,Z1924⟩,⟨(R u57 Z2940 57),Z6975,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4256,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1355,(R (R Z5295 u56 56) u120 120),Z1355,Z1355⟩,⟨(R u57 Z2089 57),Z6206,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3260 u125 125),(R Z7132 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u71 Z739 71),Z4647,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1556,Z5432,Z1556,Z1556⟩,⟨(R u107 Z2433 107),Z6714,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3456,(R Z7360 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R Z7649 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z1012 84),(R (R Z4866 u76 76) u106 106),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1729,(R (R Z5640 u56 56) u120 120),Z1729,Z1729⟩,⟨Z2657,Z6867,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z318 71),(R Z4026 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5010 u78 78),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z1961,(R (R Z5854 u56 56) u120 120),Z1961,Z1961⟩,⟨(R (R u121 Z2964 121) u125 125),Z7037,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u106 106),Z4316,(R (R (R Z489 u76 76) u78 78) u106 106),(R (R (R Z489 u76 76) u78 78) u106 106)⟩,⟨Z1388,(R (R Z5337 u56 56) u120 120),Z1388,Z1388⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6374,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3325,Z7165,Z3325,Z3325⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z4727 u56 56) u120 120),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1586,(R Z5471 u106 106),Z1586,Z1586⟩,⟨Z2484,Z6741,Z2484,Z2484⟩,⟨Z3524,(R Z7437 u16 16),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,(R Z7739 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1056 117),(R Z4924 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1788,(R (R (R Z5690 u56 56) u100 100) u120 120),Z1788,Z1788⟩,⟨(R (R Z2691 u20 20) u56 56),Z6894,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4067 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5044 u56 56) u78 78) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1993 7),Z6002,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z7072 u16 16) u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4416,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R Z1443 u76 76),Z5371,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6502,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3375,Z7208,Z3375,Z3375⟩⟩,⟨⟨Z873,(R (R Z4774 u76 76) u106 106),Z873,Z873⟩,⟨Z1606,Z5513,Z1606,Z1606⟩,⟨(R u57 Z2521 57),Z6763,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3593,(R Z7468 u16 16),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,Z7532,(R u1 Z13 1)⟩,⟨Z932,(R Z4813 u76 76),Z932,Z932⟩,⟨Z1653,Z5564,Z1653,Z1653⟩,⟨Z2596,Z6795,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3915,Z7771,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1119,(R (R Z4956 u78 78) u106 106),Z1119,Z1119⟩,⟨Z1871,(R Z5761 u106 106),Z1871,Z1871⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6940 u16 16),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u1 Z396 1),Z4195,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1320,(R (R Z5244 u56 56) u120 120),Z1320,Z1320⟩,⟨(R Z2053 u56 56),Z6122,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3211,Z7109,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z4578 u56 56) u106 106) u120 120),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1498 u125 125),(R (R Z5416 u56 56) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2405,Z6634,Z2405,Z2405⟩,⟨Z3434,(R Z7299 u16 16),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R Z7596 u28 28),(R u65 Z30 65)⟩,⟨(R u84 Z1000 84),(R (R (R Z4839 u76 76) u100 100) u106 106),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u65 Z1698 65),(R (R Z5605 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2637,(R Z6847 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R Z295 u78 78),(R Z3998 u76 76),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1158 71),(R (R Z4981 u78 78) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u54 Z1930 54),(R (R Z5825 u56 56) u120 120),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u57 Z2947 57),Z6990,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z452,Z4271,Z452,Z452⟩,⟨(R Z1363 u28 28),(R (R Z5310 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6298 u16 16),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3293 126),Z7138,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4682 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1560,(R (R Z5440 u56 56) u120 120),Z1560,Z1560⟩,⟨(R u107 Z2438 107),Z6719,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3491,(R (R Z7401 u16 16) u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3780,(R Z7688 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z1016 84),(R Z4881 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1744,(R (R Z5651 u56 56) u120 120),Z1744,Z1744⟩,⟨Z2661,Z6876,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z322 71),(R Z4042 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1210,(R (R Z5016 u78 78) u106 106),Z1210,Z1210⟩,⟨(R Z1971 u118 118),(R (R Z5867 u56 56) u120 120),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3018,Z7044,Z3018,Z3018⟩⟩,⟨⟨Z496,Z4340,Z496,Z496⟩,⟨Z1392,(R Z5342 u106 106),Z1392,Z1392⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6398,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3333,(R Z7188 u16 16),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4737 u76 76) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1591,Z5487,Z1591,Z1591⟩,⟨Z2489,Z6746,Z2489,Z2489⟩,⟨Z3550,(R (R Z7445 u16 16) u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,(R Z7743 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,(R Z4932 u78 78),Z1070,Z1070⟩,⟨(R u107 Z1802 107),(R Z5696 u100 100),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u84 Z2707 84),Z6899,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4079 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1271 121),(R Z5050 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2007 71),Z6022,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7077 u16 16),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z609,(R (R Z4457 u56 56) u120 120),Z609,Z609⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5377 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2325,Z6530,Z2325,Z2325⟩,⟨Z3382,Z7233,Z3382,Z3382⟩⟩,⟨⟨(R Z888 u20 20),(R Z4785 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5519,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6772,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,(R Z7481 u16 16),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,Z7550,(R u1 Z17 1)⟩,⟨(R Z941 u20 20),(R (R (R Z4823 u56 56) u76 76) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1657,Z5571,Z1657,Z1657⟩,⟨Z2610,Z6811,Z2610,Z2610⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z3963 u56 56) u120 120),Z7789,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u118 118),(R (R (R Z4963 u56 56) u78 78) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1899,(R Z5767 u106 106),Z1899,Z1899⟩,⟨(R u117 Z2862 117),(R Z6949 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4215 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1328,(R Z5256 u100 100),Z1328,Z1328⟩,⟨Z2071,Z6142,Z2071,Z2071⟩,⟨(R (R Z3234 u61 61) u64 64),Z7119,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4584 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1535 126),(R Z5421 u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2424 u43 43),Z6654,(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3443,Z7308,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,Z7612,(R u65 Z34 65)⟩,⟨(R u84 Z1004 84),(R Z4853 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u65 Z1704 65),(R Z5615 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2645,Z6854,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4010 u76 76) u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u54 Z1943 54),(R (R Z5835 u56 56) u120 120),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u121 Z2952 121),(R Z6995 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z456,(R Z4276 u106 106),Z456,Z456⟩,⟨Z1373,(R Z5317 u106 106),Z1373,Z1373⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6322 u16 16),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3306 126),Z7147,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z754,(R (R Z4697 u56 56) u120 120),Z754,Z754⟩,⟨Z1574,(R (R (R Z5451 u56 56) u100 100) u120 120),Z1574,Z1574⟩,⟨Z2443,Z6732,Z2443,Z2443⟩,⟨Z3501,(R (R Z7413 u16 16) u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R Z7695 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z1020 84),(R Z4893 u76 76),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1761 u100 100),(R (R (R (R Z5669 u56 56) u100 100) u106 106) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2665,(R Z6886 u16 16),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z327 71),(R Z4047 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1222,(R Z5029 u78 78),Z1222,Z1222⟩,⟨(R Z1976 u118 118),Z5962,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3029 57),Z7056,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z517 u43 43),Z4364,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1424,Z5347,Z1424,Z1424⟩,⟨(R u107 Z2234 107),Z6422,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3351,(R Z7193 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4741 u76 76) u78 78) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1597,Z5498,Z1597,Z1597⟩,⟨(R u108 Z2497 108),Z6751,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3569,(R (R Z7451 u16 16) u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z141,Z3862,(R Z7749 u28 28),Z141⟩,⟨(R u54 Z1080 54),(R Z4938 u78 78),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1819,(R (R (R Z5714 u56 56) u106 106) u120 120),Z1819,Z1819⟩,⟨(R u117 Z2761 117),Z6905,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4091 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),Z5202,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2016 71),Z6046,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7084,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z625,(R Z4486 u100 100),Z625,Z625⟩,⟨Z1475,Z5390,Z1475,Z1475⟩,⟨(R Z2342 u125 125),(R Z6550 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3388,(R Z7250 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z897,(R Z4791 u76 76),Z897,Z897⟩,⟨Z1635,(R (R (R Z5529 u56 56) u100 100) u120 120),Z1635,Z1635⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6779 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3616,(R Z7502 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,Z7581,(R u65 Z21 65)⟩,⟨(R u84 Z945 84),(R (R Z4828 u76 76) u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u1 Z1666 1),(R (R Z5584 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,Z6832,Z2619,Z2619⟩⟩,⟨⟨Z268,(R Z3983 u76 76),Z7803,Z268⟩,⟨(R u7 Z1135 7),(R (R Z4969 u78 78) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u117 Z1905 117),(R Z5777 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2866 117),(R Z6961 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4232,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1338,(R (R (R Z5274 u56 56) u106 106) u120 120),Z1338,Z1338⟩,⟨(R Z2080 u120 120),Z6178,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3256,(R Z7128 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4639 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1547 u78 78),(R (R Z5428 u56 56) u120 120),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u107 Z2428 107),Z6686,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3449,Z7334,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,Z7636,(R u1 Z38 1)⟩,⟨(R u84 Z1008 84),(R (R Z4861 u76 76) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1714,(R (R Z5629 u56 56) u120 120),Z1714,Z1714⟩,⟨Z2651,Z6860,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z314 7),(R Z4018 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),(R (R Z4996 u78 78) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1954,(R (R Z5844 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u121 Z2957 121),Z7007,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z461,(R (R Z4304 u56 56) u120 120),Z461,Z461⟩,⟨Z1379,Z5327,Z1379,Z1379⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6354,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3319,Z7156,Z3319,Z3319⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z4721 u56 56) u120 120),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1582,Z5462,Z1582,Z1582⟩,⟨Z2454,Z6737,Z2454,Z2454⟩,⟨Z3517,(R Z7421 u16 16),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,Z7716,(R u65 Z70 65)⟩,⟨Z1044,(R Z4903 u76 76),Z1044,Z1044⟩,⟨Z1765,(R (R (R Z5684 u56 56) u100 100) u120 120),Z1765,Z1765⟩,⟨Z2674,Z6890,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z331 71),(R Z4059 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1239 57),(R Z5037 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1986 7),Z5986,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),(R Z7068 u16 16),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4409 u56 56) u120 120),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u84 Z1431 84),(R Z5355 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),Z6450,(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108)⟩,⟨Z3357,(R Z7199 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4746 u76 76) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1602,(R (R Z5507 u56 56) u120 120),Z1602,Z1602⟩,⟨Z2504,Z6757,Z2504,Z2504⟩,⟨Z3575,(R Z7461 u16 16),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z163,Z3868,(R Z7754 u28 28),Z163⟩,⟨(R u54 Z1092 54),(R Z4946 u78 78),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1825,Z5732,Z1825,Z1825⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6917 u16 16),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4102 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5209,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2022 71),(R Z6062 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3119,Z7093,Z3119,Z3119⟩⟩,⟨⟨(R Z647 u78 78),(R Z4510 u100 100),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1481,Z5396,Z1481,Z1481⟩,⟨(R Z2347 u125 125),Z6574,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3415,Z7273,Z3415,Z3415⟩⟩,⟨⟨(R u84 Z904 84),(R (R (R Z4796 u56 56) u76 76) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1641,Z5540,Z1641,Z1641⟩,⟨(R u54 Z2566 54),(R Z6784 u16 16),(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3633,(R Z7512 u28 28),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R Z7526 u28 28),(R u1 Z7 1)⟩,⟨Z909,(R (R Z4803 u76 76) u106 106),Z909,Z909⟩,⟨Z1649,(R Z5550 u106 106),Z1649,Z1649⟩,⟨(R u54 Z2579 54),(R Z6790 u16 16),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3885,(R Z7766 u28 28),(R (R Z189 u76 76) u100 100)⟩,⟨Z1108,(R Z4952 u78 78),Z1108,Z1108⟩,⟨Z1837,(R (R Z5744 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6937 u16 16),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z387,(R Z4120 u78 78),Z387,Z387⟩,⟨Z1316,(R (R Z5232 u56 56) u120 120),Z1316,Z1316⟩,⟨Z2041,(R Z6110 u16 16),Z2041,Z2041⟩,⟨(R u126 Z3206 126),Z7105,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4559 u106 106),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R Z1495 u125 125),Z5407,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2401,Z6622,Z2401,Z2401⟩,⟨Z3428,(R Z7296 u16 16),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3712,(R Z7592 u28 28),(R u65 Z27 65)⟩,⟨(R u84 Z997 84),(R Z4836 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u65 Z1692 65),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2633,(R Z6843 u28 28),Z2633,Z2633⟩⟩,⟨⟨Z289,(R Z3992 u76 76),Z7825,Z289⟩,⟨(R u7 Z1146 7),(R Z4977 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1925,(R Z5788 u106 106),Z1925,Z1925⟩,⟨(R u57 Z2941 57),Z6980,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z436,Z4260,Z436,Z436⟩,⟨Z1358,(R (R Z5300 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u57 Z2100 57),Z6214,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3261 u125 125),(R Z7135 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u71 Z740 71),Z4654,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1557,(R Z5433 u106 106),Z1557,Z1557⟩,⟨(R u107 Z2434 107),Z6715,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3458,Z7372,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,(R Z7650 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z1013 84),(R (R Z4867 u76 76) u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1734,Z5642,Z1734,Z1734⟩,⟨Z2658,Z6869,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z319 71),(R Z4030 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5013 u78 78) u106 106),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1963,(R (R Z5860 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7038 u16 16),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4322 u100 100),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1389,Z5338,Z1389,Z1389⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6382,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3326,Z7170,Z3326,Z3326⟩⟩,⟨⟨Z811,Z4732,Z811,Z811⟩,⟨Z1588,(R Z5472 u106 106),Z1588,Z1588⟩,⟨(R u108 Z2485 108),Z6742,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3545,(R Z7439 u16 16),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3835,(R Z7740 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1058 117),(R (R Z4927 u78 78) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1789 u43 43),(R Z5692 u100 100),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2694,Z6895,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z337 7),(R Z4068 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1265 121),(R Z5045 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1995 7),Z6006,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3057 121),(R Z7073 u16 16),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z4422 u100 100),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1447,(R Z5374 u106 106),Z1447,Z1447⟩,⟨(R (R Z2318 u46 46) u61 61),Z6506,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3376,(R Z7217 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z882,(R (R (R Z4781 u56 56) u76 76) u120 120),Z882,Z882⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),Z5514,(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R u121 Z2535 121),(R Z6764 u16 16),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3595,(R Z7469 u16 16),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3656,Z7537,(R u1 Z14 1)⟩,⟨Z935,(R (R Z4816 u76 76) u106 106),Z935,Z935⟩,⟨Z1654,Z5565,Z1654,Z1654⟩,⟨Z2602,(R Z6796 u28 28),Z2602,Z2602⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3931,Z7774,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u118 118),(R Z4958 u78 78),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1894 u53 53),(R Z5762 u106 106),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z6941 u16 16),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u1 Z398 1),Z4196,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1322,Z5245,Z1322,Z1322⟩,⟨(R Z2054 u56 56),Z6126,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3231,Z7111,Z3231,Z3231⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4579 u56 56) u106 106) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),Z5417,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2411,Z6642,Z2411,Z2411⟩,⟨Z3437,(R Z7300 u16 16),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,Z7597,(R u65 Z31 65)⟩,⟨(R u84 Z1001 84),(R (R Z4843 u76 76) u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u65 Z1700 65),(R Z5609 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2640,Z6848,Z2640,Z2640⟩⟩,⟨⟨Z296,(R Z3999 u76 76),Z296,Z296⟩,⟨(R u71 Z1161 71),(R Z4983 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1931,Z5826,Z1931,Z1931⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6992 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z453,Z4272,Z453,Z453⟩,⟨(R Z1364 u28 28),(R (R Z5311 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2126 121),(R Z6306 u16 16),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3294 126),Z7140,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4683 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1562,Z5441,Z1562,Z1562⟩,⟨(R u107 Z2439 107),Z6720,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3495,(R Z7404 u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3789,(R Z7689 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z1017 84),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1757,Z5652,Z1757,Z1757⟩,⟨Z2662,Z6881,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z324 71),(R Z4043 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1213 84),(R (R (R (R Z5018 u56 56) u78 78) u106 106) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z1973 u118 118),(R (R Z5872 u56 56) u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3019 57),Z7046,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z499,Z4342,Z499,Z499⟩,⟨Z1393,Z5344,Z1393,Z1393⟩,⟨(R u107 Z2226 107),Z6406,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3337,(R Z7189 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4738 u76 76) u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1592,(R (R Z5491 u56 56) u120 120),Z1592,Z1592⟩,⟨(R u108 Z2491 108),Z6747,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3563,(R (R Z7446 u16 16) u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,(R Z7745 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R (R (R Z4934 u56 56) u78 78) u120 120),Z1076,Z1076⟩,⟨(R u107 Z1805 107),(R (R (R Z5699 u56 56) u100 100) u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6900,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4082 u78 78) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2010 71),Z6026,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3071,(R Z7079 u16 16),Z3071,Z3071⟩⟩,⟨⟨Z615,(R (R Z4459 u56 56) u120 120),Z615,Z615⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5379 u56 56) u106 106) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2334,(R Z6534 u28 28),Z2334,Z2334⟩,⟨Z3384,Z7241,Z3384,Z3384⟩⟩,⟨⟨(R u84 Z891 84),(R Z4786 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5520,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6773,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3613,(R Z7488 u16 16),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,Z7559,(R u1 Z18 1)⟩,⟨(R Z942 u20 20),(R Z4824 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1658,(R (R Z5574 u56 56) u120 120),Z1658,Z1658⟩,⟨(R Z2611 u118 118),Z6813,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3974 u76 76) u78 78),Z7796,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u118 118),(R Z4964 u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u117 Z1900 117),(R (R (R Z5771 u56 56) u106 106) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2863 117),Z6950,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4216 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1331,(R (R Z5265 u56 56) u120 120),Z1331,Z1331⟩,⟨(R (R Z2077 u100 100) u120 120),Z6150,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3242,Z7121,Z3242,Z3242⟩⟩,⟨⟨(R u7 Z719 7),(R Z4587 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1539 126),Z5423,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2425,Z6666,Z2425,Z2425⟩,⟨Z3445,Z7320,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z35,Z3750,Z7613,Z35⟩,⟨(R u84 Z1005 84),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1706,(R Z5616 u106 106),Z1706,Z1706⟩,⟨Z2646,Z6856,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4011 u76 76) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R Z4989 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1946 u46 46),(R (R Z5836 u56 56) u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2953 121),(R Z6996 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z458,Z4283,Z458,Z458⟩,⟨Z1374,Z5319,Z1374,Z1374⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6338 u16 16),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R Z3315 u120 120),Z7152,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z794,(R (R Z4698 u56 56) u120 120),Z794,Z794⟩,⟨Z1579,(R Z5453 u100 100),Z1579,Z1579⟩,⟨(R u107 Z2444 107),(R Z6733 u16 16),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3503,(R Z7415 u16 16),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,Z7698,(R u65 Z67 65)⟩,⟨(R u84 Z1021 84),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5670 u100 100) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2666,Z6887,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z328 71),(R Z4056 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1225 84),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1977,(R Z5970 u16 16),Z1977,Z1977⟩,⟨(R u57 Z3031 57),Z7057,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4371,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1425 84),(R (R Z5349 u56 56) u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u107 Z2235 107),Z6430,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3352,(R Z7194 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4743 u76 76) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1598,(R (R Z5500 u56 56) u120 120),Z1598,Z1598⟩,⟨(R u108 Z2498 108),Z6753,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3570,(R Z7453 u16 16),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z156,Z3863,(R Z7751 u28 28),Z156⟩,⟨Z1082,(R Z4939 u78 78),Z1082,Z1082⟩,⟨Z1821,(R Z5715 u106 106),Z1821,Z1821⟩,⟨(R u117 Z2764 117),Z6906,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4095 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),(R (R Z5205 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2018 71),Z6050,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7085 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z641,(R Z4494 u100 100),Z641,Z641⟩,⟨Z1476,Z5391,Z1476,Z1476⟩,⟨(R Z2344 u125 125),(R Z6558 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3390,(R Z7252 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u84 Z901 84),(R Z4792 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1637,(R Z5530 u100 100),Z1637,Z1637⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6780 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3618,Z7503,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R Z7588 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z948 84),(R Z4830 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u1 Z1672 1),(R (R Z5585 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,(R Z6839 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z269,(R Z3984 u76 76),Z7806,Z269⟩,⟨(R u7 Z1137 7),(R Z4971 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u117 Z1911 117),(R Z5778 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2868,Z6964,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4241 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1339,(R Z5276 u106 106),Z1339,Z1339⟩,⟨(R (R Z2081 u100 100) u120 120),Z6190,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3257,(R Z7129 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4640 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1553,Z5429,Z1553,Z1553⟩,⟨Z2430,Z6702,Z2430,Z2430⟩,⟨Z3451,(R Z7354 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3757,Z7641,(R u1 Z39 1)⟩,⟨(R u84 Z1009 84),(R (R Z4862 u76 76) u106 106),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1723,Z5630,Z1723,Z1723⟩,⟨Z2652,Z6861,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z315 7),(R Z4019 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),(R (R (R (R Z4999 u56 56) u78 78) u100 100) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1955,Z5846,Z1955,Z1955⟩,⟨(R u121 Z2961 121),Z7011,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z462,Z4307,Z462,Z462⟩,⟨Z1384,(R Z5330 u106 106),Z1384,Z1384⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6358,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3321,Z7158,Z3321,Z3321⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R Z4722 u56 56) u120 120),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1583,(R Z5465 u106 106),Z1583,Z1583⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6738 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3519,(R Z7427 u16 16),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R Z7733 u28 28),(R u65 Z71 65)⟩,⟨(R Z1046 u53 53),(R Z4921 u78 78),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1768,(R Z5685 u100 100),Z1768,Z1768⟩,⟨Z2680,(R Z6891 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z332 71),(R Z4060 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5039 u56 56) u78 78) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1987 7),(R Z5990 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7069 u16 16),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4411 u56 56) u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1433,(R (R (R Z5360 u56 56) u100 100) u120 120),Z1433,Z1433⟩,⟨Z2295,(R Z6454 u28 28),Z2295,Z2295⟩,⟨Z3359,(R Z7200 u16 16),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z4748 u56 56) u76 76) u78 78) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1603,Z5508,Z1603,Z1603⟩,⟨Z2507,Z6759,Z2507,Z2507⟩,⟨Z3579,(R Z7463 u16 16),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3875,(R Z7757 u28 28),(R Z164 u20 20)⟩,⟨(R u54 Z1095 54),(R Z4947 u78 78),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1828,(R (R Z5735 u56 56) u120 120),Z1828,Z1828⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6920,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4111 u56 56) u78 78) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5212 u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2023 71),Z6074,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3200 126),Z7095,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4515 u106 106),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1484,(R (R Z5400 u56 56) u120 120),Z1484,Z1484⟩,⟨(R u126 Z2377 126),Z6594,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3422,Z7275,Z3422,Z3422⟩⟩,⟨⟨(R u84 Z905 84),(R Z4797 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1642,(R Z5543 u106 106),Z1642,Z1642⟩,⟨(R u54 Z2567 54),(R Z6785 u16 16),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3635,Z7513,Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35051 ok35051)
