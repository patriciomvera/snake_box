import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s41843 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244321) (lf 8560054939110678544396) (lf 57349)) (node (lf 123708011454609) (lf 7822230220953321111580) (lf 123708011454609) (lf 123708011454609)) (node (lf 1581121) (lf 981890277923356730) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 1130484879725854732) (lf 15101305045) (lf 15101305045))) (node (node (lf 1400971) (lf 3342673) (lf 999900283486847014) (lf 1400971)) (node (lf 15637733513) (lf 123155772080156) (lf 15637733513) (lf 15637733513)) (node (lf 15503909065) (lf 918839884214009920) (lf 15503909065) (lf 15503909065)) (node (lf 57731139018789) (lf 1130493676758532122) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 46731190509587) (lf 774704907143184412) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879702699) (lf 136350985551916) (lf 11879702699) (lf 11879702699)) (node (lf 44535388872717) (lf 1008918473831350348) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584176538181550126) (lf 1130525563401519142) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10404368996933625331722) (lf 105560230330375) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 135802505339063) (lf 864791188308705334) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 126458467762266) (lf 1744981) (lf 1744981)) (node (lf 2007229) (lf 1130534361910591562) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1204363) (lf 3244331) (lf 882806691967041556) (lf 1204363)) (node (lf 15235113123) (lf 100066027552796) (lf 15235113123) (lf 15235113123)) (node (lf 9445602264933595545760) (lf 112157300195386) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 69825364418639) (lf 1103503963892465676) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 7526974222789667537028) (lf 3162463) (lf 936849889374634032) (lf 7526974222789667537028)) (node (lf 1044936280432214152) (lf 7822230229749414133804) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1477224663142137864) (lf 981890280339488832) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16577798375) (lf 1130493677161185312) (lf 16577798375) (lf 16577798375))) (node (node (lf 14295474325) (lf 1026915282369413164) (lf 14295474325) (lf 14295474325)) (node (lf 167130062790702) (lf 981883680853540916) (lf 167130062790702) (lf 167130062790702)) (node (lf 5436465227) (lf 8265123246295321624660) (lf 5436465227) (lf 5436465227)) (node (lf 2056439) (lf 1130531061228175402) (lf 2056439) (lf 2056439))) (node (node (lf 1279039888305635348) (lf 116556688949255) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953526455) (lf 8486367065097252634678) (lf 12953526455) (lf 12953526455)) (node (lf 1540295950055694358) (lf 1117015861346893920) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 3252619) (lf 8559955857719852957704) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 828755800259641370) (lf 4630683653)) (node (lf 15369347237) (lf 8265006121918684200988) (lf 15369347237) (lf 15369347237)) (node (lf 14161633475) (lf 1008926169741606970) (lf 14161633475) (lf 14161633475)) (node (lf 193520556818512) (lf 138001058529300) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1433759) (lf 3228009) (lf 1044949475108126800) (lf 1433759)) (node (lf 26941055131661) (lf 7527136367765052981292) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638077641) (lf 1116998269160849472) (lf 15638077641) (lf 15638077641)) (node (lf 128108608659657) (lf 1103509462792863776) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14429642899) (lf 1008905281906409524) (lf 14429642899) (lf 14429642899)) (node (lf 3959840787) (lf 864790092957876276) (lf 3959840787) (lf 3959840787)) (node (lf 1712209) (lf 136353669906516) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 134702926594110) (lf 8523817079) (lf 8523817079))) (node (node (lf 8117414157133615939732) (lf 15301640199) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638576050203) (lf 116560447045686) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843415) (lf 1130480481410842632) (lf 1843415) (lf 1843415)) (node (lf 3178765) (lf 7010501413119470108680) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122313) (lf 3195205) (lf 8560081973902582349860) (lf 1122313)) (node (lf 12282290339) (lf 918820094346887196) (lf 12282290339) (lf 12282290339)) (node (lf 117111747322053) (lf 15435874362) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859683) (lf 1130494776001740822) (lf 1859683) (lf 1859683))) (node (node (lf 1543675923) (lf 3375481) (lf 1543675923) (lf 1543675923)) (node (lf 846773498580123812) (lf 117659287601196) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 120410416455883) (lf 126457259802696) (lf 120410416455883) (lf 120410416455883)) (node (lf 58830516477995) (lf 1130525563267301412) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10805747849) (lf 105562444922938) (lf 10805747849) (lf 10805747849)) (node (lf 9002857885867424759956) (lf 119858847760436) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008921229322190992) (lf 1026938371241181270) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1117028512710705334) (lf 1130525565012131902) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 53330676293661) (lf 16644137080) (lf 53330676293661) (lf 53330676293661)) (node (lf 69823350956087) (lf 1008906380545622070) (lf 69823350956087) (lf 69823350956087)) (node (lf 1558297154224275482) (lf 1130500272620437512) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162391) (lf 6493920523659648335884) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548869) (lf 3195173) (lf 909828289194442764) (lf 548869)) (node (lf 2885984291) (lf 8486313007608072929308) (lf 2885984291) (lf 2885984291)) (node (lf 175926222913568) (lf 105560230330426) (lf 175926222913568) (lf 175926222913568)) (node (lf 14832803997) (lf 1103472078054785036) (lf 14832803997) (lf 14832803997))) (node (node (lf 9887652997285959254020) (lf 3473749) (lf 8781505954281794551846) (lf 9887652997285959254020)) (node (lf 12416491657) (lf 1026906484061798428) (lf 12416491657) (lf 12416491657)) (node (lf 15503909071) (lf 8265096213702441074752) (lf 15503909071) (lf 15503909071)) (node (lf 128108474179749) (lf 134702523695130) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 46732801122309) (lf 918820095219302428) (lf 46732801122309) (lf 46732801122309)) (node (lf 11745452199) (lf 7084369478396991160372) (lf 11745452199) (lf 11745452199)) (node (lf 112713566560397) (lf 125358016593996) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407076245678) (lf 1103478677137915946) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 120407060603027) (lf 105561572507659) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642841239) (lf 1008906378532044854) (lf 105015642841239) (lf 105015642841239)) (node (lf 1531270608053633044) (lf 136354072559706) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563640414) (lf 1130534362313244752) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1597587) (lf 3244337) (lf 1071957876316946452) (lf 1597587)) (node (lf 55528894341157) (lf 918820090991296540) (lf 55528894341157) (lf 55528894341157)) (node (lf 1597507) (lf 981901273039798330) (lf 1597507) (lf 1597507)) (node (lf 123710025195735) (lf 1130534357749841932) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 385035) (lf 3342687) (lf 936853188446388286) (lf 385035)) (node (lf 58827831894059) (lf 98967589650476) (lf 58827831894059) (lf 58827831894059)) (node (lf 1646789) (lf 9150593972437638709312) (lf 1646789) (lf 1646789)) (node (lf 16577847527) (lf 1103478676466827296) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516339626117) (lf 11543085067) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953460909) (lf 1116991671687921716) (lf 12953460909) (lf 12953460909)) (node (lf 7449731147) (lf 8412724220483030745172) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 1103486374122078256) (lf 2056419) (lf 2056419))) (node (node (lf 88521223397525) (lf 14362001419) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711622839) (lf 864791192469504054) (lf 16711622839) (lf 16711622839)) (node (lf 16577716439) (lf 125352782151780) (lf 16577716439) (lf 16577716439)) (node (lf 3318163) (lf 6051225685288554807304) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3506491) (lf 1044936278955327514) (lf 11074084997)) (node (lf 99517413499013) (lf 105563585773596) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 1117012562409111610) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321425) (lf 1130514567077117972) (lf 15101321425) (lf 15101321425))) (node (node (lf 9731940489) (lf 3178861) (lf 8781532989073698357310) (lf 9731940489)) (node (lf 26941055082509) (lf 864785693569187884) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 9150503904843137646664) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 1130496975964553252) (lf 16712016101) (lf 16712016101))) (node (node (lf 118209782145171) (lf 12080021511) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388643) (lf 7896125296833490157620) (lf 12282388643) (lf 12282388643)) (node (lf 1513254010252525640) (lf 8412697199984778100822) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 8523800679) (lf 138002266783818) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805829787) (lf 15435874311) (lf 10805829787) (lf 10805829787)) (node (lf 1414162721943142426) (lf 963870382929657910) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101239497) (lf 1130485978969063432) (lf 15101239497) (lf 15101239497)) (node (lf 3293453) (lf 936849886690279432) (lf 3293453) (lf 3293453)))) (node (node (node (lf 145140366778374) (lf 3457353) (lf 936849888569327652) (lf 145140366778374)) (node (lf 15503646887) (lf 116558702215196) (lf 15503646887) (lf 15503646887)) (node (lf 125908377247941) (lf 8456585274) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913024067) (lf 134702523662358) (lf 6913024067) (lf 6913024067))) (node (node (lf 10134659219) (lf 3473785) (lf 10134659219) (lf 10134659219)) (node (lf 846773498580074636) (lf 981879285223211052) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 927853687049044106) (lf 13422805064) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 876589) (lf 1130496976098770982) (lf 876589) (lf 876589))) (node (node (lf 1515669) (lf 116553870163979) (lf 1515669) (lf 1515669)) (node (lf 1499191) (lf 9150593965840568942644) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 1117010363385987158) (lf 5839167571) (lf 5839167571)) (node (lf 25233924214) (lf 1103492972534120516) (lf 25233924214) (lf 25233924214))) (node (node (lf 158336117375009) (lf 7527046286976412385308) (lf 158336117375009) (lf 158336117375009)) (node (lf 11732417495893935570990) (lf 1026920779055136822) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 122610245066955) (lf 1130507969201946632) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293463) (lf 7453151215494289850380) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286739) (lf 3162407) (lf 1071957875780075532) (lf 286739)) (node (lf 11208532131) (lf 819740897981153308) (lf 11208532131) (lf 11208532131)) (node (lf 106115691389089) (lf 963880277192015930) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690034767) (lf 1130496974353940492) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 95118293082253) (lf 3408215) (lf 1044936280029069354) (lf 95118293082253)) (node (lf 15637881009) (lf 126454307012636) (lf 15637881009) (lf 15637881009)) (node (lf 126458200178888) (lf 9150539929242110165056) (lf 126458200178888) (lf 126458200178888)) (node (lf 1099004218327990436) (lf 1130511268944838682) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10537312403) (lf 10469212171) (lf 10537312403) (lf 10537312403)) (node (lf 16040452263) (lf 8264961099116549947444) (lf 16040452263) (lf 16040452263)) (node (lf 121510062301325) (lf 1035940072937799756) (lf 121510062301325) (lf 121510062301325)) (node (lf 811059) (lf 1130507971483648042) (lf 811059) (lf 811059))) (node (node (lf 981871590655615114) (lf 981896878281670732) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 9076653869361651925158) (lf 12214288438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295916693) (lf 125359358771296) (lf 14295916693) (lf 14295916693)) (node (lf 17249018049) (lf 1130534363252768862) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 872488965) (lf 3391797) (lf 828750302432985110) (lf 872488965)) (node (lf 10773348927599370608644) (lf 85769020981276) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 6644392003) (lf 14227767354) (lf 6644392003) (lf 6644392003)) (node (lf 1008928926708973774) (lf 1130491477332590612) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 1216014783430606854) (lf 3490145) (lf 909834889216999492) (lf 1216014783430606854)) (node (lf 90068884532267569981440010) (lf 100067101294636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15638077641) (lf 1026926276613275712) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 1103486373048336416) (lf 1908841) (lf 1908841))) (node (node (lf 7822230220957683957892) (lf 94567329153068) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 864788446912544912) (lf 7896071253637961613364) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14966989007) (lf 1026937270387376212) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 1103496269726875696) (lf 1859763) (lf 1859763))) (node (node (lf 103914386186381) (lf 14630469639) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515701) (lf 900819989488533558) (lf 1515701) (lf 1515701)) (node (lf 14430134423) (lf 136354877866086) (lf 14430134423) (lf 14430134423)) (node (lf 3547567) (lf 7010456377123196321800) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3309887) (lf 828759099197227040) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 8265042150715703230492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 1117015860944044090) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345490593) (lf 1103509461987557396) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 10805715081) (lf 3309935) (lf 8781650092559614853200) (lf 10805715081)) (node (lf 97318390292645) (lf 8265060173910305767468) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829979623499) (lf 117661166649416) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960547) (lf 138001058660388) (lf 7449960547) (lf 7449960547))) (node (node (lf 12416376981) (lf 100064886734902) (lf 12416376981) (lf 12416376981)) (node (lf 29140480991253) (lf 9150503893848021368884) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858317001) (lf 8412724221582542372950) (lf 114912858317001) (lf 114912858317001)) (node (lf 7986798647) (lf 138003608961118) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671579287) (lf 868363) (lf 10671579287) (lf 10671579287)) (node (lf 12685058221) (lf 8265123229802647207990) (lf 12685058221) (lf 12685058221)) (node (lf 1843401) (lf 1130491476527284232) (lf 1843401) (lf 1843401)) (node (lf 3244303) (lf 7231979435594699227144) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646729) (lf 3244363) (lf 7231979450987862016036) (lf 1646729)) (node (lf 12416508069) (lf 8265123215508996046876) (lf 12416508069) (lf 12416508069)) (node (lf 8412670172896167502018) (lf 7527172407557188288576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 1130514567211335702) (lf 15369789603) (lf 15369789603))) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 1008900882987483180) (lf 4228259887) (lf 4228259887)) (node (lf 1679437) (lf 954875279644983372) (lf 1679437) (lf 1679437)) (node (lf 1639368545190641708) (lf 138001058676774) (lf 1639368545190641708) (lf 1639368545190641708))) (node (node (lf 1515657) (lf 119856096297018) (lf 1515657) (lf 1515657)) (node (lf 65425170161687) (lf 9150611980239078457396) (lf 65425170161687) (lf 65425170161687)) (node (lf 14698586323) (lf 8412724223781565628506) (lf 14698586323) (lf 14698586323)) (node (lf 2056411) (lf 1103512763743715396) (lf 2056411) (lf 2056411))) (node (node (lf 15100813471) (lf 774704904928591900) (lf 15100813471) (lf 15100813471)) (node (lf 106115691372719) (lf 12214681654) (lf 106115691372719) (lf 106115691372719)) (node (lf 9224371956933029675162) (lf 1103496267042521096) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244315) (lf 8781316788803793485836) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 828750302298767380) (lf 1138821)) (node (lf 11476983971) (lf 8043600157037493141532) (lf 11476983971) (lf 11476983971)) (node (lf 106115288670369) (lf 981896874993221690) (lf 106115288670369) (lf 106115288670369)) (node (lf 69825498701903) (lf 1103489670241091596) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 112710479093893) (lf 3391835) (lf 8781505956480817807402) (lf 112710479093893)) (node (lf 1044936280432230564) (lf 136349911810076) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 44535120437257) (lf 8265123235300205346880) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208400242012188368994) (lf 1130525562596212762) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 117108525670547) (lf 981879282806915079) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416622125) (lf 819754096684089396) (lf 35737416622125) (lf 35737416622125)) (node (lf 990906280989769868) (lf 136353133035596) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2056437) (lf 1130517867088445482) (lf 2056437) (lf 2056437))) (node (node (lf 18143888236565) (lf 13691347020) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653868811560468630) (lf 7822284278442500816950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 15033253984) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 828739306377019400) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 1071957876451164182) (lf 1409392645)) (node (lf 125905692565667) (lf 7379562406379015110684) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235326147) (lf 1008923970718318650) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926440472734) (lf 1130496974890811412) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1695889) (lf 3506533) (lf 1071964475802632260) (lf 1695889)) (node (lf 94569476931722) (lf 981879282807029804) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027399365) (lf 1116998268758081600) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738633) (lf 1103496268653133856) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10256777044238822162438) (lf 954862086377865268) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3557187619) (lf 8486367063997741006900) (lf 3557187619) (lf 3557187619)) (node (lf 16040714443) (lf 126458065109076) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 1103509463866605616) (lf 2007269) (lf 2007269))) (node (node (lf 121506840682637) (lf 123152416636939) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711688377) (lf 8486421108292781178934) (lf 16711688377) (lf 16711688377)) (node (lf 16711868629) (lf 1032298) (lf 16711868629) (lf 16711868629)) (node (lf 3227913) (lf 828750301493461000) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7231862348606289805445) (lf 3440961) (lf 828753601907441700) (lf 7231862348606289805445)) (node (lf 10847144907794593103878) (lf 8265060165114212745244) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907571876035) (lf 15301640250) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101206689) (lf 1130491477466808342) (lf 15101206689) (lf 15101206689))) (node (node (lf 14027071633) (lf 3391859) (lf 14027071633) (lf 14027071633)) (node (lf 103915460059277) (lf 8412670155297269645356) (lf 103915460059277) (lf 103915460059277)) (node (lf 99739700883462732043010058) (lf 1008916276150272072) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7181262891) (lf 1130514568150859812) (lf 7181262891) (lf 7181262891))) (node (node (lf 1319063) (lf 100064887128118) (lf 1319063) (lf 1319063)) (node (lf 169328347742228) (lf 116560312827956) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085556881) (lf 1008923972731666518) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130743) (lf 1103489673596534846) (lf 16712130743) (lf 16712130743))) (node (node (lf 14966579351) (lf 136348770959466) (lf 14966579351) (lf 14966579351)) (node (lf 35738356244535) (lf 981884782781349942) (lf 35738356244535) (lf 35738356244535)) (node (lf 1794139) (lf 1130494775062216712) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 5903624713299868942348) (lf 3178773) (lf 3178773)))) (node (node (node (lf 352267) (lf 3178833) (lf 855785095410728998) (lf 352267)) (node (lf 11879637129) (lf 981870489130188828) (lf 11879637129) (lf 11879637129)) (node (lf 8412670172895966150788) (lf 7822338327135587500096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258211) (lf 1103509462121775126) (lf 7047258211) (lf 7047258211))) (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (node (lf 7449468971) (lf 126455380754476) (lf 7449468971) (lf 7449468971)) (node (lf 5167996997) (lf 8265123241897275113548) (lf 5167996997) (lf 5167996997)) (node (lf 69826438324303) (lf 1130514568285077542) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 50029725442067) (lf 475143) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015777091763) (lf 98964503085108) (lf 105015777091763) (lf 105015777091763)) (node (lf 14430134467) (lf 1008926171754922074) (lf 14430134467) (lf 14430134467)) (node (lf 2105589) (lf 1130525565817438282) (lf 2105589) (lf 2105589))) (node (node (lf 106113677893777) (lf 810733698726395932) (lf 106113677893777) (lf 106113677893777)) (node (lf 105565935550622) (lf 12214845494) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101305051) (lf 1103509461182251016) (lf 15101305051) (lf 15101305051)) (node (lf 3440925) (lf 8560027917512914272268) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 90117) (lf 3277089) (lf 828759097855049740) (lf 90117)) (node (lf 8265006124671624773776) (lf 8043591149838238384156) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738356162593) (lf 1008911876090232890) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305037) (lf 1130485979237498892) (lf 15101305037) (lf 15101305037))) (node (node (lf 1663115) (lf 3375445) (lf 1044936279760633894) (lf 1663115)) (node (lf 12416589989) (lf 9150593952646429409308) (lf 12416589989) (lf 12416589989)) (node (lf 14430101699) (lf 112163071557696) (lf 14430101699) (lf 14430101699)) (node (lf 6778560549) (lf 1130494776270176282) (lf 6778560549) (lf 6778560549))) (node (node (lf 46732801122323) (lf 810733704162213916) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702695) (lf 11543756844) (lf 11879702695) (lf 11879702695)) (node (lf 5436448781) (lf 123158993305676) (lf 5436448781) (lf 5436448781)) (node (lf 16040902862) (lf 1103509463195516966) (lf 16040902862) (lf 16040902862))) (node (node (lf 10404369013426366930954) (lf 12885426183) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 101717107859607) (lf 918834384642457654) (lf 101717107859607) (lf 101717107859607)) (node (lf 46734814781461) (lf 14630600794) (lf 46734814781461) (lf 46734814781461)) (node (lf 1810621) (lf 1130525566220091472) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1335435) (lf 3309867) (lf 936849887495585812) (lf 1335435)) (node (lf 8338730055520019054755) (lf 9150404801462079504412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9445602264933595480224) (lf 13690830906) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 12913153249393756520526) (lf 1130525561656688652) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 7527046280383705464964) (lf 3211615) (lf 999900284157935664) (lf 7527046280383705464964)) (node (lf 1400875) (lf 8043591158634331406380) (lf 1400875) (lf 1400875)) (node (lf 1477237857281671176) (lf 8412724209487914467392) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 15638257831) (lf 1103473178908606496) (lf 15638257831) (lf 15638257831))) (node (node (lf 12147925125) (lf 1035922481624170540) (lf 12147925125) (lf 12147925125)) (node (lf 11879702701) (lf 1008905279020417076) (lf 11879702701) (lf 11879702701)) (node (lf 6376005711) (lf 119860995244116) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 1130534359763107882) (lf 2023651) (lf 2023651))) (node (node (lf 1279039888305635340) (lf 981902372551442443) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953526455) (lf 864791191127326774) (lf 12953526455) (lf 12953526455)) (node (lf 14967038163) (lf 126459138850916) (lf 14967038163) (lf 14967038163)) (node (lf 3260675) (lf 6051207670890045292552) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630814725) (lf 3391803) (lf 882806692369694746) (lf 4630814725)) (node (lf 12148056197) (lf 8412580074508629049372) (lf 12148056197) (lf 12148056197)) (node (lf 15235375299) (lf 1026940568519524410) (lf 15235375299) (lf 15235375299)) (node (lf 193520556818464) (lf 1103486372243030036) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 1695903) (lf 3309929) (lf 1071971072872398928) (lf 1695903)) (node (lf 3288703019) (lf 7822284272944942678060) (lf 3288703019) (lf 3288703019)) (node (lf 14027399305) (lf 8043699260418551283784) (lf 14027399305) (lf 14027399305)) (node (lf 15638257893) (lf 1130534359092019232) (lf 15638257893) (lf 15638257893))) (node (node (lf 12282224791) (lf 1026919677798285319) (lf 12282224791) (lf 12282224791)) (node (lf 12282405043) (lf 8043681235024925491252) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412361) (lf 14228111444) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147495) (lf 138001461477438) (lf 8121147495) (lf 8121147495))) (node (node (lf 8117414157133615939724) (lf 15301640203) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1414164371814629418) (lf 954863185017077814) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16711868617) (lf 1103463281693196296) (lf 16711868617) (lf 16711868617)) (node (lf 3195149) (lf 7231862342004387381256) (lf 3195149) (lf 3195149)))) (node (node (node (lf 145136138895364) (lf 3227973) (lf 855785095276511268) (lf 145136138895364)) (node (lf 15503515811) (lf 8043735265026314502172) (lf 15503515811) (lf 15503515811)) (node (lf 125907840344261) (lf 126452293746746) (lf 125907840344261) (lf 125907840344261)) (node (lf 6913040483) (lf 1130496975025029142) (lf 6913040483) (lf 6913040483))) (node (node (lf 1812111379) (lf 3408249) (lf 1812111379) (lf 1812111379)) (node (lf 792728653582860428) (lf 981879283881033772) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120410282221763) (lf 13422641224) (lf 120410282221763) (lf 120410282221763)) (node (lf 13355938164155175485482) (lf 1103509463061299236) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 12416458901) (lf 109955995090955) (lf 12416458901) (lf 12416458901)) (node (lf 9002839869819446395028) (lf 981883683269722164) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008921229322158224) (lf 126458199326806) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2039929) (lf 1103509464806129726) (lf 2039929) (lf 2039929))) (node (node (lf 158333969637404) (lf 1032203) (lf 158333969637404) (lf 158333969637404)) (node (lf 34638576148527) (lf 1026920777712959542) (lf 34638576148527) (lf 34638576148527)) (node (lf 1558297154224209946) (lf 134702523547656) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211543) (lf 828743704692031500) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286727) (lf 3227941) (lf 936849886958714892) (lf 286727)) (node (lf 6644080675) (lf 98966515908636) (lf 6644080675) (lf 6644080675)) (node (lf 106115691421873) (lf 12885426234) (lf 106115691421873) (lf 106115691421873)) (node (lf 14832738461) (lf 1130493675819008012) (lf 14832738461) (lf 14832738461))) (node (node (lf 9887797112474035109892) (lf 3490133) (lf 8191291208715307974694) (lf 9887797112474035109892)) (node (lf 15637880997) (lf 125354795368476) (lf 15637880997) (lf 15637880997)) (node (lf 117661570236610) (lf 8412670166292385923136) (lf 117661570236610) (lf 117661570236610)) (node (lf 1099005867797004484) (lf 138001058578458) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 10182836931262867980292) (lf 981870486713761799) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819226795) (lf 7822239241346715402292) (lf 12819226795) (lf 12819226795)) (node (lf 121509793849485) (lf 9150611993433217990732) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407076245678) (lf 1130500274902138922) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 120407194820755) (lf 963880277192015879) (lf 120407194820755) (lf 120407194820755)) (node (lf 100617327796375) (lf 1026920777309962294) (lf 100617327796375) (lf 100617327796375)) (node (lf 1531270608053633044) (lf 14630764634) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563640382) (lf 1103509466953613406) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1597603) (lf 3260721) (lf 7674728321559367811092) (lf 1597603)) (node (lf 55528894275589) (lf 954848888547131420) (lf 55528894275589) (lf 55528894275589)) (node (lf 5033730115) (lf 1008922871206674490) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195727) (lf 1103464382010146836) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 385031) (lf 3375457) (lf 999903583229689918) (lf 385031)) (node (lf 90067113590792198824411146) (lf 810742499382820908) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15638012101) (lf 1026926275271098432) (lf 15638012101) (lf 15638012101)) (node (lf 16040911015) (lf 1130500274231050272) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525670533) (lf 11543863340) (lf 117108525670533) (lf 117108525670533)) (node (lf 11879686289) (lf 98964502691892) (lf 11879686289) (lf 11879686289)) (node (lf 7449862223) (lf 123159530176596) (lf 7449862223) (lf 7449862223)) (node (lf 2056403) (lf 1130507971886301232) (lf 2056403) (lf 2056403))) (node (node (lf 88521223397517) (lf 1008926169741606923) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711622839) (lf 7896107283534492270646) (lf 16711622839) (lf 16711622839)) (node (lf 14967038103) (lf 136354743648356) (lf 14967038103) (lf 14967038103)) (node (lf 3350935) (lf 6125012661583527231496) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3522875) (lf 828752502127362080) (lf 13221568645)) (node (lf 125906229502117) (lf 9150449837458353291292) (lf 125906229502117) (lf 125906229502117)) (node (lf 55530505183301) (lf 119855223881786) (lf 55530505183301) (lf 55530505183301)) (node (lf 17248821471) (lf 1103496267847827476) (lf 17248821471) (lf 17248821471))) (node (node (lf 10805715085) (lf 3162479) (lf 8781695118660283990078) (lf 10805715085)) (node (lf 3288703013) (lf 105564659515436) (lf 3288703013) (lf 3288703013)) (node (lf 50033081294923) (lf 8265096218100487585864) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638241481) (lf 1103478676735262756) (lf 15638241481) (lf 15638241481))) (node (node (lf 963870386419851410) (lf 12080021515) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12282388627) (lf 8265060178308352278580) (lf 12282388627) (lf 12282388627)) (node (lf 1513262256791076940) (lf 981902373625217110) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 8523800663) (lf 134704134553680) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805829783) (lf 15435874315) (lf 10805829783) (lf 10805829783)) (node (lf 12953559221) (lf 117659958689846) (lf 12953559221) (lf 12953559221)) (node (lf 1843413) (lf 1103466580228128776) (lf 1843413) (lf 1843413)) (node (lf 3326221) (lf 999900281473581064) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122437) (lf 3490121) (lf 999900283352629284) (lf 1122437)) (node (lf 127005875364007) (lf 9150539909450900865052) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289221) (lf 16643981370) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913024035) (lf 138001058545686) (lf 6913024035) (lf 6913024035))) (node (node (lf 10403094675) (lf 3506553) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 8412724198492798189612) (lf 1433647) (lf 1433647)) (node (lf 981897982156300426) (lf 8265096220299510841420) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 827469) (lf 1103478676869480486) (lf 827469) (lf 827469))) (node (node (lf 12416458889) (lf 117653516009483) (lf 12416458889) (lf 12416458889)) (node (lf 34638307680279) (lf 1008905281033994292) (lf 34638307680279) (lf 34638307680279)) (node (lf 6107603027) (lf 136353804124246) (lf 6107603027) (lf 6107603027)) (node (lf 25233924200) (lf 1103496271069052996) (lf 25233924200) (lf 25233924200))) (node (node (lf 10805829789) (lf 8264916049926136627228) (lf 10805829789) (lf 10805829789)) (node (lf 11732696719620923932718) (lf 1035927976967716918) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 122610245001371) (lf 1103489669972656136) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 7674512144379207122956) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548883) (lf 3211559) (lf 7231979437793722482700) (lf 548883)) (node (lf 11476967587) (lf 7084369465202851627036) (lf 11476967587) (lf 11476967587)) (node (lf 106115691323553) (lf 13422362682) (lf 106115691323553) (lf 106115691323553)) (node (lf 69825498701915) (lf 1130500272888872972) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 112710479126669) (lf 3424599) (lf 1071957877793341482) (lf 112710479126669)) (node (lf 15637815433) (lf 1035913684658733084) (lf 15637815433) (lf 15637815433)) (node (lf 126458200178882) (lf 954868682575216704) (lf 126458200178882) (lf 126458200178882)) (node (lf 1099005867796758692) (lf 1130514567479771162) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 12147925139) (lf 864785695783780396) (lf 12147925139) (lf 12147925139)) (node (lf 16040583343) (lf 819754095341912116) (lf 16040583343) (lf 16040583343)) (node (lf 121509793800333) (lf 13691076684) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 1103489672254357546) (lf 679987) (lf 679987))) (node (node (lf 981870491076804746) (lf 1026932871938015239) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 9076653869361651925142) (lf 1116992771199549494) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295802005) (lf 9150612004428334268512) (lf 14295802005) (lf 14295802005)) (node (lf 17248821441) (lf 1103512766159634536) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1409359877) (lf 3424565) (lf 828753600967917590) (lf 1409359877)) (node (lf 11611185315) (lf 10469457948) (lf 11611185315) (lf 11611185315)) (node (lf 1614019) (lf 1117009263874179130) (lf 1614019) (lf 1614019)) (node (lf 8265145767599913156766) (lf 1130493676355878932) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1187979) (lf 3514795) (lf 936856486981271620) (lf 1187979)) (node (lf 783720904639398026) (lf 864785690750566444) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027399305) (lf 126456722931776) (lf 14027399305) (lf 14027399305)) (node (lf 66527500755045) (lf 1130507970812559392) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1237015) (lf 864790093830291508) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 8043645206227906461748) (lf 1466419) (lf 1466419)) (node (lf 16040730831) (lf 125358553464916) (lf 16040730831) (lf 16040730831)) (node (lf 1728691) (lf 1130517867491098672) (lf 1728691) (lf 1728691))) (node (node (lf 121506572230797) (lf 119855223881739) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711622837) (lf 7896125297933001785398) (lf 16711622837) (lf 16711622837)) (node (lf 14967038103) (lf 15436071014) (lf 14967038103) (lf 14967038103)) (node (lf 3383707) (lf 6051252706886319079432) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 855785095008075808) (lf 11074183301)) (node (lf 1368103) (lf 109961632350236) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 123153758814266) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305041) (lf 1130531059751780372) (lf 15101305041) (lf 15101305041))) (node (node (lf 11879456905) (lf 3342703) (lf 11879456905) (lf 11879456905)) (node (lf 103915728511147) (lf 112161729380396) (lf 103915728511147) (lf 103915728511147)) (node (lf 58829174300739) (lf 9150548940839411433544) (lf 58829174300739) (lf 58829174300739)) (node (lf 7449960523) (lf 1103486373316771876) (lf 7449960523) (lf 7449960523))) (node (node (lf 1237141) (lf 864791188308672523) (lf 1237141) (lf 1237141)) (node (lf 169328347856932) (lf 918833288486420532) (lf 169328347856932) (lf 169328347856932)) (node (lf 123709085573325) (lf 1008923971389489238) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986667575) (lf 134705745166440) (lf 7986667575) (lf 7986667575))) (node (node (lf 12819095707) (lf 1138794) (lf 12819095707) (lf 12819095707)) (node (lf 12685058205) (lf 8486484158687564480566) (lf 12685058205) (lf 12685058205)) (node (lf 2040033) (lf 1103472077786349576) (lf 2040033) (lf 2040033)) (node (lf 3260687) (lf 8781505937789120135176) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1138699) (lf 3260747) (lf 8781505953182282924068) (lf 1138699)) (node (lf 11208532105) (lf 8412697168098940895260) (lf 11208532105) (lf 11208532105)) (node (lf 7822338331541218279556) (lf 8043681241621995257920) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007363) (lf 1103496267982045206) (lf 15504007363) (lf 15504007363))) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (node (lf 7449485359) (lf 125355869110316) (lf 7449485359) (lf 7449485359)) (node (lf 44535388921925) (lf 8412679180088710447180) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 1103486373450989606) (lf 1957999) (lf 1957999))) (node (node (lf 828750302433935496) (lf 125351036928011) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11437512784544503578662) (lf 1026919679543509044) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916739) (lf 1008926170412744794) (lf 14295916739) (lf 14295916739)) (node (lf 2105595) (lf 1130534361507938372) (lf 2105595) (lf 2105595))) (node (node (lf 10805813393) (lf 94568469331996) (lf 10805813393) (lf 10805813393)) (node (lf 106115691372703) (lf 1116992771199942710) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956933029609626) (lf 1130517864806744072) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277083) (lf 828747003226963980) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 828752501322055700) (lf 1204357)) (node (lf 12013854883) (lf 8264961085922410414108) (lf 12013854883) (lf 12013854883)) (node (lf 141300197630113) (lf 1008918473160097850) (lf 141300197630113) (lf 141300197630113)) (node (lf 52232909938767) (lf 1130514566540247052) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 112711552835717) (lf 3440987) (lf 8191291210914331230250) (lf 112711552835717)) (node (lf 1044931881714614408) (lf 10470015004) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729259970569) (lf 8412697187890150195264) (lf 57729259970569) (lf 57729259970569)) (node (lf 13208400238713586335782) (lf 1103509462390210586) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 117110136283283) (lf 981879286095626284) (lf 117110136283283) (lf 117110136283283)) (node (lf 1369129474381430828) (lf 864790088797077556) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 990904631520952460) (lf 13691240524) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007267) (lf 1103503965905731626) (lf 2007267) (lf 2007267))) (node (node (lf 18143888236557) (lf 963886874261880843) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288719541) (lf 8043645207327418089526) (lf 106115288719541) (lf 106115288719541)) (node (lf 1540295950055694418) (lf 1117015860944126048) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 3195139) (lf 7231754255613330292744) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 828750302701420570) (lf 2483134469)) (node (lf 125906229436579) (lf 7527136358968959959068) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663171) (lf 1026938369496236090) (lf 1663171) (lf 1663171)) (node (lf 1004422578034032798) (lf 1103478675661520916) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1302667) (lf 3539301) (lf 936859785516154954) (lf 1302667)) (node (lf 95668988559498) (lf 94565114003500) (lf 95668988559498) (lf 95668988559498)) (node (lf 114912455598217) (lf 105561572851776) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621353597059760200) (lf 1130517866417356832) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1252047979033059334) (lf 963869282075574283) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 3557187603) (lf 864790091615698996) (lf 3557187603) (lf 3557187603)) (node (lf 1827023) (lf 14227947604) (lf 1827023) (lf 1827023)) (node (lf 2007253) (lf 1130531061630828592) (lf 2007253) (lf 2007253))) (node (node (lf 103914386137229) (lf 15033171975) (lf 103914386137229) (lf 103914386137229)) (node (lf 16711688377) (lf 112162400469046) (lf 16711688377) (lf 16711688377)) (node (lf 1761493) (lf 136347898544234) (lf 1761493) (lf 1761493)) (node (lf 3260681) (lf 7010483398720960593928) (lf 3260681) (lf 3260681)))) (node (node (node (lf 73735) (lf 3506497) (lf 828755800930730020) (lf 73735)) (node (lf 10847144912192639614982) (lf 918820093004709916) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747289283) (lf 1117018059967332410) (lf 117111747289283) (lf 117111747289283)) (node (lf 17248821409) (lf 1103472078725873686) (lf 17248821409) (lf 17248821409))) (node (node (lf 14027202705) (lf 3424627) (lf 14027202705) (lf 14027202705)) (node (lf 97318390243469) (lf 954857686116761644) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291179273090748661770) (lf 8486529204579442917448) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076801099) (lf 1103496268921569316) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 12416376969) (lf 12214255627) (lf 12416376969) (lf 12416376969)) (node (lf 99517816152213) (lf 954862085505450036) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008921229322191048) (lf 8486529212276024311894) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577781975) (lf 1130511271360757822) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966841503) (lf 9329164394) (lf 14966841503) (lf 14966841503)) (node (lf 35738356244527) (lf 8412724203990356328502) (lf 35738356244527) (lf 35738356244527)) (node (lf 52232909905947) (lf 1103475376321282056) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195157) (lf 6051198665889813790732) (lf 3195157) (lf 3195157)))) (node (node (node (lf 614411) (lf 3211601) (lf 882806693175001126) (lf 614411)) (node (lf 15637815463) (lf 8412724189696705167388) (lf 15637815463) (lf 15637815463)) (node (lf 8412670172896167501956) (lf 8265060184905422045248) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6778806309) (lf 1130531059885998102) (lf 6778806309) (lf 6778806309))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243495) (lf 11543593004) (lf 4228243495) (lf 4228243495)) (node (lf 42336231399437) (lf 119860458373196) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324271) (lf 1103496269055787046) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 50031738724379) (lf 475147) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107957927) (lf 136351522422836) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134419) (lf 125358956118106) (lf 14430134419) (lf 14430134419)) (node (lf 2105565) (lf 1103509465611436106) (lf 2105565) (lf 2105565))) (node (node (lf 123708011454621) (lf 7084360458003596869660) (lf 123708011454621) (lf 123708011454621)) (node (lf 105565935485086) (lf 1116992771602710582) (lf 105565935485086) (lf 105565935485086)) (node (lf 14832853205) (lf 1103512759717183496) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 828753600296828940) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155653) (lf 3326241) (lf 8560081960708442816524) (lf 155653)) (node (lf 1335331) (lf 8264952078723155656732) (lf 1335331) (lf 1335331)) (node (lf 175926223028272) (lf 1026926274868150330) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101304989) (lf 1130488178260787212) (lf 15101304989) (lf 15101304989))) (node (node (lf 1155085) (lf 3391829) (lf 1071957877524906022) (lf 1155085)) (node (lf 11879620745) (lf 1008892086894460956) (lf 11879620745) (lf 11879620745)) (node (lf 15503843523) (lf 9150503900445091135552) (lf 15503843523) (lf 15503843523)) (node (lf 13134550210374361710628) (lf 1130496975293464602) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 46731190509573) (lf 85765799510023) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819243183) (lf 1116987274044571692) (lf 12819243183) (lf 12819243183)) (node (lf 114912724082885) (lf 9150593979034708475980) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040902830) (lf 1103512761730449446) (lf 16040902830) (lf 16040902830))) (node (node (lf 10404369013426299748362) (lf 12885426187) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 135802102669479) (lf 954863182198292534) (lf 135802102669479) (lf 135802102669479)) (node (lf 186922681647172) (lf 1117012562409242714) (lf 186922681647172) (lf 186922681647172)) (node (lf 1153058959936684220) (lf 1103509466014089296) (lf 1153058959936684220) (lf 1153058959936684220)))) (node (node (node (lf 1597579) (lf 3178801) (lf 999900282278887444) (lf 1597579)) (node (lf 1351717) (lf 819740902544556060) (lf 1351717) (lf 1351717)) (node (lf 9445602264933327044768) (lf 1117004865827602490) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 12913288357932669026382) (lf 1103509461450686476) (lf 12913288357932669026382) (lf 12913288357932669026382))) (node (node (lf 7527046286980976582794) (lf 3277151) (lf 1071957878195994672) (lf 7527046286980976582794)) (node (lf 32438747504683) (lf 8412526040109193527340) (lf 32438747504683) (lf 32438747504683)) (node (lf 12101532530700077006856) (lf 8486511185782886891584) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040911075) (lf 1130494776672829472) (lf 16040911075) (lf 16040911075))) (node (node (lf 14295408773) (lf 94565113888775) (lf 14295408773) (lf 14295408773)) (node (lf 106114751783085) (lf 1026919677798334516) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449747535) (lf 9150566961834990714964) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 134702523875376) (lf 2023635) (lf 2023635))) (node (node (lf 1279038238836817932) (lf 1008923970718318603) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 136902151184567) (lf 105565330604086) (lf 136902151184567) (lf 136902151184567)) (node (lf 1761491) (lf 15301689444) (lf 1761491) (lf 1761491)) (node (lf 3285391) (lf 828744803935240200) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 3440955) (lf 936849887898239002) (lf 9463472261)) (node (lf 15369412773) (lf 8486367050803601473564) (lf 15369412773) (lf 15369412773)) (node (lf 1613893) (lf 119853881704506) (lf 1613893) (lf 1613893)) (node (lf 193520556703776) (lf 1130507970007253012) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1695919) (lf 3342697) (lf 1071978769453793374) (lf 1695919)) (node (lf 24741897609229) (lf 8265006130714777223212) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035209) (lf 8265060189303468556360) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712016103) (lf 1103473179177041956) (lf 16712016103) (lf 16712016103))) (node (node (lf 14429708439) (lf 1026919677798285323) (lf 14429708439) (lf 14429708439)) (node (lf 12148170915) (lf 8265042163909842763828) (lf 12148170915) (lf 12148170915)) (node (lf 53331750395977) (lf 1117009264277127252) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147479) (lf 134703329247300) (lf 8121147479) (lf 8121147479))) (node (node (lf 8117414155484147122316) (lf 15301959780) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1414164371814629402) (lf 8043744286519220420662) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1761481) (lf 1130484879457419272) (lf 1761481) (lf 1761481)) (node (lf 3244301) (lf 828753600028393480) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1188989884648439812) (lf 3342661) (lf 882806693040783396) (lf 1188989884648439812)) (node (lf 12282355879) (lf 8265096193911231774748) (lf 12282355879) (lf 12282355879)) (node (lf 125908377215173) (lf 868410) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181475939) (lf 1103478675795738646) (lf 7181475939) (lf 7181475939))) (node (node (lf 1812127763) (lf 3424633) (lf 1812127763) (lf 1812127763)) (node (lf 846773498580123788) (lf 119858310889516) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 120410416439491) (lf 109959619362888) (lf 120410416439491) (lf 120410416439491)) (node (lf 876645) (lf 1103512761596231716) (lf 876645) (lf 876645))) (node (node (lf 1319061) (lf 112155286781959) (lf 1319061) (lf 1319061)) (node (lf 9002857884217955877012) (lf 8412724202890844700724) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008921229187940496) (lf 1035945570495938646) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 206716307161192) (lf 1130531062570352702) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 158336117121052) (lf 774704901707366428) (lf 158336117121052) (lf 158336117121052)) (node (lf 69823216705591) (lf 125356540198966) (lf 69823216705591) (lf 69823216705591)) (node (lf 1558295504352788506) (lf 138001058430984) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227927) (lf 7010429357724455305228) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 155659) (lf 3260709) (lf 999900281742016524) (lf 155659)) (node (lf 2886000675) (lf 9150395794262824747036) (lf 2886000675) (lf 2886000675)) (node (lf 106115691421857) (lf 1116998268757737530) (lf 106115691421857) (lf 106115691421857)) (node (lf 1826911) (lf 1103473177566429196) (lf 1826911) (lf 1826911))) (node (node (lf 9887797121270128132100) (lf 3539285) (lf 828759099868315690) (lf 9887797121270128132100)) (node (lf 15637717129) (lf 9150611967044938924060) (lf 15637717129) (lf 15637717129)) (node (lf 126457663258818) (lf 954868681233039424) (lf 126457663258818) (lf 126457663258818)) (node (lf 1099005867797004452) (lf 1130507970409906202) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 10182981046450943836164) (lf 981870490002604060) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16040452267) (lf 7896026217641687826484) (lf 16040452267) (lf 16040452267)) (node (lf 121510062301381) (lf 1026932873683042380) (lf 121510062301381) (lf 121510062301381)) (node (lf 974931) (lf 134702523826218) (lf 974931) (lf 974931))) (node (node (lf 711654513434574986) (lf 109958276907015) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105015642742935) (lf 1035927976698921014) (lf 105015642742935) (lf 105015642742935)) (node (lf 186922681532436) (lf 1117012562812010586) (lf 186922681532436) (lf 186922681532436)) (node (lf 1720444884563509310) (lf 1130531064717836382) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 873787397950750852) (lf 3309873) (lf 8560226080294565445652) (lf 873787397950750852)) (node (lf 10773132750418740527108) (lf 981870486714007580) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5570601027) (lf 1026937269984591930) (lf 5570601027) (lf 5570601027)) (node (lf 122610245099727) (lf 1130485979774369812) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 647175) (lf 3408225) (lf 1044939579503476798) (lf 647175)) (node (lf 90068884478223274941366282) (lf 8264961094718503436332) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490495625) (lf 125357211287616) (lf 13490495625) (lf 13490495625)) (node (lf 16577781927) (lf 134702523744288) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136348821) (lf 1116987274916986924) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751766673) (lf 7527136372163099492404) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448523) (lf 9150593983432754987092) (lf 14027448523) (lf 14027448523)) (node (lf 2056371) (lf 1103489672657010736) (lf 2056371) (lf 2056371))) (node (node (lf 103914654638235) (lf 119853881704459) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526453) (lf 8043681236124437119030) (lf 12953526453) (lf 12953526453)) (node (lf 2023639) (lf 15301853284) (lf 2023639) (lf 2023639)) (node (lf 3449251) (lf 6272586614173472079880) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 3244351) (lf 828753601639006240) (lf 10000375941)) (node (lf 125905692565637) (lf 864776898818342940) (lf 125905692565637) (lf 125905692565637)) (node (lf 55531042054213) (lf 123152416636986) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321377) (lf 1130517865612050452) (lf 15101321377) (lf 15101321377))) (node (node (lf 11879456909) (lf 3244399) (lf 8781695121958818873412) (lf 11879456909)) (node (lf 3288702989) (lf 864785694911365164) (lf 3288702989) (lf 3288702989)) (node (lf 58829174317131) (lf 116561655005256) (lf 58829174317131) (lf 58829174317131)) (node (lf 16712016073) (lf 1130500274499485732) (lf 16712016073) (lf 16712016073))) (node (node (lf 10805764245) (lf 12080734260) (lf 10805764245) (lf 10805764245)) (node (lf 819754100241744018) (lf 918833287144243252) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1513262256791076936) (lf 119861129461846) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8523800631) (lf 138002669437008) (lf 8523800631) (lf 8523800631))) (node (node (lf 12819112095) (lf 15436177510) (lf 12819112095) (lf 12819112095)) (node (lf 12953559213) (lf 9150548930943806783542) (lf 12953559213) (lf 12953559213)) (node (lf 1745097) (lf 1130488177992351752) (lf 1745097) (lf 1745097)) (node (lf 3162383) (lf 1044936277747367944) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1187977) (lf 3162443) (lf 1044936279626416164) (lf 1187977)) (node (lf 1035927981531652258) (lf 954848891365916700) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125907840311429) (lf 1032250) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 1130507970141470742) (lf 15504023779) (lf 15504023779))) (node (node (lf 12013707411) (lf 3539321) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 1008900881645305900) (lf 3288719403) (lf 3288719403)) (node (lf 981896882577490058) (lf 116561923440716) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 827437) (lf 1130500274633703462) (lf 827437) (lf 827437))) (node (node (lf 1319049) (lf 119852807700487) (lf 1319049) (lf 1319049)) (node (lf 30239992635415) (lf 1026919678201331764) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107619411) (lf 14362329174) (lf 6107619411) (lf 6107619411)) (node (lf 16712016057) (lf 1103503967650562116) (lf 16712016057) (lf 16712016057))) (node (node (lf 123705863954589) (lf 8412490002516081475612) (lf 123705863954589) (lf 123705863954589)) (node (lf 11732696719620923899950) (lf 126456051843126) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 120410684874907) (lf 1103492968507588616) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162395) (lf 8191020978444014092300) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548899) (lf 3227943) (lf 828744804740546580) (lf 548899)) (node (lf 12013838499) (lf 7527091322972686172188) (lf 12013838499) (lf 12013838499)) (node (lf 141300197744817) (lf 954875276826345530) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690001999) (lf 138001058463756) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 112711552868493) (lf 3490135) (lf 7231979454286396899370) (lf 112711552868493)) (node (lf 15637880969) (lf 10469851164) (lf 15637880969) (lf 15637880969)) (node (lf 1646665) (lf 8265105220901695832128) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1130517866014703642) (lf 1892455) (lf 1892455))) (node (node (lf 14295408787) (lf 918828891312324652) (lf 14295408787) (lf 14295408787)) (node (lf 8781505959783715651750) (lf 100067638165556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 990906280989769924) (lf 1117004865827848268) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1666396739890462770) (lf 1130514568553513002) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 981871590588432522) (lf 112159515033676) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9076626847213796245654) (lf 100064014319670) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510330671253) (lf 1026943868799320160) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303889002688) (lf 1130534363923857512) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 2483101701) (lf 3506485) (lf 936849887629803542) (lf 2483101701)) (node (lf 12148056227) (lf 1116978477548388380) (lf 12148056227) (lf 12148056227)) (node (lf 13624713411) (lf 116556688949306) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926708973726) (lf 1103473178103300116) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 1302673) (lf 3391845) (lf 999906881764573252) (lf 1302673)) (node (lf 783720904639398026) (lf 918828887084318764) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1908937) (lf 1035933475868033088) (lf 1908937) (lf 1908937)) (node (lf 57731273498697) (lf 1103489671583268896) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1252030384766599174) (lf 900818886352863243) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 3691421747) (lf 8265006135112823734324) (lf 3691421747) (lf 3691421747)) (node (lf 1695947) (lf 9150611997831264501844) (lf 1695947) (lf 1695947)) (node (lf 9224480056518695862450) (lf 1103503966308384816) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88521223348365) (lf 119856096591962) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622837) (lf 8043699250522946633782) (lf 16711622837) (lf 16711622837)) (node (lf 15101255893) (lf 1117019159881777254) (lf 15101255893) (lf 15101255893)) (node (lf 3178761) (lf 6125039683181291503624) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 882806692772347936) (lf 13221666949)) (node (lf 56628540203047) (lf 900805695837372444) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115943860034904068) (lf 1035953265466703930) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123709890896033) (lf 1130534358286712852) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 14026940553) (lf 3482023) (lf 14026940553) (lf 14026940553)) (node (lf 97318390292621) (lf 9150503889449974857772) (lf 97318390292621) (lf 97318390292621)) (node (lf 58829979639883) (lf 119860189937736) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960491) (lf 1130507971080994852) (lf 7449960491) (lf 7449960491))) (node (node (lf 10805764233) (lf 918834388870463542) (lf 10805764233) (lf 10805764233)) (node (lf 169328347856916) (lf 8043735278220454035508) (lf 169328347856916) (lf 169328347856916)) (node (lf 123709085556937) (lf 123159664394326) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130791) (lf 134706147819630) (lf 16712130791) (lf 16712130791))) (node (node (lf 14966579355) (lf 136347495776263) (lf 14966579355) (lf 14966579355)) (node (lf 12684992669) (lf 981884781439172662) (lf 12684992669) (lf 12684992669)) (node (lf 2040009) (lf 1130493675550572552) (lf 2040009) (lf 2040009)) (node (lf 3293455) (lf 5534689831825006821388) (lf 3293455) (lf 3293455)))) (node (node (node (lf 106507) (lf 3293515) (lf 828755801064947750) (lf 106507)) (node (lf 15637733541) (lf 981870487788011548) (lf 15637733541) (lf 15637733541)) (node (lf 8412634141899923931268) (lf 8265042170506912530496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007331) (lf 1130517865746268182) (lf 15504007331) (lf 15504007331))) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (node (lf 3154468903) (lf 9150611975841031946284) (lf 3154468903) (lf 3154468903)) (node (lf 5436448843) (lf 117661435084876) (lf 5436448843) (lf 5436448843)) (node (lf 69826438324327) (lf 1130507971215212582) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1269787) (lf 7114014727) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503578646) (lf 126455917625396) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295916691) (lf 123159932829786) (lf 14295916691) (lf 14295916691)) (node (lf 2056413) (lf 1130517869235929162) (lf 2056413) (lf 2056413))) (node (node (lf 12953329821) (lf 774704906270769180) (lf 12953329821) (lf 12953329821)) (node (lf 864796144030826654) (lf 100064014712886) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224362949183415074970) (lf 1103503963624030216) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326235) (lf 828750301761896460) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 828753600833699860) (lf 1335429)) (node (lf 15235080355) (lf 8412535038512355262492) (lf 15235080355) (lf 15235080355)) (node (lf 7121298999747529801888) (lf 1026932871938015290) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 69825364451415) (lf 1103496267310956556) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 112711552966797) (lf 3490139) (lf 8781650071668893925418) (lf 112711552966797)) (node (lf 1044936279761125512) (lf 1116978477951549468) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729796874249) (lf 119859653066816) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257891) (lf 1130531060154433562) (lf 15638257891) (lf 15638257891))) (node (node (lf 10537312389) (lf 1008900880973791243) (lf 10537312389) (lf 10537312389)) (node (lf 1369129474381430828) (lf 918833285130829876) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 990906280989720716) (lf 1117004866230616140) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007251) (lf 1130525563669954602) (lf 2007251) (lf 2007251))) (node (node (lf 15944730714125) (lf 981901273039798283) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416639157) (lf 8265006136212335362102) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856248672278) (lf 136354475212896) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3219847) (lf 828743704423596040) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 828752501724708890) (lf 4630618117)) (node (lf 12148121765) (lf 7822284264148849655836) (lf 12148121765) (lf 12148121765)) (node (lf 1728707) (lf 117654858416186) (lf 1728707) (lf 1728707)) (node (lf 1843297) (lf 1130500273425743892) (lf 1843297) (lf 1843297))) (node (node (lf 1433739) (lf 3359079) (lf 1044946176573243466) (lf 1433739)) (node (lf 1417261) (lf 11543199788) (lf 1417261) (lf 1417261)) (node (lf 15638012101) (lf 136352327729216) (lf 15638012101) (lf 15638012101)) (node (lf 1621361843598311496) (lf 1103503965234642976) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 10256777044238822162438) (lf 981883680853491723) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3959873587) (lf 105565196386356) (lf 3959873587) (lf 3959873587)) (node (lf 1958095) (lf 1117009263874359380) (lf 1958095) (lf 1958095)) (node (lf 2007221) (lf 1103512762401538096) (lf 2007221) (lf 2007221))) (node (node (lf 6936696433977169445004) (lf 15033171979) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 2039993) (lf 918834387998048310) (lf 2039993) (lf 2039993)) (node (lf 15101255881) (lf 16644030584) (lf 15101255881) (lf 15101255881)) (node (lf 3293449) (lf 6125057697579801018376) (lf 3293449) (lf 3293449)))) (node (node (node (lf 188423) (lf 3522881) (lf 8560054952304818077732) (lf 188423)) (node (lf 10847144912193109417990) (lf 112160655638556) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907840311491) (lf 125352782102586) (lf 125907840311491) (lf 125907840311491)) (node (lf 141302345375905) (lf 1130493676490096662) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 7674638256168252833928) (lf 3506547) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103915728511117) (lf 116559775957036) (lf 103915728511117) (lf 103915728511117)) (node (lf 99740291233317385855918090) (lf 125357748158536) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076801067) (lf 1130517866685792292) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1237129) (lf 105557411708935) (lf 1237129) (lf 1237129)) (node (lf 101716973625493) (lf 117659824472116) (lf 101716973625493) (lf 101716973625493)) (node (lf 8265082710607389065360) (lf 125358687682646) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16577781943) (lf 1130514569895690302) (lf 16577781943) (lf 16577781943))) (node (node (lf 8191210140627843104918) (lf 16643981319) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823350956091) (lf 123157516910646) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232909840411) (lf 1130496974085505032) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 6124985642184786214924) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1155211) (lf 3244369) (lf 909828290939273254) (lf 1155211)) (node (lf 12416508041) (lf 8486511165991677591580) (lf 12416508041) (lf 12416508041)) (node (lf 15503794371) (lf 8412634137495366893632) (lf 15503794371) (lf 15503794371)) (node (lf 7047258181) (lf 1130534358420930582) (lf 7047258181) (lf 7047258181))) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 1116987273641803820) (lf 7449468967) (lf 7449468967)) (node (lf 5167996941) (lf 981896877409255500) (lf 5167996941) (lf 5167996941)) (node (lf 13503516619794991923246) (lf 1130517866820010022) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 50031738707987) (lf 1138746) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015777091751) (lf 12080627764) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569923) (lf 9150612001129799385178) (lf 14698569923) (lf 14698569923)) (node (lf 2105533) (lf 1130531063375659082) (lf 2105533) (lf 2105533))) (node (node (lf 12953329809) (lf 7379508363183486566428) (lf 12953329809) (lf 12953329809)) (node (lf 864796144030826654) (lf 954868679756480570) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832853197) (lf 1130534357481406472) (lf 14832853197) (lf 14832853197)) (node (lf 3178785) (lf 7453232280287582666764) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 286725) (lf 3178789) (lf 882806691430170636) (lf 286725)) (node (lf 2617548835) (lf 8412526031313100505116) (lf 2617548835) (lf 2617548835)) (node (lf 175926223028256) (lf 1035933474257109050) (lf 175926223028256) (lf 175926223028256)) (node (lf 14832804045) (lf 1130491476795719692) (lf 14832804045) (lf 14832804045))) (node (node (lf 42334217805837) (lf 3424597) (lf 7231979452087373643814) (lf 42334217805837)) (node (lf 15637815461) (lf 8486529180390187106332) (lf 15637815461) (lf 15637815461)) (node (lf 15503909059) (lf 8043735284817523802176) (lf 15503909059) (lf 15503909059)) (node (lf 128108474425541) (lf 1130500273828397082) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 46732801187861) (lf 85765799510027) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 819754092120686644) (lf 16040468655) (lf 16040468655)) (node (lf 114912724082829) (lf 1008918475173527628) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040706222) (lf 1130534359494672422) (lf 16040706222) (lf 16040706222))) (node (node (lf 120407194837147) (lf 1116998268757737479) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642841255) (lf 981884780365168694) (lf 105015642841255) (lf 105015642841255)) (node (lf 186922681647124) (lf 119855224012890) (lf 186922681647124) (lf 186922681647124)) (node (lf 69826438225983) (lf 1103512764549021776) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1335443) (lf 3211569) (lf 1044936278552674324) (lf 1335443)) (node (lf 55528894275619) (lf 864776894657544220) (lf 55528894275619) (lf 55528894275619)) (node (lf 9445602263833815416992) (lf 112158642372666) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 12913288357382577635406) (lf 1103512759985618956) (lf 12913288357382577635406) (lf 12913288357382577635406))) (node (node (lf 7527046286980775231620) (lf 3318163) (lf 882809992917844030) (lf 7527046286980775231620)) (node (lf 58827831877675) (lf 810742498040643628) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027399365) (lf 123158187999296) (lf 14027399365) (lf 14027399365)) (node (lf 15504007335) (lf 1130496975696117792) (lf 15504007335) (lf 15504007335))) (node (node (lf 14295670933) (lf 94567328989228) (lf 14295670933) (lf 14295670933)) (node (lf 12953460911) (lf 12080070708) (lf 12953460911) (lf 12953460911)) (node (lf 6375989323) (lf 981901275455766612) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 138001058758704) (lf 2023603) (lf 2023603))) (node (node (lf 1279039888305586188) (lf 117654858416139) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1515703) (lf 9150449851752004452406) (lf 1515703) (lf 1515703)) (node (lf 1827031) (lf 1117018059967381604) (lf 1827031) (lf 1827031)) (node (lf 3293443) (lf 5903651732698609958920) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3473723) (lf 999900282681540634) (lf 10000343173)) (node (lf 15369281669) (lf 864776897476165660) (lf 15369281669) (lf 15369281669)) (node (lf 46734143692867) (lf 14630469690) (lf 46734143692867) (lf 46734143692867)) (node (lf 15101321437) (lf 1103489670777962516) (lf 15101321437) (lf 15101321437))) (node (node (lf 927837191354318986) (lf 3457387) (lf 1071984267011932264) (lf 927837191354318986)) (node (lf 3020251173) (lf 8412580083304722071596) (lf 3020251173) (lf 3020251173)) (node (lf 15638012041) (lf 112163608428616) (lf 15638012041) (lf 15638012041)) (node (lf 15638257865) (lf 1130494776941264932) (lf 15638257865) (lf 15638257865))) (node (node (lf 14429905047) (lf 1026919680415924276) (lf 14429905047) (lf 14429905047)) (node (lf 12148170899) (lf 109963242962996) (lf 12148170899) (lf 12148170899)) (node (lf 12396644407632502292552) (lf 8265123247394833252438) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8121147447) (lf 134703731900490) (lf 8121147447) (lf 8121147447))) (node (node (lf 8117414157133615890572) (lf 125352782102535) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1414164371814563866) (lf 8265105215404137693238) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 2040023) (lf 1103464381204840456) (lf 2040023) (lf 2040023)) (node (lf 3260685) (lf 882806691161735176) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1188989884648439812) (lf 3375433) (lf 909828290805055524) (lf 1188989884648439812)) (node (lf 15503581351) (lf 8486457122796149047324) (lf 15503581351) (lf 15503581351)) (node (lf 125907571875973) (lf 136347495776314) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181492323) (lf 1130500273559961622) (lf 7181492323) (lf 7181492323))) (node (node (lf 5570256915) (lf 3449251) (lf 5570256915) (lf 5570256915)) (node (lf 846771849111306380) (lf 9150566939844758159404) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8043708269824413548682) (lf 136352864600136) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 876621) (lf 1130534359360454692) (lf 876621) (lf 876621))) (node (node (lf 1220745) (lf 112159514787898) (lf 1220745) (lf 1220745)) (node (lf 9002857885867424645268) (lf 123157382692916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728595) (lf 14362165334) (lf 1728595) (lf 1728595)) (node (lf 206716307161192) (lf 1130534361105285182) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1297089473536073756) (lf 7084324429206577840156) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 69823216705583) (lf 9150611981338590085174) (lf 69823216705583) (lf 69823216705583)) (node (lf 121510733373595) (lf 1103486371437723656) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277079) (lf 7231790286609372577804) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286731) (lf 3309861) (lf 1044936278015803404) (lf 286731)) (node (lf 3422871587) (lf 810733703289798684) (lf 3422871587) (lf 3422871587)) (node (lf 106115691389105) (lf 105561572507706) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690034775) (lf 1130494775330652172) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 9887797121271134789642) (lf 3359063) (lf 8560081977201117233194) (lf 9887797121271134789642)) (node (lf 12416589961) (lf 1026906485403975708) (lf 12416589961) (lf 12416589961)) (node (lf 126458200129730) (lf 116561118134336) (lf 126458200129730) (lf 126458200129730)) (node (lf 9003056068993060733092) (lf 1103489671180615706) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10182981059645553156114) (lf 1026906486276390940) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12819226791) (lf 8043600170231632674868) (lf 12819226791) (lf 12819226791)) (node (lf 114912724033677) (lf 126457528238156) (lf 114912724033677) (lf 114912724033677)) (node (lf 974899) (lf 138001058709546) (lf 974899) (lf 974899))) (node (node (lf 8043492070650799079562) (lf 13422911560) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7010591510958326464662) (lf 100062672142390) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295916741) (lf 1026943867457142880) (lf 14295916741) (lf 14295916741)) (node (lf 17249018081) (lf 1103512765488545886) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1089541) (lf 3375413) (lf 828747003898052630) (lf 1089541)) (node (lf 10773348923200854310916) (lf 1026906483658801180) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6644342851) (lf 116555346772026) (lf 6644342851) (lf 6644342851)) (node (lf 122610245099679) (lf 1130488178797658132) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 647215) (lf 3440993) (lf 1071961177267748926) (lf 647215)) (node (lf 90068884532267570048622602) (lf 819749697295401004) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1712329) (lf 9150611986836148224064) (lf 1712329) (lf 1712329)) (node (lf 9076870068535266394278) (lf 138001058627616) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 117110136283269) (lf 94566456066055) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953460881) (lf 7822284277342989189172) (lf 12953460881) (lf 12953460881)) (node (lf 1712335) (lf 1008922873220038740) (lf 1712335) (lf 1712335)) (node (lf 1859795) (lf 1130514568956166192) (lf 1859795) (lf 1859795))) (node (node (lf 86322065875085) (lf 119856096428122) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526453) (lf 109963377180726) (lf 12953526453) (lf 12953526453)) (node (lf 1761431) (lf 15435907174) (lf 1761431) (lf 1761431)) (node (lf 3514795) (lf 828747002958528520) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 3277119) (lf 828755800662294560) (lf 11074117765)) (node (lf 125906229436549) (lf 7527172387765978988572) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042086981) (lf 15033172026) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025113761) (lf 1130525562193559572) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 14026940557) (lf 3285391) (lf 8191291228506517274698) (lf 14026940557)) (node (lf 3020201997) (lf 109962706092076) (lf 3020201997) (lf 3020201997)) (node (lf 50032947060803) (lf 9150539933640156676168) (lf 50032947060803) (lf 50032947060803)) (node (lf 1117020816129425608) (lf 134702523777060) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10134659209) (lf 98964502642695) (lf 10134659209) (lf 10134659209)) (node (lf 1482805) (lf 112162266251316) (lf 1482805) (lf 1482805)) (node (lf 1513262256791060552) (lf 9150566962934502342742) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7986798679) (lf 134705074077790) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966595743) (lf 868359) (lf 14966595743) (lf 14966595743)) (node (lf 12953559197) (lf 963870384271835190) (lf 12953559197) (lf 12953559197)) (node (lf 2040021) (lf 1103469878763061256) (lf 2040021) (lf 2040021)) (node (lf 3211535) (lf 1071957875511640072) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13490069641) (lf 3195211) (lf 1071957877390688292) (lf 13490069641)) (node (lf 11879637157) (lf 117658213859356) (lf 11879637157) (lf 11879637157)) (node (lf 125908377182341) (lf 136347898544186) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 1103489670912180246) (lf 15369789635) (lf 15369789635))) (node (node (lf 14161191059) (lf 3187075) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 123156845821996) (lf 3288719399) (lf 3288719399)) (node (lf 981897982089117834) (lf 9150539935839179931724) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 630829) (lf 134702523793446) (lf 630829) (lf 630829))) (node (node (lf 1515681) (lf 119852807700491) (lf 1515681) (lf 1515681)) (node (lf 34638307581975) (lf 125356405981236) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839151171) (lf 1117010363788755030) (lf 5839151171) (lf 5839151171)) (node (lf 9445854497302812360888) (lf 1103509465208782916) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12953329823) (lf 8486276978811053899804) (lf 12953329823) (lf 12953329823)) (node (lf 11732696719070832541742) (lf 1035927978309894198) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 9224371956933029675210) (lf 1130514566271811592) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195163) (lf 8559955859918876213260) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 828747003763834900) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 7822239228152575868956) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744801) (lf 963882476215304250) (lf 141300197744801) (lf 141300197744801)) (node (lf 69825498701911) (lf 1130507969470382092) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 95118293049477) (lf 3359067) (lf 7674701312056231444522) (lf 95118293049477)) (node (lf 828759099600830600) (lf 85770363551772) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729796874309) (lf 117660629778496) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616103) (lf 1103503964831989786) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 99516339626131) (lf 954857684640038919) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 9150404814656219037748) (lf 1450033) (lf 1450033)) (node (lf 936861435992506508) (lf 112158642618444) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023669) (lf 1103496269324222506) (lf 2023669) (lf 2023669))) (node (node (lf 1286173) (lf 13690830859) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651826838) (lf 7527136373262611120182) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 126458870415456) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162371) (lf 5460866824533992112136) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3522869) (lf 1044936278686892054) (lf 4630585349)) (node (lf 15369281699) (lf 85770363158556) (lf 15369281699) (lf 15369281699)) (node (lf 14161584323) (lf 981902372551442490) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708908190) (lf 1130494775867523092) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1433745) (lf 3457381) (lf 1044942878038360132) (lf 1433745)) (node (lf 95669055742090) (lf 954857684640153644) (lf 95669055742090) (lf 95669055742090)) (node (lf 1646729) (lf 12885770304) (lf 1646729) (lf 1646729)) (node (lf 66527500755017) (lf 1130514567882424352) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1252047976952643590) (lf 954862082686615563) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 3959857203) (lf 8412580087702768582708) (lf 3959857203) (lf 3959857203)) (node (lf 14966972619) (lf 1026937271729553492) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 1130525564072607792) (lf 2040053) (lf 2040053))) (node (node (lf 103914654638221) (lf 1026943869671735392) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581241) (lf 8412634131997808754742) (lf 1581241) (lf 1581241)) (node (lf 14430150857) (lf 16643981418) (lf 14430150857) (lf 14430150857)) (node (lf 3211529) (lf 6272613635771236352008) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3408193) (lf 936849888300892192) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 7896125283639350624284) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 112713432342723) (lf 125351439925306) (lf 112713432342723) (lf 112713432342723)) (node (lf 17248821457) (lf 1130488178931875862) (lf 17248821457) (lf 17248821457))) (node (node (lf 11879587985) (lf 3359091) (lf 11879587985) (lf 11879587985)) (node (lf 95119232770189) (lf 918828890439909420) (lf 95119232770189) (lf 95119232770189)) (node (lf 58829979607107) (lf 123158724870216) (lf 58829979607107) (lf 58829979607107)) (node (lf 7181459499) (lf 1103489671851704356) (lf 7181459499) (lf 7181459499))) (node (node (lf 12416458903) (lf 981884783653765174) (lf 12416458903) (lf 12416458903)) (node (lf 1387137825643986964) (lf 8265096207105371308084) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 114912724066449) (lf 9150593984532266614870) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712130775) (lf 138004682702958) (lf 16712130775) (lf 16712130775))) (node (node (lf 12819095703) (lf 136347495776267) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 119858981978166) (lf 1564735) (lf 1564735)) (node (lf 1117015867253227720) (lf 1103473177297993736) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3326223) (lf 5682263784414951669772) (lf 3326223) (lf 3326223)))) (node (node (node (lf 221195) (lf 3342667) (lf 828759099599880230) (lf 221195)) (node (lf 12416589991) (lf 119857237147676) (lf 12416589991) (lf 12416589991)) (node (lf 8412670170696942895236) (lf 109964048269376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 1130525562327777302) (lf 1876069) (lf 1876069))) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (node (lf 4228243499) (lf 1026915281496997932) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921869) (lf 9150548943038434689100) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076833871) (lf 1103489671985922086) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 32437539397651) (lf 9329000506) (lf 32437539397651) (lf 32437539397651)) (node (lf 11437512780695877238806) (lf 12080463924) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698602707) (lf 9150593986731289870426) (lf 14698602707) (lf 14698602707)) (node (lf 2056381) (lf 1103503968053215306) (lf 2056381) (lf 2056381))) (node (node (lf 15100813469) (lf 6715425576528734748700) (lf 15100813469) (lf 15100813469)) (node (lf 105565935550638) (lf 136351656640566) (lf 105565935550638) (lf 105565935550638)) (node (lf 9224371956382669815962) (lf 1130525561388253192) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391773) (lf 828752500785184780) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 828759098391920660) (lf 1597573)) (node (lf 12013887651) (lf 819740901202378780) (lf 12013887651) (lf 12013887651)) (node (lf 9445602264933595545776) (lf 1035940071326974010) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 69825364451407) (lf 1130517865075179532) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 6346382602072256233604) (lf 3539291) (lf 909828291610361904) (lf 6346382602072256233604)) (node (lf 1044936280432230536) (lf 7527082324569524437036) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1477237857751474244) (lf 9150566950839874437184) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 16040927463) (lf 1130534358689366042) (lf 16040927463) (lf 16040927463))) (node (node (lf 12147990677) (lf 1008900883859898412) (lf 12147990677) (lf 12147990677)) (node (lf 167129056133164) (lf 954862082686664756) (lf 167129056133164) (lf 167129056133164)) (node (lf 1695823) (lf 117661971955796) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 1103509463463952426) (lf 2007219) (lf 2007219))) (node (node (lf 18143888187405) (lf 14227767307) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416639157) (lf 8412580088802280210486) (lf 12416639157) (lf 12416639157)) (node (lf 1540295949585891350) (lf 15033417824) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3227907) (lf 7674512142180183867400) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483200005) (lf 3522871) (lf 828753601236353050) (lf 2483200005)) (node (lf 11611185285) (lf 8043645193033766928412) (lf 11611185285) (lf 11611185285)) (node (lf 1859779) (lf 14362001466) (lf 1859779) (lf 1859779)) (node (lf 53332689952801) (lf 134702523645972) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1695883) (lf 3457383) (lf 999913478834339920) (lf 1695883)) (node (lf 26941055131685) (lf 94566456180780) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490495625) (lf 12885934144) (lf 13490495625) (lf 13490495625)) (node (lf 136904835916005) (lf 1130525562998865952) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12282159251) (lf 981883684142137396) (lf 12282159251) (lf 12282159251)) (node (lf 3959840803) (lf 9150449850652492824628) (lf 3959840803) (lf 3959840803)) (node (lf 16040845519) (lf 116556689129556) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 1130534360165761072) (lf 2023543) (lf 2023543))) (node (node (lf 8117288054694580748428) (lf 1117015860944044043) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 34638576115755) (lf 8265096208204882935862) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711950551) (lf 1103458883646619656) (lf 16711950551) (lf 16711950551)) (node (lf 3326217) (lf 828752500516749320) (lf 3326217) (lf 3326217)))) (node (node (node (lf 319495) (lf 3547567) (lf 828759099465662500) (lf 319495)) (node (lf 88859811120685952352403462) (lf 9150503880653881835548) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182403) (lf 126450951569466) (lf 125908377182403) (lf 125908377182403)) (node (lf 9445746397716005126304) (lf 1103473178237517846) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 103915460010125) (lf 954857687458938924) (lf 103915460010125) (lf 103915460010125)) (node (lf 99740291233317385788735498) (lf 9150611991234194735176) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076604459) (lf 1103503965503078436) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1515671) (lf 105557411708939) (lf 1515671) (lf 1515671)) (node (lf 9002857885867424759972) (lf 8412697181293080428596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 941365585509941392) (lf 9150611998930776129622) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577650871) (lf 1130517868430622782) (lf 16577650871) (lf 16577650871))) (node (node (lf 1318945) (lf 16643981323) (lf 1318945) (lf 1318945)) (node (lf 35738356211759) (lf 9150593966940080570422) (lf 35738356211759) (lf 35738356211759)) (node (lf 1558297154224275530) (lf 1103478674856214536) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277077) (lf 6272559594774731063308) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1269899) (lf 3260753) (lf 936849888703545382) (lf 1269899)) (node (lf 15637880999) (lf 1008892085552283676) (lf 15637880999) (lf 15637880999)) (node (lf 15503843529) (lf 8486421113790339317824) (lf 15503843529) (lf 15503843529)) (node (lf 7047258149) (lf 1130491477735243802) (lf 7047258149) (lf 7047258149))) (node (node (lf 29139004465171) (lf 3539327) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449600047) (lf 94566456573996) (lf 7449600047) (lf 7449600047)) (node (lf 5436448837) (lf 8412724216084984234060) (lf 5436448837) (lf 5436448837)) (node (lf 13503584176538449985582) (lf 1103503965637296166) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10404224881745549475850) (lf 136348770959418) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 105015777091735) (lf 1116991672091082804) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569875) (lf 1026940570264436826) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 1103512764146368586) (lf 2007261) (lf 2007261))) (node (node (lf 15101075617) (lf 7527082315773431414812) (lf 15101075617) (lf 15101075617)) (node (lf 105015575691422) (lf 963875879145439290) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832853149) (lf 1103463281961631756) (lf 14832853149) (lf 14832853149)) (node (lf 3211553) (lf 828755799320117260) (lf 3211553) (lf 3211553)))))))
set_option maxRecDepth 524288 in
private def p41843 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c55fc7e1123723bc3da49198ffe13b647887da87f313b448c8abf07ee0fe43b884ed15d2246455f83fb061e0fdc8e48f230e5a1c841eb8e7d072a476c1d4874b15ce1e2c87390e292331dc448d891923923c8c05a81db03ae074c0e68f911cfa3a7c07291b123492afe20091c91e461dc42768ab915c60aa448d891900f2477c05b80c5060a470479f490189e21362276d1c91e4601e4480892f12622afc57f82a923a613b420091bd016e03141828f3f236a3b0c582c4111ead13b61fb83f923923c8c48091d307f60c3c1fb8aff157e13b4579872d0e4239f41ca91db07520e742b68b0515561d14871833721da238447b88d6a37b47247918901237a47362078f56a37b10048e48f23157e2bfc154892f00f23cfc8e681db2379473620091c91e462afc57f82a9125e01e479f91b71f1224c43bb877307fe0e8421380d9239714bc06351c98102472a480d1cd080247748e9877100f2479c7c88901016e02f406282eb061e0c147838f3f00be478a480c07908020ffc1b4838d1e0e017c10682f504ae204440a87990f4220943e891c9065e104c48091ed818e147c05849019d861ddc3ba807d00fe38a40e18e9f033624028f3c079239a10048ee91d3234e479c1ff8369071a3c1c02f820d05ea47ae8e78256a3d31f4405851e7a34e0bac18783051e0e3cfc8f2c05f2375478628384eaa39b47348eed1d30ee239f48ee8f9123c20fec062830b0c763c8c2cc91dba3b6466e06f80e5233547868ee8f911cfa01748e987710802478405b80bd018a0bac182830b1e7e3c8c03c91e3a36a46dc76191011f1147868e991dea3bb39f402e91d30ee2469c30e91d500f6177474f807f032a472c06f8f2323b610048ee91df87fe0e847ab51dd85d60c148dd8f3ea3b701741fb83fb06d20bac187813d1e0e47663f4820d04ae475e3d48818a3ab1dc48d251d38ee2076c0e98f911d3e47462ee91a4a39f206405887a90fa947361fc83f6a38b1dc48e251cb86160ada8e4c31b1e7d471e03f91c4a387083412b51b387f239f2276c4ed07ee468c8d980bd01820314175830f060a0c2c7838f3f1e46017c03c91c2a38b03c40ca51c388021dc48e0d1b51d8646fe8db8f89220246f67c891a723770c6c0588825237323bc3e651b78ee20c6c41287990f9a02c429091a4a36b1dc418d882510561e643d287cd100602c48d38f910c6e18f40f381972356064474f51b389da468c1fb87770ee61dc4394871907fe02ec06181db03ae074c0e682b71f2239f474f8f2300ba03948d88f8109de10d4345869105160a1c21351b19d3e3b0c8d591a700ee1dc42ee8ae315720aa40c087ef235f1e748d6c7cf016146ae0cb81990336395471491a9809a027a8d3c7710a4e46968998f80a34702d48cfc0b707fd13b627687730e421c6436483a90edd13b6276919f1601468621383faa33f0f5c35890eb16054676873876489db1ca438c868b160246743b88acf12562bec572846308b213b4569519d9f2a1adc57c87290e4209a4357519ba3323a7a276c4ed09a23e028ccc771232f01fc0ca50eb8e8243aa8cac37d1ead0fe61bf8f5687ef0fe406083f6a3270c4c385883f81860fea3d8c7b1107d46461aa9153a2a6210210ec21b043a1cd20fcc3cf0c1607e28c7c587231b222c3b487af8f5e23aa8c5c7b322b146263a091790f671ecc47a5187878a1c4c2f05185828e0e528c1c0930a394606222851ca2ff1d0c35b8764a2fb05ec0d0517b91160cdc3d7883506a945e63a0878ca29b4534420517786aa45d6471883191e620c28b9c8e30ed145b639e916c8f5b23943d6885908091ece3d988e10ed145c62b48586a2df1d3c2cd516d86860d828b5c0fd06a945a647a87b3105e0d528b3c71306a945963a08768a2c7085c016516183c2190a8afc7b310a945764438586a2b715ac2f051598e9a1e3241cc8f71071455e0f08406906720cc20387ad10b1455647a915391ee20ba8a8c33506a9236e46d8714910f239c443514f9106225e47b8896a29b23dc470514b8f5a20f41ba51498b36220c447c8f7111d451e473883283f307e404981c2a28b0f3c3c242b386160aca8a1c3090569450630384690a2944fe3b2913d8c82159647288e7115d156e2ad80b90ac944ee39c868aa2731d341f08372a26f15a42c2513588761972899c0830a6a10ec27751318e7a0eb41e5835ea25f0c7c896c81111de2092895c53b03b216cc3195129879a1e12893c48d0eb6122a892c8cf0fcd448e34e86a10e69448605f802c842f085410b8734a23f14d4245511d8a7e031a88dc6030a3144660e78632a22f14842a548a191de228288ac6030a39444e32791118a62158a887c0c1040544364778878a2170c1c384465d810614d427346558cba19543c251099bde17746fb51078e7a091434951058a5e129c31ac433091918c631a80c30c61440e29790faa203073c32785310c6d43fe29784b3091943f629784b3091543ee2598562a1f3093c11d802ca1ef182c1ea8784a1eb086415948b591e622d2879c6030f0943c63998725074e09a41ca50ef8d564362876c6650e2943ae3b390e98f16439e47090e591ee23d2871c7450ed143863a38768a1bf15cc2ba802ca1bb4374374824516ed437612082451551436e19e83d90785436610c830904d9435e30790d58ada177a869c545093d) (q (ReplayFast.packedGroup 6 0x4d2915d1331d2548a603180050269489e36f8f48a44b022418d92238f8648864788826a3f7020c29680c69c672e4455882a717e11a2e7198271061e01f48f681630eee1dcc34581db03ae074c0e6842707ee0da473591fb1e4d487e90c80b0a3f71cac8fd5213a42602c290ec8df0fc9486e65f8cb70dea32ca90cc7e5242f237c3e851fb80ba0bcc74591fb01ca484e3e99195a24a04d2345c30f232a38cc03e91ed02c61ddc3b983fb07fe031c2008427071a480434582bd24251ea63d4882ca42b0bcc3b8831b23762094005805d0f32398c40e9133055a483e36f8e708e5701dc03c8e848d170844027807d0eee1cb439587290e32028c906836101f60944890827508ba1a2a719c30f00fa47b40b187770ee638cc1fd83ff08020df41c69195084e031c900920f24273c3c7358f271d160be403b851f00ba46ea908c52f1e99483e793920ba4163b42906c07d036a46a2905c2bf1e1d47de47787e09c671ddc187807d23da0b840b180b503b6075c0e981cd23de01e417c91f71cba3a047508ee10a56474c03e81970332027c0268e32a3ef058c187807d23da47bc17c807903ae076c8fb8e671e6e14ac904920b1bc1474e02e91d2a41709f4793520980ba481e01a920580c647fe05891b9a3721ed28fbc163061e01f48f691ef04120be403c81d703b61dc415f91f706fa0fdc200831b104a44cc3cc881d055a1b7c738805d07f147de17c807923ee20943cc87cd23f739ac7a8805d0a5602c28fbc2f9063d47be0e981d703b63c2c7428e631e3a0bcc03b805d0a5602c43e68799104a3c3c179837d239b0fdc20083208fe7233c3f951958eee1dcc05a80cb23410fe617c80791e5e3b647bc82bf0a5646ea0b1c77707f247dc03e8163232a0c3c8e682e123db086415d51cda32a46947ab51bf841201e428785071ee63e04021842b002d4696207919b86fa0fda8cac1631dce3c1c103805f23ee01f48f783f9232a3cfc18282d51e4601e417a919b07fe0da412b881511be1f448f6519b87f247dc16a8f2305ea01e402f81db1f22469c05887d10f4220548e18369239a0fda8cac1631dce3c1c10391f700fa0fe415e8777062e0b8418582bb004e46d474f807702ee0c2c8fb807d23de147c8d380c703b63e420bbc2ef00be02c48dd87d108021e841fb881506d2095a0b1d1f707f20af416b82db1e463cfc03c82ed02c6076c0eb8f911cfa469c02e80b10fa21e8440a81771e0e46ec8e18b0588020da41fb417782c647dc1fc82d71e4601e416d8f3f05da076c7c891a703ae39f402e80b10f9a1e6441282bd063610048ca83f682c747dc1fc82db1e7e0b5c79182ed00f20af43bb877302c60c3c1ff83fb06fa0e3420084271cfa01743d24163a3ee0fe416d8f3f23fe37f416b8f231e0e083402f8163032e476c74f804f23de01f405082ed00f20af48d283f708020c6c8db88251f121e6428785070f2e20747b98f81055600dc2158177002d246e48d88108f4b1dc48df4163a3ee2c141b491ff1bfa016c1fc82db1e7e0b5c79182ed02c61e643f0881123863c1c1c68e7d233604d20b1cb0523ee0fe416d8f3f23fe37f402d87a51d860b5c79182ed057a1cb439087b5104a018c8fd831b0066100472a83fb02c6480e1878394a40306ac8ed4b058f4a3b0c58283f6a3f7016c0a691b380c600cc72a47a58f4a47fc6fe47a5a3ee0fe416b8f2323f60c3c78382db1e7e0bb48d287a507ed46968fb83f905b63cfc16b8f23041a0bb41b491a5236547fe1448f56a25b0c6c8968256a3fb23bc40851fb83be47dc1fc82db0eee1dcc1ff83fb0742109a8fbd1f7017647ea8fbce2907f247d48f18ec300ea1ddc8fb8f2305ce47ec0ed81d703a63e4473e8e9f033601748d391c101620bd41378f06a3f70fe48fa8305239a0fea8fcc8f10fdd47de71483f923ea478c761830500ea0af43b882d105763b9c013802b007646d474f819b01121f043cc87ed23ee0fec06181db03ae13bc7c88e7d1f0203942ee8180a3ef0fe48e691f58eee0b941748081061647c28f7c3f90eee02cc05a80b707f60cb48f782e523e70ba48f8c213057547be1fc80b5016e0fec1968f3f0802468c05c80b3057a1ddc3b98771012a033c06580c909d63e242138dfd1f020df402d807b1e0e0bbc8db51e791e21f3a8f1c1cd060a104c1fd43f987f23d5a8efc7fd03c94706072805d238147760f180b123721ff28edc771237b01fc0c851aba356066c03e8e28a3630ffc182842687f3472479191b108220fe479f840f07ee0da41bf837d1cfa3c1c02e820d05ea0a0c14782571dce37f4408803521db1e643da80628823073420883fa87f3472479183f9057e3b9c1608e29009e01f417691b10ee23b0c1448dfd237a065c04f80b5234606441b4837f06fa3a7c73e8f0701ca083487651bd80b60bb403c91bd03b6075c0e98f911cfa3a7c8d391d381ca02c48e0c7cd0f9e1f443cc879d0f421ff43f787e503ca06043078136a37b0bb41fd87a588021e928dac1d3233146c61fc91c91e4602dc05e82eb060a3cfc15f82c11dce38a4027809f032e46c41fb840108223b0c3d2c1e310061e944158320a363472479183f9060a3cfc15f8ee7061e3c1c10682eb06d20dfc73e82891bfa469602f825710221e643da90ed000a018a876c05f026a2ba612b8ae78fce233c40b4ae3826a) (ReplayFast.packedGroup 6 0x74c3bb87731246384c1899201252b496c213527d83a60fe43968721062e0c74189925b07fe49f41ca5293867a0f941e2520d81964832948c313251f14cc38348f591ee23d48bc528d8fb623c43db528b9d0a1b7c7495109a2123732944c53f0e0d4a1e18992858a7a1c1a941c533018d4a0617682ef1dd149fe34a8704a4fb09a4382519387ee09a48c9527b8a4e490a1bfc1d706fe0ffa93cc0c9141149de07591b4a35302d405d91a8a4eb49d493b8e010332381293bc19f033638ba93ace311cfe0674703527381861c1a938c2ad24cf02c48f3881ea4ab499c92a8e10a4df00c4031526d8ee244cc78a526b91be2052934c1351cc5499e16482c11d914996400926391be1ee2918c05f24a501ce039807700f23a0c77481d3246149863b885292485497e02e80b1243204f2928c0df01ca494218ec77122661e8418e8f48a4bb23dc420525b87f60e841ff5251a36a3a0a927c0c307fd47163b89132a3430b0c156431d82c6493c18e47a1876e46823ccd1750ecd0c7618e91c524a2017c0b1852900f6248c179925b239202c43e887a1102a1e646ee829505123c847648697040e09623ccc05f01621f443d088150f9a1e643da92091d92018c14580071e421a5c12c525ba4a2017c0b1852900f6248c1799259857a48ba18ed1c524a2058c294807b063a248c05692591cc605de040830b056e0aec15e820502ed496603d82f30dbe083492c828b1cba0afc1569221903e488418f52598e521c843578e7b24af1a5c6d751c582c602b418e91c5119a0c2c787924fa4a214a403d892305e6493a92ac2bf1c15494605692511de1494e0198062a2ef45dc3b3525182c602b4491831d1cc20174294807b05e602c43e68799104a0c8420091a1874e0fda466c72d0e420734208839507fd0c7605691a1015a1dc418e88cd248744cc77c51cd91e21f0a466c163015a233418e91cd12461dc434b913324863df415f8ed905163d22927c05f249a1e6405888250fa20c843d08401102a0fdc91bc369238548ae3b8922a863b47340eb83f902c61dc436f831d12623a646c18db90c3a16bc6b3431d82c6473436f81d7015a0c7491b89311e0148de3b89236863b058c8e681d707f21cac49182c3063949363e680b08f3b24c47c1431d841a017c36f82f3055a207440f87990f3a209440991c306d20fdc200831ca39b075c1fc872b119a058c49182f3015a1dc47748e8500be44cc4988f151e3a14a42ee80b10f9a1f3c3e887990f3a1e84412886f102a493412b8369239949363b891331e2a14a400a84df0dea362a925c0cf2347013c04f48cd83ae0fe40b1892305e602b43b89133126223348d08ee91e3a3a1478a852b00f6017c8d180b123761f4420087a107ee20541b4825ca347075c4988f1d0bba01ec02f91a3016148d691d8a08a3470af403d805f0f9e1f443ce87a10fde21bc40a825d04b20da4008801523460ffc0c084d9017a065c2788087014a38428d0c1d701020c2c15b82bb246a0ffc119837f0532075c3bb8773051a0a54170815506164682924c07900be08348f582ad1026491e478881e919b058c056892303ae2332921c07903ae24c43b891331df23de4106852b02ed485e90b8814a48307ec21348cd92620fe417992410a521b7c37e88cd0f4220549218f01248b017c8f552438ee2273c6c191eb0bba3a0a920c07912621dc489982f31df23de402f91eb0a56473a498c53b126148fe0cd80b1011648f63e688ef0f8148d6040830b056e48d48fa4a8785920c7a504c07d008a027a4f7c9ef141208a4543523b8eee1dd40aa814f038148e63bb8775008a011c0e251e18a5a47823d5c0b10f561f5a91ac07d03ae0c2c15b83ff05ae0dfc14b52338f520c7a8f7c205057547ae1068258a3c301f43b891e0a32b03948ca8816a38b1ddc3b9872d0e420e5421383f69247248c03e81630d1602b477682fd00be471406081d703a63a1c03b80b10fa21e8440a8f2723de3cec34b8259040a083415d8f0aa38b248c03e80ad1dda058c91992351e1647ac06291c50ee20fe474391331e5e1b7c4988f37246f17746c149318ee224c28f5c0ad1dda058c49192351e16083403e92330d160bf402f83ff06d247aa91ac07d0eee1dcc396872106160adc16b83fb07fe0e841ca842702aa0a5a919c07700f23a1c7859231a3320c2c90ac0270575471634582fd00be02c43e887a1102a47141b483ff1e4e0c2c785820d04b21a5c79d91ef85160a5490a51c580be095c8e182051e160c2c15d492382c61a2c0568eed05fa017c8fa8e13239201d47858923016124c62d9863a9247083403a82fd00be1dc43e787d10f3a1e8440f881504b21a5c79d91331e5e1b7c15682c51d9a0a2c793468b8ee214a48998f2e87f301fc8e24201874e0e52056c16323de1a2c8fa91c9061e02b40e6841107f60ffc1c682691e4e3854200877105820fe428f85250a56248c06380d9040218dc7c149239262249c37a8922815b0c3c3bb8773015a109c1fb83fb071a076c79382f900f238541608f511cd614ac02e922f81621f343cc8825063d02b617c807923ea4724187827106fa09f41fb83ff0802076c0eb80ad242a0fe47018e0b2412370290acecd1bc2482473343f980f20b0490a40ad8ee202b4294913307f147be34591f523920c3c0b18f0f06fa47bc1ff522d8fca))) (q (ReplayFast.packedGroup 6 0xaec138828b0482031418686af0c6e315c62f8b7917ea0cdc7194c5f98ae0f945f84c578ee231a46228c67189a315c62f86130d663e3293ed2b90eee1cb43908399072609948f6827107420b845645193a5721ddc396872108022b2465d8399072609948f6919295ff0d047468aff256e32ee2008cbb24fa31a295bc7730eee457c1a08e8d15fe4aec95e4affa56e0d04396872104ca4aca564cabb15fe0f7456452b78682457c15292bf256e3a0a95fce8d25721ddc3b991ed25824afc55d8aff07ba2b241d0841ea57f1ddc95f52c19d1a1ddc95a92bf85c209c474552bd9976302295ad2b515754ade8af83410eee1dcc12992b725770edc20f52b98eee020403e82e5124d4ade1a08e8d256e31a460483e1171e0e9c74552b786823a34396872119764ace1d38390a55b017c8e1825723de3a121a0d15f0681464e13882e0a2bf0a948af92972326074c95683faa3270a948af919307ee4aae2078e8aa3270a9495682a522be4a5c396872107f6075c8c987a10729464e94b83fb03b63a640eb8e57017609bc13c919323da3a046e681631d0a1cac29582f92411457e63292ab1d1a457c1ee8db8a5573194396872107f24aac13b8399256632ec19492b595fe0f945574cbba56a0f641f28cbaa56b2fd41ee8ba2a5671ca438c92ab05060a4434683f90e5a1c8413b83991daa3d948af92b30cfe2f8a959cc65062e0cf442083c4a2bf4ab465b4841880a457c42052ad86522bea955c3f918ca1cb4390839325560ca457f92ad155d4aae3968721072631949558ba319764ab61f28f42a5571cb4390839318ca3d0c1ee83d917e949f61f08b8e997345d41a942a5854a3192589c2b11042237c40a89dba3d6248e34a870286830d044ed43bf83ae0e521a0d29703a649f492d8f26854b1cb43908341108223dc41782a5252e0efc58983f919560e5413489230e0a0c72491c7190e5209bc13d868d12464a9c1148da48fb31d2c30b878c877f1e84152ccb9077e0d0442088f710aa0a9479587d905063b5420292aa8fb30efc7a142a599720efc74683f91cda0af43ed8f11054a0d0442088f7105e0afc1608e17253a391407087d9254f0cdc1a94cb9877e0d0442088f7105e0af41b4833d162632ac3ed8f11054a32e477a92999e8609c413b8ed5057e3caa65cc36919560af43ed8f1100f20fe47368f4319720afc1628f2b1c2e0a3c6f4929903aa3d8490492a38a4e4a868e28f5ca53303341fc8e6d00fe1dc40ca80292412147c06384ef060e4a367ae85291ecd1f6e03f87da99733d0c03f82bd1daa0d4c14482831bd23cac65c8e1705823c4410982b899734a7c1fc8e6d253a39140709231251a4a82655d2971677074c1ff4b13877e3a344edc7a11d150efe95183be8fb70ae415b8027018246621dfc3bf07ae0d0442088f711c220bc15e87770e5a1c843b98b130fb60f7459d89db00fe0fe41c98ba3083e0c9c15b8f0e93b70af474292a701022fca3edc3bf07ae0af44ed87db07f23a149538bf3840a0ae259dc7190e522fcc1d083a9073a32ec65c8b3b0e821d9c1a986b1044a1a346554bf38e321ca45fa8ba325320ee41a98bf3044a08a43a0876717c61ac43464b13877e0f5c3968721067e2c4a1a0c72d0e420d041eb83bf07920cfc19e8b13866e4a9c1fc87db07ba4ab4589827125320e645d14b1387f201fc3bb87190ee21cb4390877307262e8c589842106c207240758194a55b1cb439092ad253244c41c98b12a55b1ddc38c872d16762e8c1ce835ea54f0af43b88e8501020ae415b802b04320314175830d09de3a0c74f8e9300be095c03d8529239d4a6e3ea80b0877f0a941df92a71b720f749568e8b253609c41418dcd1d063a1c02d91c310224ac6477882506414abe24d803700cd4ab674082bf1d0e3a2c955c7190e520a443468cab17462f8c114929899570e841ce8b3b045232aa953c3bf07ca0f6465d83b71d150efe1df92a387ca36e2719c22507720eb46dd8b7906a620dc42f88ed21c10efe1fc83bf07ae1cb439087db07ba4a8c1128e3304e20e645d1929907722fcc1a98741254938ce1fc82bd0e5a1c8471952a387f20af43968721254638ce1c98e32a5471cb4951839d22622e8a951c3f90fb61ddc38c87290ee64a8c5898ba307722fcc3a092a7057e08a41628be30d1a0a442118e132553072490052a786a64a9641b885f11da1da2951c7190e5a1ca43908399074209fc34686ed19551f6e38c872d0e521c845fa8393073209c413f868d0dda36a21a0c3c5078e0d0419e8337054a1f663ed87d912463734745929b851e0a2474382bf1d011f6615e8e8d1bd24a6c70b83f91cda4a74722805d026a1f843f388ef119e1f6440b92a1238600fc77a82731da94a6e16282c11daa0a1479547dba5361f6c74643f983a20fe23edd29f00b60af403187b50f6e23bc47888110fb6470c77a92a11c2e0b141608ed504de3caa950c07f0ee24a74722810b032e06440c980b50036027a94ec07f0ee24a7294fc07f0ee200c40198e171c8a4a7607581af03254a6e02d8079252e248c94d83fb03ae076c72b8e99026a1f9c46787d3016248ae293922aa5373a2c94cc3a1075a2c4a491d2970eee1dd43b8807f03a649dc0c8927d24b60fec4918085038e478c793529786260c1418e4923a4ee1ddc38c872d1246103c1b08b769247) (q (ReplayFast.packedGroup 6 0xbdc90f533f80b6481299ec2f705da3caa99dc1d30186030402d90ed01620bdc17c8826a1db016c876495fa5c24c7c98e81c903aa074c02d8f611d7e3c7403c82f7267602c43e687d111de237c3fe87e512be100c7a882771e6d4cee0ea877126694ce63838f90a63f4c7405481d503a61dc498f8f011ec24b8478e8f5100f20bdc1388ee124124cd699a9337a2663de299ac0c3018214a49828f90a6671b7c7bc531f815207240e980c3018202ec02d8771263e3bd4752927b265e4cc477487db05760af4013802b032613bc0cb8ef900f64ccc47887c30112383c9768eed08060bc48dd53338f9e1ffc05883df03c54cc6054932f24f6074c77a805b00f20bdc902532f806200cc707929d1c6d4abe02d92aea4f71dc493d531f8186030498f932d8a561c1c8d3532b85fe3c8a990c40306414c7e3b89321263e4ca413891331e914ca63b891331db14c7e0e9932125424b8498f926ca64f44cc7ae531f80f24c7c98e5321a5c24c740ba819103a601ec99086df1e220bfc787827126474824764532186d24c8499186ab264b3b9c1388f56a647030c060826d0e160844773532180f64b8498e81d3018603049828f671e464c7e17b9208a63b02a40ba819107f239849708e63238a39c436f8e7d261b030c06093058d561c2a4a9c63f0a9902a60ea81d307f2030402d80a9261a39b473b82fb2602254c98280b10fa2237c40a91ef818202ec8e1825723de398a4a9c3f903a64c3473682fb03923964054872d0e42094c1cc81750322016c3bb87730846399c201895323e94c6e17d8ae2a62f030405d91c304ae47bc7534ae380b648a4453881904ae00440038ae2a61b02a40ea80c10176016c98682fb262e48a445388192386095c8f78f1ca453016c3de87e924514c5e98682fb0152030c060805b262e233c3e9881704ae0974007869501621c2c98cc52b234d4c5e98680a907f2074c396872104a60e6498b930f26322fe290bd21704b94c660e480c301821e1c98a531790061f9c98680a907f2074c396872104a60e640e480c301821dc45ec93130f0e257c98ac7071d854c3605483f903a61cb43908253073207240ea80bb00b61dc494f8eb31ec2018c3da87b90f7623bc46f88cf0fc22004987813502762f6406f861726194c4e3b88bd907ba2e1a988d1331d6d4c3e40187e70176016c3b881350276037c307930d8326065c0f2530b81620fb43e99307919e213a981cea705a23a824afc0bb00b61dc409a81e301be4c0a054c0a902ea06440e481d307f2016c3bb87731cb239b417d930708464bf420191f512be0f944c451f587f2072472c81d31cda100c0ea8e77260203048dd82bd0fb6398c15391f5181d4c263838e7ca60f0fe49838e030062075473b930103a639b417d805b01824c1490250eda1da1f32983c3f903aa39dc98081d31cda0bec02d80c1260a02c43e688ef0f6a4a749298e2ca60b01e403a8e6325da380a980c7710a4e44cc73840a983a6030405d805b0ee20dbc94f80630f6a1edc47788f10f9a1f0c98080a905de0bd47958f110fb64bb415d82bd1c2e009c0449303832e064a980c1d303aa3d8402d877122663d7403d92ff8a4e02c297ecf2b06de399a97dc0e500f20f041b7817f25aa4be690e87f0a5ef32ec60451e7802e02c48f3879a9047229c41152f583ae0e42979cecd1e1602048f852f1a5e23a7a168c21305a14bc61e08f2290c7237c43152ef86023ba2976c07d05aa0ada975c51f24c23c1c974c3070e0d4b9e91e80b0a21b02c42a6910d0f994b9607180e11d060fe473052e39e160f0479552e181024ad296fd2b7081138560cb819b23463852168c08105a20ae296ed26503c54b6e5f683e51b654b6602d808900ca4b5e93187c4a5ab039409a52d38ada183c2f052d18c1e3652967c1d3259b0c141fd5193a32602c2965c3dd08094b2618082baa58f0fe4396872102e649dc1c952c591e6210a961c05b03c604d4960d21d10014afe44088530f954ae645387c8a34701f406682db23454ade47288588f571eac44052b584320c2415d527d914e1e9a8fac3f9018607543838e770f0e39f28f6c0b1237346e40325193919e1f4a0a8c7770ee605440a684208f5f1ebc445515f8aca190a719c40f07ed319e3a0876698bf23e444cc8f31131315e258855e91cb239c4724b799d1a0fe47364affa3c647d2442c3f91d15207644a88b311f90d064798884854b0cdc1aa41918ee20a948af834125722bfc1fc8b791e5639b402e81910182030c0ea8f61103a3c4415d91ed00563bd427782ef1eba01ec293922e903b2074413c7071ecd20762958c5e83230fe45bc8e6d103a017479592b90eee1dd43b881950322009c01480eb038e315c7888827250a3d9c62f851f0a5213bc7ae4c5f85da01e491748279e563c4417692b90ee203142778f5d104e0c4477a89232491209e7958f1105da01e44138f6698af0fe4736805d0ee21f6c15d809d018a0bac18684eb1ece3d7403d88278a5248ba40ed2b916f23cac3b881c9032a0644900802701d6065c70b8e4500ea00e404487c30f8223c44778827103a315c15d82eb063d315e70b80751e563c4417682ad041a082477a8ed504e23d0a5fac2bb1e212de61fc92b90eee1dc439487210ee6464c93e92b5257a107c21183b9075a07240ca81912402009c0fd82e505d2) (ReplayFast.packedGroup 6 0x1be499c52438186030434a86f50e163e42916c07705f6030405d805b078205ec78e82bb056e4bb410282bd1c46095c018808925722062719c36f05f638ca8e0c2bd055538ce0e7807700b61dc48998eb709aa385605887d111be205498b4b9b9d32073c73f4b89895e158a3d0cb950c2607c45c4407380d204cc05480c10ee21cb43908e831d4a23340e783991dea3c0403987970bba490a3cbc77126260f641f08c4a80e7030406180731c290d763b88b9b19420f94600407380d23a940e78f01018204cc4668ef501523a0c3c380731dd20f040f78c0e80e701a475281cf1e02030409988cd1dea1e1c17f927b01523a0c03b80c30176016c3b882bb056e00ac15e84ef1df217746508ef1083246ec776406980d20d743cb87a100e60da47198ef080e71e84034835d0f2e076c780927b24a201cc0548e830186030402d92d525861f9c0cd88cf1c1e1f4c97680b11dd20be470ac7071e0d1e861ae80c301821c1c18e47978ee648b41b483f70eee077c3cb87a1084d1e5e916836903b602a4061805b1c663a2c7a8807701ca38547688035040e257c3da87b911de237c3cb87e11002005c09b81e90852166431f8f4d1c6f12bc2454e1581523a2c03b805b05a2385478791c105ea02c429391c51e91257e02d931c86bb01a4054805b06ba257c9988e371d1a3cac07292d525861f840cb819b11de4d1470b87b500ca468c01a8ed49c6f0d7498d895f86ba077c09980a903ba01a4060805b1d063bd407292d526824b0c3f28e0f032e066446f8e37109a46a49a68ee905ee0dc61e083e886bb077c09980a903ba183403480c100b6257c7418ef506e20dac9a08e0f268e065c0cc8e3723524d3499680a91d063bd477483c105ee0af471b8ef100ee016c3bb87731dda108c170835d16360d5441b885f11fe303c8dd92610f114d3615e805b25da0b5c7768ec705e200d418d80632697498c4145347a682383c0548e8300d2030405d805b03c649bc40183e30782233c774882b056e4bb415e831b1dd94d060548e8300ee01a406080bb00b6066c0f1926f10060f044678ee90f8e0adc15e803101114cb603b80c301824bb48d18ee91d8e0bdc1e0820924de066471b91a9057a0aac383881f1e0e23c493091aca4df039403b932d02fd257e0ef80a90186016c3bb877306de3a347a18bf500ee03944af81972682078c211880111be1e7c3dc87e5026e16649378065002e1254214848aa4df00d41418ed492bf02a41b78e8d00ee2fd409980b50176016c9a293471ebe4d2c0178031006a00dc70b8ed51eb6027c05091a3057a142497e8f5d05de14848dd4069826602a405a80bb00b610044af836907ee49bc1b78e8d00ee4d049a28bf5268e3d7c9a5802f006200d401b8e171daa3d6c05091a30a124bf47ae82ef0a4247fc034534b81523a340728077018602ec02d877100ca1ed447787970fc2005c09b84290b3213bc7ae842b1eb64d26254848aa68f4d140548e8d01ca01dc0ef813303ba030c05d805b0ee24d2403287b511de1e5c3f08017026e10a42cc84ef0c623d7431e9346a69302d405d802f006200dc70b93491eb54d1e0548e8d00ee016c03287b50f7223bc46f87971002005c0f2842b26963d6a5fac0c1017608141068bf4a68b077c09980a903ba1dc49a28f5f0b4e4d1a9a2c5a726894d2e05a80bb0332066c7228e17009a4d2628780a0a68f1924318534181520da41fb836f1d1a03940ef813303ba016c3b881972682079440088df0f721f9499d81370b3218c49a286491ebd4d1624a80c309323d6c9a1c43309154d060ef80a906d20fdc09981dd0ee218f42d38630a677016c034532d8ee21fc43f788df11e21f943ff8137263f07942cc863d0c6149be200895f06d20fdc0ef80a90eee1dd477a83d907c23bc493792eb82d20702937c0a91d0628dc0cc81691c6d257e054805b12be48b4741807725aa1f843f388ef119e1ed43e9926f01624bac763931d806a018a975c0b50176016c031802f0062383c8d1809f1dda0b5c94052e580624c72937d27b1e02076c77a840325d63bb2916c0a9266248b4743926f1d020b449728e84a4df02a406180c100b6081c571922905fa229c74f8819263d48b6998922d00b64b543f088ef0f6a4cb49378e12a6630bbc571532d80b64b543f388cf102e1f8447787b5018603049728ae300c60bf40038035261e4c7e12d86950e154c760cd8088a61f3c8c1688ee6a5cb0bd4571495f92be1ddc3ba81df0152070c916c05b245a4b543f088ef0f6a1f9c46788170186030402d8ae300c60bbc17a82fd000e00d4979825b25da1a543858f22a45b02a40608ae305de0bd474392ed1d09257e05481970266016c3b88e8300ee039496a87e70fca233c46f87d30fe205fc0c0924300ee1cb439085dd1e02076c1cc8ef519760f6c26a80b08153030c06080bb0ee21cb439083f903a607540e480a9263a4c7c4af83991dea3c04752932f26623ba43ed82bb057a009c015819309de065c77c807b245a100c9898eed261e4bb44678e0f0f8e0222916d32f03c64b0c40192e5119e38dc3e3929d0112383a4afc0c301824b844af933b265a48b299dc07900f649b2916d2e1263e4c740e9805b26763c449a080b10fa243b446f800524594d0697080c301820bfc3838f22a6774c7c98e81d300b64cec002929f026a)))) (q (q (ReplayFast.packedGroup 6 0x1a4970872b00b648ba916cf6103b239b2559c40307822aca8cad33d05e23c425fac0b1245e1f34477882526423c4415f8ed480d3030c060870700d121360588403256101ce1e08c4080d301a40eb8073104f209c17e82ff1de9209e78382fb1ecd01ce03481cb03ae01cc05480c10176016c4138f071d3e3b0c7b38f91234e01dc05887cd11de1ed4403884d1e460aec15b820504260af4773803526ae019c1178695092a19dc35a8f571f2a1db4367484d81523a7c03b805b234e02c43e788f1103e1fbc05a87710782083415582bd235647440c1482780d2075c03980a90ee2209c7808f611d32213478e83c117ea38ce294933697eb213478e820d01523a6403b805b0ee202c43e788f1103e0ac45cdc6df266d21360548e9900ee030c06080bb00b61dc415d802b040a084c2778ee11ef200d42948e32904f01a40e581d70eee1dc43b98b9b0846209c8ca884d17ea3a9477a8ef91dda1e1c91651ef880632825fad1ef0ee61ddc0eb81cb0846030405d8771040a081c5fa82bb25e61e1c7538f15245b100c2ee8ca0a3df14ac02d807701621f4446f88150f9a23bc41287730eee075c0e5842304ae0da4921878723de48b475b85dd0f2d490e06080bb1e223cac15b82bd063d47be3c3922d080647bc3cb522d80ee14ac3b88ca126a247be2ee8f2ea32b1dcc3bb806903ae072c211852b01523a0c7468e7f1d0e1e1c201898926a1209e03481d703962e6c29580a900f2209c7418e8d1cfe3a1c2019350973714ac054877117360644741919522664a2a8cac0a90186030405d805b05764bb401582051c0a01d40188e338162382e9ab87cd0d2a23bc3da9340973714ac03481cb00b601dc05887cd11de1ed44138b9b12be4c0a5cdc52b00b601dc0588827109a1f4c46788a50f9a23bc3da87c100d2075c06080bb1c161e1c5cd85dd1e2a0adc97682bd25ca386a705c077018202ec78882b725da0af49728e16973701a40e580c3016a189431e863f17362e2478c4b9b815203043bb87750ee24bb416881c314f2066c4af8e0a909b030c06080bb0ee21324277802b057649b2413c52b00b601dc05887cf11e221bc40f806903ae1dc489980770a561e9477a8bf51eba17741f4c6df07d11e963c383c10f431b5463443ed8ee20fb475946f78dbe31121f6ceb707821b7c2ee8c4480d301cc03480a9018202ec02d8e571cc239dc03b83ed26021bdc73182bb00564d3473e82fd26ae030c34a86971cf612d424646f780d2030c060930900d2398417a80731cee4c041f680a91cae01dc02d91c51ce2177436f80b10f9e23c440f886f07d30ab437784dc80e701a40ec8e6103b639b40e78e590e5a1c841cc80c3018201cc65d8797261239ac2018e6707da02a472b807705f6016c1f48819114e1f5405884d5238a39c21f4c2fb04b21a5c1488e7a80e701a40ec8e6107da02a472b807703b639b417d81cf0e5a1c841cc80c30182016c3b8807304b21a5437b870b1cce39f48998e710a5202c43e687cf11de23c43e0881f07d2398c1e086df05611bde0548e5700ee39b43bb8773062e108c95e934d1cfa1bdc9a843ed818202ec102820d0576398a039c05b00d207640ed8e6d0152395c730807305f62044477882507da0c8497e43ed83b201a40548e5700ee39840ed8e6d05f6016c40c88a70faa02c440a88df109a20843e480c301820fa4731820d07820fac15886f926110fa605481d91cae01dc0e78e59018202ec15b92ed057a4b94701407380ee0bec06180c101761dc48f78819102a229c46f87d5109a02c41f483c11cc60aec01584ef1ce214a498440698e5a1c84099806900e64ae441383d707321e841b78b9b01ca01dc17d83d7026602a402d8e3303ba1e94989820704ae206440a88a711be1f543f4884d016204f431083ec9c670dbc17d8b9b00ee030c060805b039e4c5c40c88a70faa02c498a8ba38ee214a498847a587ae02a40ee8f511e6e10641ae922d17011e8603480732572209c1b781330e5a1c841eb83991736016c18b934d0f422e8c3d28f9097470dbc5cd83d70eee1dcc0e7842306ba38cc5d147a580ee0bec3d28f1d07822e549218b8e8f4b030c06080bb0ee20aec15b802b057a13bc8dd85291ef11e8602d82fb06de4d345cd80770152030405d91950f421e943c3852b26151e963d292f1057a0ada5cdc2fb0152030c06080bb17364ab440a88df109a0fb43c387071d3d4c4e06087a107824bcc989841906ba2ea40bd8613142607b45ce53139e1e0b4476847a18ee21e845c3482781524c6c746806900e604cc060934726264ae44139353269a3d9a9a9cf4301523a3403b8bf50266016c17e852b26a24bf49a99357a39e09629aac6df1e214d4e34b82911ec94d4617e805b269f02c4958d2b10f994d36061932d81821c1a98dc0c1026601a405488cd1cfe4c6c06180c11d5e103c98a86f306394ae603481330152030495c932d1d1a233473f5347839e076c759532d80d24ae4200931b26594d062469339892a019a996ceb3263b05bc7a148d991e6236438a482797ea01dc02d8771104e095c40c88a70faa44cc97f8f5c904f030c06082fd104d4c6e03980690266030c06088cd07ee0da48ca82fd2629465602d9195262d4c4e7b088cd1d7d4ae6039926185f649461b78ae2a487030c060924304ba206445387d50162) (q (ReplayFast.packedGroup 6 0x4b84395805b01621f3c478886f055e1dc49079133245a004c07284df1ce148b69078771226602a403492e10e56016c05887d111be1f943e788f110de1f3447787b5055e39ac9858599245a137c7a4522d8186016c21480092672122a907c06925c23c3a0a8c7d3119e22943e788f110de207c3f7872b018602d43b881dd02a2060c0c08013241e0f047b3913309be3d72907c7d3119e22943e788f110de3c449368ea71e3a3c8c26c878709e2189431e863f1e3212bc2ae4151816a02ec3b8819702a21f5c9078eb3226606640cd8f5d1c8a385c36f804d09ba13c4050520f8ee20f046258c45226646ae3c393328faf3b0c7b391ab07820af40c28011055505463b88f111d4e4c4478e8f230f0e18940f0815119411e863eb80b0855f02a403492e10e56030c060805b0ee20abc0e681cf2636469c98b931f01621f3c47887ef103e21bc9a6913307d60f048d48f790f0e1e828d4c3c11c9f1b7c8e89242899739dc2ee8e7087d73e442ee91d4855f01a406180c10ee20fac0ed81d9055e469c72791a922664c1494683c123a6470426551d39cfa14a473851c180b649ba8d4d2e1260a2e6a8d3d1a705ee0be49828f66a34f4b8478893052559393e15783eb03b202a403492e10e56030c060805b0ee202c43e788f10fde207c899930507da393c0bf801101ca0ac49078e7c9c9f0fac15783ed0fa2237c3f287cd11de1ff40ed860d0ee205f41e0922d1d650fb63e888df0fca1f3447787fd03b601a49708f1125ca3a9a157c3eb03b20fb49a682af0997469c76142af80d24b845cd80af02f205ec0cb91a101521cac06180b500b606640cd82af0a5247147388e491c36468c8d48ed9057a00d410482ab1042237c3cf87b90fca005c032930b085212542cc848a855f066c057817902f647548d58e290a42135426582bd05b63e2461082af1dce46fc41088df0f3d2e6e93685291e450fb61f581db00d24b841f68b9b1c5b4ab498a4b9b87d6076c0ec83ed02f6065c054806925c21cac05a80bb00b61dc405887cd0f9e1f4447788f111be1ed43fe87ef103e21bc3f28b0522662e6c76193471d6e474436f84db055e13c404382bd014a381a5cdc17902f6065c0ec81db234202a403492e10e56016c3b8819903362e6c98592d50b320da4318863d03d238b436a80a900d24b84395805b056232ec003934500c938b61b48f6723aa1b6465d4b9b9c5a380c8d191c0960b02a403492e10e56016c05887d111be1f943e688ef0ffa4684788926d1cc63c8c97991a326450fae054806925c21cac02d9317263e0fac0ee83ed02c60be405887cd0fa223bc46f87fd0fca2e6c7278e77160a3afa727cb9b00d24b8498b80a907d607741f6816305f24c7c39587710bba44cc75b91d31ce12e6e054806925c21cac98f805b262e0fac0ee83ed02c60be405887cf11e2207c3b8819702f6393c0bd8197015201a4970872b23424c7c02d931707d607741f6816305f202c43e788f1103e1dc42ee91331d6e06640cd8e491c36468c8d482bd26250fb6986806887d701a498f92e1262e02a4395805b0ee2075c98d83c105ee02c41f687cf11e21fbc40f934d02fe004415582b1057a0fac5cd8f9087d702a403492e10e56016c05887d3119e213c8d080b5018217748ea878707d61004198531f818603043b8870726324cd21f6c19700d24b8498b81d726360bdc1e080a90e56016c3b880b10f9e23c440f934d07da3e44727cebf226606640cd8f791c9e388c36f91a9057a0aba1f6c7710bba475498f913307d94c7e0cc815f02a6390298dc7711ec244cc2ee8f5ca62f49b42ee8f1ca62b3c4417c8f66a45b48b498f930a960b078c58292d4a62702a403492e10e560aac15782091dce1b7c99453119d4e066471c51c19cc6380c72e91a904124702985c05b026d4c2603492e101524c0e0c8928b1d3d137e36f84dea6031b9c67e52e5815201a49708e8500b64b92979c06925c23a9c0548e8500b61ddc3ba8e110386066c95c8f1d25cb076473192d524de0f640f152b98ee21e1c2ee8a78a55b0bdc995510d8c7e443294cd26310f9468603480c30182468494c8f2b260a02b294cd1a10186030494c868b0e0e3cfa94cc06925c2468478582f701523a1c1e0872b0186030402d877101621f3c47887ef103e21bc8998f2f23a24c1479f86df24870abc37784daa3a30bdc1e08013002a061426b82b0a343030c06087072341469e29492aca34301a497080ad232a490c054872b00b61dc48d092991d3e3b0c97881cb039e39f47c880e5234e02c43e788f10fde47440c2529980b602a40349243015a4b848ca91a125321b5495052b18ee24cda956c771174614ac95652a18da649b294cc72b0ee2064494c8ea7039e3c743c38d870bba49b294cc771078231a43c392a12532207c47887cf01622e8c956c1cf266d4a8629480b10f9e23c440f929985860aba8d0d2e10e564d1c7468f671e223d8495180b10f9e23c440f886f25421b7c2ee84df002a4682921c7730eee077c03480c301821c1c056842325c202a43b89243253232fc64e8c0b196e0a9c7918e851e221e1c0be817b07ca3c740ec92c31cc54a66970840325323c42921c06925c2030c0608707015a46543b9877703be108c054805b24861cac8dd8cbf181632dc37c92f11ecd490e2018f67248614a495052438152) (ReplayFast.packedGroup 6 0x1462988cf791e3a13640be84f71c45133602d81790a7a147c03b882701623dcc03487cf11e21fbc3e988cf114a1dc489984cd055e12543e888df102a10a400a93110b32123c34a8258a623147c921936d1cee16bc0ac93109ee71f3c478881f0fde01dc8ea930f23a23dca266c7711e023be42668f06855f1dc489987cf11e221bc0bc936b1ee60abc9b7c7871b150abe28f80c5017e05e403b82ae9ee71f3c478886f0fde147c05c80bf02f201dc8ea930f09b20f0427884f309ee060c7b98e29032e014405042af855e3de426f8f1ca6db1e1c313536b8f9a23bc3da920e80e715043b987750cbe05e43b88f911d864c3c31f8072a6231cb439093110296057c1c85311818a02fc03b802701be03a415d818503020f0498853698a62031a94acf67062601a41fd87710eee1dcc8809294a6cf1dc431d872d0e420c141fd83ff081e16ac1ca53658162486409b5363819a4d6a9b0c771184f020c2774c1f9842309c37a8c1ea6bf0dbc9aec6df171d4d6e18180c6a6b3387c0be8f18a6a73c8c0be8e289c9f1fbc40f886f1c9d4d462929347a61a47529a2c4990a8d4d06041877109de10d42758303240e031c0669114a673100c604533586061c1a999c05b1cd9490e03b9242a41f016c9074e4f87820bdc03b8e4ea65714fc98653298a6214fc7c4417982f24c9603493238ee24c7e29d92eca62b0bfc03b80690ee23ba4498853b1cc618ec072836f0b32497a989c6490c6d4c3e3e688ef0f6a257c987530d86221c1a984c77100d24bce29f92ed8b4e18ea972c2f105f63bb2921c0e506de497a0bcc771226605e28e0c6f518c9187e36f83c118c905f618092ec82f3187c7bc81791ec205f430f831d235301a418291c107f505e60be861f1f2214a403b805b05fe02c43e788f10fde207c437817925c246a478e417982fa187c7c8852900ee016c17f80b10f9e23c440f8f0102f23c7436f83c1041a0ac20bcc61f02fa3e44294807700b60bfc05881791e6e133e04082ff245e0af415c821305963b820bcc0810f9e23c43cd87cd11de1f0430f807700b60c0497682b70576388c15e820500622c4c04484cf02f2005a903c083240d48b621a80cd0a39481e29680db018d187e3b891330c3d3d9e0b18f66962700c4046461f82fa177430f92071e2a2c4c94b8f5ca40f4c6403b805b05d602c43ea88a711a23e0418583011eba3cbc3c386ff0dd248ba30fc5dd02fa3e0498c807700d2016c30f8e0b240d314e7ba87750ee6197c75b863f18a5382e02d8081256a0aec77c802b040a084c17e8ed9016200d4705461f8bba05f47c0931900ee01a402d861f240f3c5417c80b10fa2237c40a8b1326360ffc1b492071df20df47a4520780b6470a589c5dd0f4a3e0230fc0bf02fa17747c0931900ee016c95a82bb1df2084c17e92071db105f63b891330c3e05f403b805b1ef248b4299924305d60c441868f011e3a083497284d516254b96299926f80b646e2921d28f245b187c7bc807700b63e0c2909285018a0bac188830d1e023c7410691b8a383103c7a842af80b64ad415d8f0104260bec1578ee08c3f4a142ee817d00ee1dc4899830d06220bac062805b1e2a3be410687030d2a4d5c30f8c6ca37f21e42a451b992464d5a8d0c2c1156510463bb8081056e0aec0638213237d0dfe002806482fb05ec0be837f2342104418991b91ec1104673b806923723d841ff83fb06d210049618ebf08223d428d0d1a123820c4c98d51c1a45a46842ee837f02fa05ec03484cb1eba0c4c1ff83fb06d210049618eb708223d221bfd1c123723d84189837f1ea146e603b83c11e3a020495a830d23720aec7808f79040a0bec921928f1f05490e02d852124fe4d5a8e0d1a126360c4c2ee91c1245b14e438351c19eba0c4c8e051d386261c1a8e0c37f1e9146862ee807707824c5c04092b5061a0aec10291b9251e46828dfc0cf05d146e6040830d057600ac3b8853909dd468602d8f751df214f429182fb0e1639b634a9356960b14cc3ebc30d0e0d0abe05880352371054632c856281533c747088f190bba478478a406980d2030c0608771015244cc9829308815302a403492e10e56030c060805b055e05440e581cd039e469c98f80b10f9e23c43f7881f10de4c143b891330fae0fb48d080e5030a0f047ae86df09be137400a86ef05590fb673e83ed1ecd1f5e3b88f1124da3c7479184cd8f0e1b4c6c343ed81ca0f040c24151855e02a403492e10e56030c060805b0ee205440ed81d9234e4d34266913307da1f5c3f788f10f9e02c48e9928d0782312c62291c10df23b0a3ebc181030603941e08e6c87db0304061806903b6469c05492e10e56016c5cd83ed016113369a6815103b2076c15780a900d24b84395805b0ee2065c58287d72266474c94680e50782312c62281850df21fc476191d511be066c29084cd0f3e38a47c48c19237e4c923ebc197160a4d3406080c300d205440ed91a703b20abc05492e10e5602d402d877101621f343e788ef11e21ed43f7881f10de1f5c89991a101ca06141e08eb31eba4d1426f920f801201928d0ce6d1ce2474426f4b05a69a0304061806902a2076c8d381d925c22e6c582415180d24b840a8934d0182030c8d3816305f246848d28f0e82a34d3403491a1263e0abc05492e10e56016c0588151234a075c0b180a900d2))) (q (ReplayFast.packedGroup 6 0x3c02987c07700b602c43e888df102a05e48dd825706d21e5a978ce2d02f205d43b884f524224bbe9788c46a4231dc49b751ab80e638b40bc87711e563cfc90891ab254301a4946c77125d94a0605887d5114e234490bc7870e01484603981790ee214ec8d5d36f1e6d38b69438e2d234f14f49864e2d935e14f403b8e2d1dea1f5c17789231e2138b64d782f102f21dc48d5853d0e061c1c18686f70d3e127479049af80e601dc795853d0fae4c347858eed25ca248e106926e921b1ed499d46f780ee3ba449193748c4b3d7436f8d82855f1dc46c58d830dea36020b1d28105ea3bb2039c17900d21dc415792e1060601cc28f81630e0e4c643128f670a521bdc06d80c7136a1be44d74625a632189237bc7711f063dd49a0863682c7147c2928521268d01ce03982af06064b840bc807702ea01a402d87770eea1dc437b91e307f60ffc2008369071a469c383816324220be405887d111be1f9471680db240e031c03e89af03861b7c4868eb70336386a908c0691e323a9c73180db01ca031c961807d033638428d3c07700b63dcc8d282f901621f4446f87e50a5e38b602d92d51ce91bde03982af06064b840bc806923a21c1c8d386f71c5a48428d3cf5f1ece036c90391a7018d38b63b88e2ca4231dc47918f111e321e1c06d89b5018d474629d853d1ee6469471984f523531dc41e087871895469629e852f1f113dce2978f189c5b0f0462589710f0e031c06d8f8880e701cc157806906060ffc1c68369234a0f5c71692e11ee64742039ce2d055e01a4039930d0dee4c8c7b051a79d763d7237bd2e10c4b05e499284f58ee23c747c8913307821bdc7bc407380ee016c71682af0606469c05887cf11e221bc97081790ee246a427a8e2d055e0c0c970817902ea01a43b8807301ae031c4b889b50f0e4bc2039c7d3119e229430682af25c205e43b880730f0e312c31283c10c7e3a9a8d4ce2d266a0aba4c8c4f7132138b6157830325c201a471683ff234a0da41c6853d02c63dce03b805b1e1e0be405887d111be1f9496a8e6a9a97361c6b986171a9538b615792e10a7a38b40bc807700b61dc405887cf11e221bc7b984f59e223d9c8998f5d0dbe13d426e4f73855e4b8429e8e2d00ee016c05881790ee23dcc3ce91a923570f0462351a98a763c723ced2e10ee21e1c6258d8707824a82157c0690e5a1c84157830507f60ffc20783952352147c8d592e9060a058c98c85290f3a481c4988f78a357147c9b383eca3530abc0bc91ab23524ba40b1830500d20fec20787711e9a44cc06d8f49018e02044d786df1e1d46a68d582af00d2478c0bc87750ee21dcc2a093670cbe46a47528f010c7e35d28d4c30507ae46a48e8c7071ecd46ae8d582af060a01a41fd840f242146ae157853d02c60c1403483fb081e3bc40349323235347442a08069060a0ffc1b491e30eea1dcc32f91ab23514746034830507f6103c8f18eaea35701dc02d82fd02f21dc431f8d791ae61bd4736d2170161382e17a91c2855f1dc470582af0a3e4ba41f4d13325190abe1578e0b1ebe036c77a817900ee01a402d87711cda4ba44138f6701621f3c478881f10de44cc7ae8ebb018e0c04788820d07d13aee3b8808126aa26ba736c2af1c1638ce2978f5e9c1701a43b88e0b0a3e4bb43b88e6d263238cc7c84e6d8a3e4ba2705d325055e05e403487711cda4ba47058f011dfa3c1c3c380db189626d406383c125dd382e03b805b055e39b4974882701621f4c46788a50f9e23c443787cd11de1ed40bc87712266474470583c1188a46ac6254e0b8ee244cc03b8069261e3aec93683011c154c3e7c18f1d241f036c2664ebb82f201a43b88787136a189431e8ebb018e0c0478c920f092a158a907c63d02f201dc90784d909e2158275dc1750eee1dd406d80cd01ae4d6475d81c32573066c95c51d180ee016c05887cf11e221bc40f87ef02f21dc47c4930f23aa036c1e0820d23a213644b88183055613c40438197057a02947144e6d855e05e403b805b0ee214f441380b10f9a23bc3da852f1f063e243c38c4b07823c64168895f1db90dfe478886e855f0abc034877106fe4bb2266c0810602031a1bfc53b055f05e403b805b0ee20abc1f6837f1dea44cc7ae92e9104e3d9c05887cd0f9e23bc47887b510de13342148015241e125473643ed8ee2148c290933686ff0abc0bc807700d2016c3b892e9104e02c43e988cf114a0dfc7808f070f0e312c4da8625078218fc7748ea50602035c063437f8ee244cc03b805b01621f3c478886f02f20dfc988936b0782312c9b9807702f21f3c47887ef00e605641f6536b8fa6233c45287cf11e221bc0bc807726e24c3a988c49500ee016c21480151cdb39b4246437f8f9e23c43f787cd11de1ed40bc807700b64dac98883c106fe06129b9c4df26e54c463b891330f9e23c4437817900ee4c3c9b79310a6eb016c05887cd11de1ed4033800726ad0abe0bc807700b61dc405f80c50a3e0abc899853d1eba209c7b380b10f9a1f3c47788f10f82207c43784cd001200549ba83e91e214dd60be82b71c2e0af427b808c899b137c26c8f1109ee05f470b42af8a3e05e403b805b0ee214f441380b10f9e1f4c47888cf10de229489982af1ee613349b883c109be312c9b9c7871ef14dc62a087750ee24c443c386250a8a136467e926d02fa) (q (ReplayFast.packedGroup 6 0xfe402d8f231f22312c03c9319243d3b1e3e980b09cab01a45f9808106020adc719c32b018d18963bb87750ee218925f9c009260526d600481910ee226d45f992e1234a3dcc36f91330a5e3dd2716ce6325863a9a70fc009032201a474a8e9f240e4a2a5f9c009136a031405f879700d21dc44138e1f0a5e3a524dac0c5017e1e5c03487710a7638b497092ad17e60fe40ca802701d626d434a92e1255a002428f819100b61a8c23f8e3300f202c43e687d511de229c3da88d11caa1b7c90b92b09cab016c72a8f95006612740324e339e463c747908787093a33a2716c797104e031405f80690ee22fcc70fc3f9032a009c06f82bb22660fb628f80090322016c1f6807901621f4446f87e518961b7c77c8b9b1ce1312e02d8e7d17363c1a1f6c51f018a02fc02d83ed1dd2398c03d836f016248649344bf38a3e031405f80090322016c3b88e9f22664a2c74982d102fa0adc03d8e811c0a0af4058803509ee48f40464ba38dbe398a5cdc36f026926d6396872104da09dc1c949af85f63ba2312c07f23b606540758625018d1e5e18392848c4b033406b81c689bf14cc97443e9801201a43b88e8d1e2201fc1f443ed801201a43b88e931e2a0fa690a819482f30a4435740738a7a031a004c07302f20c740bc80090a3e474a0bcc00900e605e43bb87710ee6137c3cb93190c4a0fb41f483c1188a312c37c8f912202108c7618901880630021f4c0090f2e1dc41f4479780121e5c437c3110a3e1c1a3cbc0090a3e01a43b8879725464bb47b0479782f201cc3bb87730f2e4aec1ae47978e5a1c84959435d8f2e0d7226fc0090a3e01cc0bc80690eee1dc439687210ee6137c98c862507da1a2c2948b9b01024ad4958910108462e8c899893107323d7437bc40306b91a2e034877126263e421f6c00907da1dc47c4852922663dd2312c68b1e7d137e004801524da149c9848f1c802b147c3eb400980e6002418e800906260fb400a928f234e3bf200ac625002a0bb4034800906260ffc1b4807700b602968e791c2802b18941f6800906264a4403483ff06d20fec200805b1e32020495a91c905763bf415e820505de44b2004c62507da01cc0bc807700b61dc400492e1232a02c43e788f10fde207c43786f7120226bc7af8f6722663d7475d86df09be1374009801509e206041568197057a0b0470b80cf014926be1e08771188d240637b83ed00ee016c312807300124b848ca80b10fa6233c452817900d21dc47918f1123a2240431d936f09e9240679181790b32169c9b684f48def0fb403b805b0c4a01cc00492e1232a02c43e788f1103e1fbc48089af0dee3d7a4d7c31107da05e403b8771078225c40c281830022038c0cb82ab057a0b0415f928f1c9a387c76e930d00a602e404f4901a5c23c6437bc533261900261f6817900ee016c3b886f7104e02c43e687cf0fa223bc47888df0f6a1fbc4378815001224047af8ef51ece44cc7ae91eb09be1a5421591051eb5240603b817907820614208c00500cf016c031400987da01dc02d86f7104e02c43e988cf114a1f3c478886f0f9a23bc3da807302f201a43b880091ebe38cc77a8f11226610447ae80b7120244147ad80370856019c26c849509e212442ae85990b4e18f43118f60920302c43e788f110de1ca439086950d5e4d5c258890080131bdc0bc80091e0e4c94988400987da01dc02d86f7104e02c43e688ef104a18940bc87711c5a26d404089af17e6031434a80091b161dc437a933518890026312807700b602c43e688ef0f6a47540048067092a4bc424849b58dee18941f6807302f201a43bb87710ee60c5479191d1262a13d43c389b5018e036421191ef1d4d38b678c8f8917e61a541574bf3810202c43e688ef104a39b49ab8369040a1e5c15c82bd063526be04089af0c49248e92c82b88def01cc03b853d0dee4cf45f98e2d12463bd2716c07700b602c43e788f1103e1fbc29e862502f21dc41e08971030a060c008819705560af416082bf24de38b25f9c3ed00ee01cc37b933d0a7a248c77e46f78a7a1bdc3eb8f108def2fcc29e862505e21f5c9368ee90dee125403b805b01621f3c478886f0a7a05e43838703016e4ccc480c55f002a2402716ce0f24963b1a5f9c62507da3bf478c8f5f05f6020418689af85760adc10282bd261d18960398625063a18941f6807325223cca312c3ed00e63ccc4d7852f1e563cfc0bc92a124223cda1f6c6250a3e149429091d526a2474c292852123aa0fb428f817900d21dc439687210e0e0c34936913312623d7477c83991ce21e761e0836f170d18960398e2d063a38b40bc80690ee21e745f992e10c4a46ac90892ed09e946ae7168bf325c205e431281750ee24bba5f9ce2d104e46ac0bc807700b64cdc7b38ef50c4a0abc0408695245e4d5c15e8bf2a66f38b4413807700b602c43e688ef104a46ac0bc87711b16311c99ac3dd06414bc62cc85af248639f2004c07700b602c43e788f110de1fbc0bc802f00120014003803109b206049878e2909e2065c15e80a68f3b38b40bc92f125c21e74312c7711ece3c4489986248f3b4b84716817902ea1dc429d84f50f3a4bba978c77102f238b48d59133104e031405f807700b64bc47b38f5d1b0648bc36f82bd056e3c42978c1791c5a14ec06280bf25e20aec15b8205057a4c3c7839311a422) (ReplayFast.packedGroup 6 0x37cc6ea8dc105f600ec27b868ba5ce023209ec72b00121a2c3cb93030fce1e943968721073213ac3b883c1119a3be47388f8100be0834072836f172a2e3c3c386f51ef2097c29d863b1032166445387e9027923361e0872d0e420e64275877112ae23344b38c450fae1b7c1b78f0692cf255c3b892ed12b123363968721073214ec46684f592b213d41ae91a908323d5a4acc5dd09960dbc780495787821dc45c38b8f09aa17743eb86df1e0e3e4429d863b0b32490a3d2c7a51bd125560048dd91b924d7c6fe47e78f2e4c0c39687210d160e6427580090ee237747888ee91cc63c8c02f80e506de21bc29d863b0b3204f43f388cf102e0a14764820704ad254614986ae90df1dc478e93170fbf1e1c5ec47978f2e387c74947978d161e5c29e932309be0c1c396872107321dd43b8879d01a6031c03e85190fbe3d7498d8f5f1322385a3efc771078225444b8897712ce132c268836f1df11e961478f428f3b1cb4390839900121dc46ec8dc91bd244243ce479789be0c1c3968721073200243ba87711bba3c4478a8ee91cc6034c1b7853d018e01f44ac89570a3213444aa468b8fbe1e5c981886f02aa1f7c3cb9303135e24c443780d309d61dc43d28f5d1d664c6c7b38ebb0dbe031c91d868b14ea066c70b4b9b9ec23acc3ba87710ee6197c7af863f1ae51e9649893030e562e6c5f987a525612fce1e089238a521b7c4ba892297370f0449880d30ee23b0c1f58971018e48ec3458a2d033638a2442cf910eea1dcc4424b79864e031a442c65f110a3e224d7c7970fbe21bc0aa89ae936b1b7c63249af8fbe1e5c3958931119b14bc4668f5d1ef23e041e0878718a523363b987750cbe147c27588cd1ec23c047c8805f124746bc72748cd8ee217748e888851d663d9c31f86df1ae522163b883c12352310431f8ec290df00243b88de91bde37f41e086df188a24c488447e1851e0e423efc0091bba0a3c787468b81a648ec1918a0889d713ac17b82f51de913ae4d78f1087db37341478e8a87d30da4004835d22120a3c7a481778bba3d420b1c2ab002208340c28ef90bba3c02034c8cf0fbd00268e283e9001201a418783ff06fa4b840b180ad250e0fa20b1c16300d20fa41ff806123c64b1a0b1d28517e500261f480690ee21cb4390817705d60fec1ff840106d2002403f83f923b606544668395032e009c06f840f0576058c716400987d201a417583fb00123a0c17792ab1d0d05de1f683e9063a05dc28f91d307d105de1f48177252e1dc403f8069032a037c01391db032e0fe41f4805b07f60ffc46682bb08020da4716807901621f343e888ef11be1ff43f281e3026a39620bbc3ed07d20f5c0048e871d263a0c0bb85270a52148474c92951d2905de0048e9300f60fa4034805b016205dc3e88bf31d0a237c1898815246e0ffa1f6c3e9001201a43968721060a0fec1ff840f110a0e521f4c77107da4c9c00483ed1d1a0fa494f819100f613ac77a92e11e2213bc36f8f6710de4cfa275c3e907da3cac0048b791d1a1dc403f8069032a03ac72292310f6a23bc3f087cd05de01ec06f805b016204dc28f85270b3218ec7b043ed8ee244cc27583ed25c22fcc3b8807f00d2065407592ad00b61a2c7248f15006601e487680b10a3e4c649768f788d1713ac1f692e117e61dc403f8069032a03ac956805b00f61a2c058851f0a4e14a49768f908d1700240c892e100b61f3447787b50d161b7c9298e388d171f3447787b500b646ca1f6c3e909d6209c49183f9136a13ac41383e9124601fc1fc877100d2065401380df07da312c5cd85270a5214843458f8897371f6c03d877100fe01a40ca80df07f2016c05887d111be1f945cd807b00b649625cdc05b1cce2e6c7764c4b8ee201fc034819501be0fe47ad8c4a9247002474f8bf31d0e3a4c741807b0a520204004805b01621f343e888ef11be1ed440a8e2f1cae0dbc12b8205124538be0048e4d01d248c47174e4d8102002402d895f00c63a040178037042600b42198e909747100c0f147d7974639f2312cf2f1e161b7c79f43ed818a0aec1f644eb8a7a4c341f4853d0fae01fc1fc80690ee206540758707061a037c972805b0c4a18ec2cc8e4d1dd2398477c8079026e1f843f388ef119e1ed43e984eb0161393629e87030a7a1dc403486250c7616641f487d700fe0fe40ca80eb0e0e0c3406f92e500b61a5472691eb00f2083440c9333114e1ef43f484eb1ce20dbc09e44eb8e5a1c841cc83e9001206443bb87710ee6148426a84eb06ba4404211462587d214f43eb8707061a4b9402d86251dd24cbc780807924f64812312c3e90a7a1f5c1fc8707061a4b9472687030c4a083403c805b0d2a4ccc8f58527103239dc453836f245139369288e628faf002474980090fae387e74286d9032126d677c8625a4a239c2277d33d232a3c2a275cefd246239321f4c00903221dc43cb84eb1ece0fa436f932687d313ac1f483011e2113ae3cb80690eea1dc44da8e5525c20c0c3128e1f17e6150404184eb09de48b49ad4e558ee244cc3cb8827136a01a43b8872d0e4239541fc862507324bb476e4c4b80b639f47918f0706de47646254edd86020fe476e8f5b25623be4738878706de2fe27adc77100fe01a40ca80df07f200240c8805b00f614a436f8ee91cc60dbc9094edd8ee201fc034819501be))))) (q (q (q (ReplayFast.packedGroup 6 0x108c97280770f3a1f9c06480728fcf00246ec8dd100be100c8dd479d80121dd43b887731bc23aac79b80c90bba031c299865f1e6618fc64c8c4107ba35e2043d34d010d0fb675291a11c1d056e78085dd02b50aae3b98777027a108c77480a907d9021e09e8087055600243cbcdef02d63d22155cf1507823cbc3bb87710ee6108c75b840325e61dc46008c0f1ef218743098bff0b82300a043c13d010e0aac3cb816d0ee2440409e80090f3a44240ab84ba8f2f1dc488080090f2e3772155c0870a6604f497280770eee1dc43b9842305563ba47768ea50782100c4ae8c09180213542ee80b11e021f3431b88ef0c7a1ff40f442ab810e14cc3b893130151058e2cc805f00ee1ddc3ba82e50386058c1e0820d0fce25443f78e0705822aec15584d524cd1fbe3f783c112a21ddc3ba81c308062acc6048a270582135493a9243029e380a3f7c0091ba246846e047e7878200246f08eab1c26066c4f282c50fce3b320b1c0770ee23c2c7088ea70336100c0f38a47147e200c26a91928153017c3b98777027a108c972807707d2209c05483c112e2056c2ee8ebf0806302426a80b10f9e23c43f7881f02c60afc77082891ea1056e3b9877708461cb4390815a92e31cb43908f37120317740adc4bb02b60d72054c0850ee61ddc21185410e5a1c847858ea701521bdc25d815b82b60e62413c7770eea0b940e18827078224044a885dd1d7e468471149518ee2300455c84030582381a480c7711d56384c79b819b0bba28b2413c7711e1638447538f1d0336100c2ee8a3e87d300243b88ddd1bc2374488483c11201021e09e83e902da021c77483c1027a3bb43bb87710ee6108c7528403180217749798f00810f04f41f4816d010d1f9e1448f268f2f3c74265c5dd02d612ee3bb872d0e421dcc1c8841f06b9021e09e83e925ca1ddc3b887730846021c97981838192017c03b83ed078208343cb87cf11e21fbc40f82ab057a282425d8197030605fc07284ca8f2f13d497f8f8289eb148405844bb819248d21f6c7730eea197c3b88f0b1d4e3c7478c84030bba18fc64c40878ee61ddc09e84230eea1dc439687210a32070c043853f07d718ec2d5839912e1021e3bb82e50eea1dc43b9865f07d60f044bb85dd145a30646208c011572021c0f08e0687d71dcc3ba865f1e1638447538f1d1e3213dc201863f18f50fa69728077001237646f98ddd1bc2017c29083c1041a02c43e787d311e2233c3f7881f109e0aac15e82c1057e37046ea807d009e0fa490680cb1b8a027c071819702fd0fa61e080090ee237444ac84030a7e18ec1b8836f0b56372209ec13d0176030405a80c307d23a347498e8300f6017c17d83eb26063a7c168817d056e14a47408e05057a00ec34580091b9a13c427d84f71d223a5425d855e87d7030c97443e992a20fa40048def051e3d221f4cb83104e04f406080bb0eee1dd439687290e420fa41cc83eb039e0fb4168817d0576070c01584f50fce01dc00487711bb237246fe8dd11baa370402f836f0a5200ec0cd8a1f247e134450c44f5827a030405d83ed057600ac15b82bd02fa0b443908b8300ee030c394879705261abc25b848c87db04f41f5872d0e420fa41cc8b83104e030c39483ed09ea12cc14986af0b4e1242491c6df25ed21be02f92fa89eb0fb414984f5078226d47838e7d06de2e4227acf231dd2285434b8f2087d71cb439083e907322e0c09e80c101761ca40ee83eb05460b440be82b705760af401584f50fbe1f9e14986af21fd1f7e00487711bb237246fe91091bee0dbc3ef44f580ee1ca4390879705261abc3f343eb90de0f0427a83ea90df3c8c7748e6306de21ba1f4cb83027a072c0ec83e90fc212cc06187290e42051414986af09210fae3b88b8f170e1b7c1f547e180121ddc3ba8dfd221237dc6e891a91bba05f40e192b91b810fa609e81d903962e0c41387770eea1dcc5ca87e1124605f428c81c3051e10841f48a74924701dc4d783c1110a248c7c848858bba46a444247e18e5a1c843f04b958ee61dd432f80090ee237f48848df71be637443c3863f1af12e0e9a6813c94eb0d744aa817b12cd285603b8f191dd2398c290805f06de39b24b8c7770eea14640e18a150782255453a836f1dfa3a944b88e0e94eb396473a89711c05285678c8ea71dd2384473184f703360dbc50a49af8ee61dd432f87711e323a9c98b8f1d0c7e2f446bc83e5188125de7118ebf1f0625c60cd84f7145125663b987750cbe00243b891091bee37cc6e8863f188125563b88b8f170e13445c1495180121e920bbc17706b923361e0935c87db00246ee83c112a904f609e800907d904f64668009027a37a47b3932312a24c6c157413d80ee233409e808106020adc15e817d05a20a8c3968721264626444d789770732254414987e71efa3be47c092b10d2e1e1c6d947e78eea14643f38a7512e22564157497192e22fc437a8bf894eb3c1c1b78a7492a31ca4390895094eb1dc47c4935307d613dc5da49af80121e5c6f7499181b6472a4bbc13d264605f43bb87750e5a1c843b9828f0722053c0aa81c5084249d41f489668f2f00246fe85291bb2017c3cb49718ee22f4c5f584d11771259e5128a1107ba284a4abc0db26d1233609e853d06021c1a3f3c7750a321dc42658e751c0613dc60c8cfd07ca2ed23cbc0091bb2) (q (ReplayFast.packedGroup 6 0xade3bb801525c2021c3b98423027a09cc0ad833f09de1cac15b4371899e3d5a19fcf0b1e463a9c20186d3196d0ade05887cd11de1f0415b8eab1d9a384c0cd803b058a022215bd255245d05de3ba8771008e011491c804b24ea146c5168a3109a228a20adc0150622021c3b98777084604f4986853f0e0a09a413e8176827b4b840048de107d24cac0ad4087802a002415b8015001204f4043801504f200246fe800925c20faa043c01506064a2400a8009010e0ade13c8de8810f00540048087027b09e46f74087802a021c13c87e0810f005497084df04f200246ee83c112b100560438015001237340b58e8a810f0054741805f1d2601ec09e8e8d25ca3a1c3bb8773084639fc04382b71d3e14a442642b79d1a3a0c0c8872d0e420adc26a86f707324d3449842b780f6017c4264087827a00547468e8325ca3a1c73f8e9300f6017c74c922b1099005600a931d010d055e103852105de017c8dc4087802a04f47ae808702ae3d0c00482951bd1055e7b38ef50e521c843578f650da6495a043cef502ae021a157c30d0e15055e29f932d2519021e03b8f610a4e021c58285331e56017c17780b10fa2237c40a8f1105de017c4ed40879d6601dc795805f05de3d8429380b10fa6233c45287d111be20542ee86f30ee61ddc21187750ee23d7c32f8b9b0c7e32646208d790c461d2c3c588f911e6210c36c83c321b60cfc12b40158012021c3cb8015027a021c157872d0e420adc1b88157072212ec3698cba8977302c65f83e51749055e043800902ae05ac6ec415780ee04f49728015010e0abc15b83710a5212ec265816b00121cb43908157073237241b78b9107ba2fe2265c7290e42132c14a86af243512ee25d8f268a6325541ee8bbc899f0f04491437186e23d5a15bc7730ee244040e792e500ee1ddc39487210802107c15b85290976132c14a86af099e3bf4190882d114e1f5429884f4899f1ca438c8289052a1a340e783b90742133c6de8dad1b662fe4359836f126239ea267c4cf07ca470463044cf97da1bd45f844cb8012376402f934e8977002438c87290e4237847768289052a3b34357868d1e761a5c33f8da287db00241f5c61f1bb90ade20087712202073c0048dfd1e7e3c1c7c480d10512148477382b70fde38a415e82bf14123c8c0fd83eb0c6d0abe00a8009055e37bc7c08f790f0e1f9c7c08ef90e521c841f642af855e021c00a813d0012132c25d8df7099e0a547a844cf9e021ca439086af1f1a1a5c90d8c6107ba36ca25dc72d0e42177425d835d02ae0e62265c0091bfa132c7c842af802a04f400487770e521c843b9841f055e37bc77c8f811ef21e1c14a83ed8d5e3df434b8db2855f1dcc09e8777083e021c00a80090e521c841b883ed1bb23c0414a86af055d0fb61b887290e420fb414a83a10d5e0abc7c6869725b631821f6c3a102ae1f7a157c5dd055d0dc6004816b1bf90ade77382c90fdd02a615f8ab8810f005409e92e500ee1ddc39687210ee6108c04380bb018202a477c8f2f1f023adc02f8403103e3de40ec83991ce24af41b78b8117520f0437c83ed1e2902a604380c101761dcc3bb813d084600543968721015207641cc835d06e20adc0c186251d4a3b0c72c836f0f3a32ec26884ce8c4b0af4396872107320d7497280770c4a100c95e84d50da61fbe8f28f068c4b1cb439083991dda3cfc97e879d19761b9c267cb9106ba05ec1ee8967013a2ef21b8c72d0e420e643b9877708464b940b183711d4a3a9c7618e5906de23321b8c35d00ee100c95e84d50fae017405887d3119e213c3698f071e460dbc1b841638c4a4b8c97b40a98ee61ddc09e8423001202a40b189711bc1021e3b98777027a108c00a92e500ee1dc40438ef91e5e3adc02f84030fde207c7bc92ed0a3e133a40fceb71f0201dc3b893190f0e02c46508c0f0f9a05ec47787fd03c51fbe7978eb708061dcc3bb84231e2a0c561e08c0a810f04f404383152646058a3cec6d3257914c602e89311cc1133e02f8081018a0fb615b82bd23750fae02f8081018a4ca415b82bd236d058e3b98777027a108c00a83eb099e0fb40b18f00899f1dc47618ebf0bba4dba1f6c7730eee108c1f687730eee108c0b1852900be01dc26743ed80be4b9403b8f912632177405884bb0dee1f441b488df102a0a2412b82071dcd0fae00487711bfa37448848df708061e1c65043158ee61ddc21180090ee237840b1931f1e6d0aae02f8258830702043bb91f3056d058e39687211201021e3b98777027a108c00a8315010e02a40ad816300fa032429d80c682c704f400a87730eee108c043877505ca070c0c183ed01521dcc3bb813d08464b943b882ab0a6218dc31d863d02c50aae05487710e5a1c8429d83ea83071ddc1728ea71c22100c0cd89e70dd2291a0adc0091bfa37746e886df07824ce2054c13d002a1dcc3bb842305560fa40c180a902b5060e41383e925ca060c4428f00810f1cb4390862525c63cfc6348c090f0e32ec79b89310731005609e8777010e020418682b70576084c174801501961e7403947e7852a3d223cec087061a49ca00ac087061a020415b82bd027a4b9403b879d1df23cbc75b805f080600548dd479d827a021c18692730eee020418682b70576084c17482bd25ca01dc00480150f3a14fc06380c90fce37823cec7730eee) (ReplayFast.packedGroup 6 0xd8a1b2c73d06c9135e04184e88577020415d42b581020ad2269c08121e90ae604082b8899f1dc42f844cb8ee217ca25dc7710be912ce3b885ee814301f4050409f80fa027a212c7390d25107639c868e88331ce434843ed8e76165a1b0c73d06c10d9e39e836686bf1cf41af43eb8e6e1dba0c7c07f031d063603f818c832701fc0c943718ee217da1aec43b223d0cfe0048dcc80c74b7403143158f2a1e120dfc7b911be20a419041bd837e1e0c0de42b787a20b8212cc2f108060c6a0cac1832582078a0c1c05f06de4b520b5c6370c7215dc2fa415b81b2157a0abc8a710a102c6212877d083902a64298876810f23bc3f6401582ae3d2400a81571e85005600a8087015205b41b840a982ae3d0c00a808702ae04f403d81750e5a1c841fc839303221dcc3bb841f06ba135405492e104e613bc05884ef1e4e3abc02e8403241646ea058c07b07f2396473383eb08060cfa054c01502ea1cb439083f902ae0e4c0c88773010e1ddc20f835d09aa04f403d807f0152056c972818302d603040ca8f2702ce3abc8f88403237602c45c087d1054e237c71c87e502f906561fc91f51ccd05ae1fc817503224b940ad80a906ba135403f8771032a037c735813524320ada0abc087002a0fe400481571bde3d747978e7104fa0a24972805d1df23b641b7820704ae206445387c902d6072490091db1c36065c03a82c9007602220b5c015010e055c0048def04fa3be41448ed9040e3d7497283f91ce201741b78257102223bc412872d0e420e64797817503221ddc3b984231d6e100c5c0831b054e0af43ed8f1482af0c5413e8295051205ac1fc80a9062a01ec0c18ef51e563d9476a82ef040e055c8cc80c1018607547b092a326ae1a5434b870b1ecd055e10382ef00f605d40c8802901be03ac722803f02ae4d5c12c84d30965055e03d86950d2e3d9c29e90ff02ae3d7a0c1c7730eee108c1fc80a90e5a1c841cc831500f605d40c892e506ba135426b84d107d6106406080b503063a941b78e1483074b941fc80a903064a741f68403016246ec3e682bd11de28243fe819703c5060e0c184bb080649548dd44bb9c263b3478582c500761a2a20cc3f901524b941f5807f0ee2065406f80eb08323a947508e3106de081c01f82570967005c93e881888331dc403f819501d6476c0cb92e507f202a41f6840323b90fb60548eed1c7a3b3497e820715d205f21f5c3f91cb2399c72e840323760af415f87db1cc50c5603d817503220fe403f80090eee1cb439087731bd237846e4837105e201742118dd1062a100c3ed92b5057a0e648dd84d50ded0dc603d81c923b606a40cb920107f200243b88de11b9237046e282f100ba00e41b880890f8623c43e784f5016237cc29391011bed0dc600482bd05821f6c6ee433fa5c226048d387d6862b01ec1fc80091bc237246e8805d08060c546e280e1067e07546fb852701621f343e888ef11be1ff43f281e9026a04dc1b4860f06b90cfe00483f91b92017403d877123b6065c0f188011006237c46787e50fa604dc05885990a3e149c31d8df6862b00246ee8de10eee4a746e082e505821b6456442b780f602c20bec0e10269021e004808704ee09e46f240a580fe07544ab4087802a0fe4004872d0e420e6404387a500fe1dc40e48195004e4b24900817503220fe4052816d0279029620c828f0149056e0ad8e6a827b00246f240a586ba00243ba8dd91bde37246ee836f09a21b7c09e8dfd09be1462043c0090f4a00541fc872d0e420e6403f87770eea1dc404380a502fa0c0415d80270326059c0e340a5802a0fe439687210732021c14780a482ef489c7ab40a58eee1dcc210801507f21cb4390839909d63d241ae83f9015205d40c8807b09aa3c3c735815b014a3bc20adc36f1de104f62988b968153017402f8e60810f05d40c883f900fe00243b88dd91bde372402f82fb00f60dbc0438dfd0a521b7c6ee87db05a205f418082bb057a37546e0802700761a2c8cc84d103aa2f643c38df6810f01ec02f8009060e137c6f9852101621f4446f8815010e097c102820d05763772043c30724fd00560048015010e373413e8e8a810f0054004813d010e005497087770e5a1c843b9815b02ee02a413e8273083e0b847a482b726560c541c98370862b073c49842b787821dc47938f510bba2ae415f8ed0815305dc1e0815b002a4b8400482b7062a02a41388de4815300246f087770ee2375417080a8862b00249959108856f00246f783ed1bf905de00a92e10012377413e8f0e82b7005413c815a82c700ac23c415b801209dc6f24087810e0054004813d9bd209f47a140878ee61ddc0438423002a4b8409e8f2f1d6e3c542018314827b1dcc3bb808708460054970872d0e4204f40ad817701aa0adc259852f04fa09cc170855f067e282491d839302c6133c76183eb1dcd0cfe9708775067e146c267826922090fae15f8ab287d304fc07d433f8eee0b9479f8ec324aa2aca15bc7730eee108c97084ef0e563c2c7918ea70a52100c139898317e905de0ad8015010e1dcc3bb8423027a4b8438c8729067e0f040bb828104e60b8434683eb056e03241f443eb8a4214a47c443e98eee1dd403e80a3141214540e084ad0866048423b42b7802a4b8404387730eee108c0ad833f07821dd43b88519056e25b44ba84d112c9))) (q (ReplayFast.packedGroup 6 0x70a3fbc7f711f5384e1e68e129dbb4abc76ccabf02693b5602880a2859f20c416783589da3087c11087349d9b226445686429d9301e4176929a9d87193431c48ef886623ba75fc0e51cb93aee26b8c270bfa381275bc07b0a4e1f7a759c2fb23d13abe103822c9d57048c1b34ea7819a0b540514ea583a60632750c7490f153a7e06b8e99839a031a74ac0d71d27073c0634e918a7a1242746c52f0abd338635c8ce09d0f1bb46d64e858d6e1acc66e48f591ea2382741c4f709e63f9a740cbb921c1317e62f85e09cff03640658fea9cfb1b7c4324e7b806213dc0454e778bba136273ac6ab04d939c63c7878482ff03940bf4e6da5321522735c0810616031a733c0e101ca3f5a731c0f7232d398601980669cbb01749b24e5980ae00b272bc6731cab1d7439a4e4f83a203c40a54e4d8b4e392629d84909be714d46f94e45a43e04ea71ec34307a60d8271cc1d306160fd22dec5b50b7a11ca718c0cd014538be8a388589c5b0f948c54e298c1602740e343b5876a0d82711d0e50f1138562b48e149c3f185c3ec8e1b8c86385e3e688fc9c2b1f642c3888711f5384e19484269c23047c1b04e0f847a0d7a705c127075e0d82703c7910f0938162bb84ce9c0703ac0c64dfd888a16126fbc0cf0ac137ce21d848c9bdf0274174447b8d92137a238c471003e11ea6f4c43508e5379639884189bc3184c3214ddd8ad20d042c24dd98ae20fb26eac3dd078d374612583649b9b0ebc1b34dc98ebe0e4a6e2c6170c8537061e5824506cd35e619a83e106e935ce1e5878499fb0d0c1b14cbf88d2106265dc845228e0a92650c75f028e0e4a634c60d099d314e0fd8420989719c40164c0f8ad6302e8ae889a98130c2c1fd4bff915a22bc1a088e50b0e1c343b44bf397e60d525fac6710cde00b25f9c70f0ed12fae2c3858501fa11140e3851d03be15043224bd38ae212ca5dec7390f092ee695b8406975304b41b24b9b8f4a2e5e08381a4972b0cdc1e44b9184260ad25c7c329083d2e1e03b8075170707840d14b8191ca1da259dc56b0bc92c4e1858b3a960b01ec29487de95d301f406580c683f3182c0fc83cf018e01f40e14ac98f06145255dc5fd09752ae62199348956701440504a75839e03649b44a198072017450c817d143f47dc3e04a19833e022250ac4fb007a1a2a504c605038d279e02280a093cb18b42bb84b293b70744078818c936b02e405b87069197022446581e4935f100c031498386de04d24c0c5770bf218a425948c1886616cc4604977807a14040464865857e08244324975836e1e124b8c03500c925b601480ed01de124c354c6a50d521cd24b3c2dd0f092596304878492bb0c141984959887e10f439a495587a60d7a4a9c6030a29246e48d82aa83070dbc0c18ae704ad254611686930fd124c621b8472924714bc2464901895e124247bc60f03c923ce39183ea91e30d0c1af48ef89561232473c5230fbd237e0eb80c691bb00c424c850111b7019496b808a91af0c1c19848d5a3ee477a442c2f5041a01e402f91e924d62212469c6070f09234618281db12ad231e0ed88c6903f0824156881f045d233e02b8472919b079404588cba39a1ffa464c0310336018a463c31322392316573825c918749940f248c18a76122a45fc337078522f6280808a916f00c403348b38a5e122a458c3531062215c20248a9826e44942f948a78a5e1572452c2df0f0922762198472912b1f7c8ef48938fbe46fa384c3130e11222e09b92f90301221612b888186d20fd243bc21704a1165e48d859690db498c032486b8a7a18d2434c31300e5219617692210559218621984ab08ed217e2cd885d8f86187a429c40107e9214641287c4909f498c99d484d800e2092425c1990066018a421c43308ed20f655f8066886f10e421b8734906f019c55f8530905b0c4c1fe4827907220ba412d26300cd207e3f0882090330bbc01d82c910310e5e2d7848a871f0e3c3938396903301d4912468b80ea1a2a40ac05f26ad204602f8e6c901f148c4a9480b85e24c82404c07525b1200e03a8b128ff70bd4924406580b601920bfc07702fd095e02f8256811b01d404642ad80f20ab20c0c0770301061603b8184811301d404444db80f6136a12dc05f04b5097e02f825e84bb017c12e413780ba04da09cc05d027104ee02e813a89b301ec26c44dd80f61372045c0750115023e03a808e856301e415847f791ce236a3f7c8e711251fb6473883c8fcf23cc3fb45f191be17c23f2c8df11811f8646f880a8fbb237c3ee47df91de49323ebc8ef11951f56477886c8fa7217c42e47d190be212a3e7c85f106d1f3645988b08f9322cc44e47c3916622523dcc8b311151e9e459886a8f4b22cc3fd47a391aa231a3cfc8d5117d1e7646a88688f37235445b45f791ee17da3cbc8f711791dbe42988d28e57214c462471990a622a238ac85311011c2e42988648def229c46846f1914e230a349c8a7101d1a4646788a48d1f233c40145ef91e217ba346c8f110c1189647888088c3f237438a45f791ae1c522fac8c90de1005e3d380168be71e8c00b45f18f3e005a2f7c79b002d018e02d80628b2f017c705453181ca04d602e813489eb4a5c92d44ef8102450a159c081056513ae06a910289d3036488944e78106139a053c07d014d028e03e80a289bf1ce434643638e7a) (q (ReplayFast.packedGroup 6 0xaec0158c26a6a7118c36040f183a203c40c753518ed24b5e471883106824b5a9a4cf230b0d4d1e06c8562a68332e43b5533d9066454299cc6c9261148d635f9234a5ff0ca497f50a3952a041c69d5051a142414431f90a2a66f07bc1dd8420a66b1bd46cb53338dea34e2997c6f516e94cb68f988e29c5f041c717532b8af61cd2994c56b1676453c2c24e2f83c245447178408a31f15a48c75327a31a1632703c7371c0d454e5ca9153254d1b8e33386f50dc54c961ee8c3ea6471fbc2cd5321820e45c298fc44d226d4c763dc88eb18cd4c6e19482e8a31f041c8c753198d86137a98bc6e51b55463e3a2918e8ccb199446c5215a42a438298ac46d049a1062989ca99020e3502988c1c9018d4c3e1208418a61b0e8c1c7530984821092981c24109bd4bfe12082e8a04b408c80c863f20494bf60f081a0a5f74bc465b52f98dca357297bc1e119794bce9728a94a5e31b9465652ef8392080a976c32b05d14b963728a8aa5c71b946c852db8dca34ca96ccb750dea2df296bd1670b0d4b565b786e516ed21d62948874904301d44104e2d8e9a38b2759c05f1d65060e17d818292db14f44b6529d8e8a4a7291bc03b246d493602f924c9d5f00d47574ce18d663382964c0db1d193a7e1828e9e9d87073c761480980622022944c52125114b1e0ea92689c230f4c7085251807249428efc60b23bd382e1e58e0a9ceb0c4473a52c187c24562416c1db105937061d68dc082fb01740be52bd8ee2064c01491bd0186309c0e980149f070f447c14e3d823e38f295dc07700f22e524d6c53b0b4e2ae24d3c07b134e435c4d652b983f6440295acabf00c94ac615f8258a55b14e415752ab85e647a2952c05302614a8e85e90c70dbe4242950d29f1b4a1bac689529f8dce1b94684529d8ad2167a6dac74f0e8a1d2c6da4e858ebe1d742474cdb99be3a1466d5295840e0bec12b49e78192279a948c571099d4a3633a802ca33b1d048ce8788a51710cc4595289885613cc26c52878d3e4682277c21909dd114e02184970d02114a8d9c3d123654a160eb83fc8e0b084413647038e060314382527f8dde152293ec051013d49ee30581c6a4ab067c92a527585de48123f0c7c50fc208ba939c60707d949be2b585848f671ecc3c4524980724922936c81305551eb63d6876aa4d317ac0c75267a47e158a92dc3691c71496639c91089ffb01d403d8ffca4571dac2b5922aa4af13c423946938d2608ba92ac2c90111494e1ee88f4a47f194c91f5251833e022a926c079041a17ba925c7dd0fe149260cf88cca48b44ec921c72f07d948fe32b8784a47b0dbc998523b9186019a91cc7b500cd48de164808ca46b19b489d47eb8c461c643f547ab8f56152a918c20704ad48b615390da8f4f1ebc3b5449f8f4e127a915c7af0b0948a60f0864488230bbc3ef8e5d0f6a1042913c20d1029489617a924491eb23d46335221859248ba90dd26b055548663a3879922a1485e95282a4a42b238c4189150a4230d042c6520b8eca17dc47052018cda137a3d3c7a711d547d603b923ea3e720c41ac51f1806248128f7c7af226d47ae8fb813492cf144c4b351e58e821e22722c36f05f639128efc09d0a39477610391aaa2bf457c3b551db87ba45e28ecc83106a53d6e7ad876aa3ab077c0b951d1806e0194229868d0f6d45be2b4916ea39f1d641d28f8891630cd445851c5a6960c7a711c25f15ce04e2455ce231155470e1f09159238310148dfc7d311fd38a61ea8e28a37320c41aa51b78bfe1e128d9c24b235f37941af485d8e9e21748b751ab85de20528d4c5ff038d469e10382fd055521b6436887ca34b448424651a18a7a12328ccc43509cd4656071819d0301208601d82f904120b142f88821055921d626d86fd0dee21d28c9c4430e69462e2f59134a2bb0c0c16a84d2a29703d42d8814a93cb17f427089e4a28703940cc888a9eaf3d5c37e4bb997721daa896c6e7177544a668986ef15f5343e3738d0ea23f1b9c676511d8dce29723e4c8490f921782889c75f0e6944263c99128a207171487f4f2b8e1a1c3c79551018c0a197a71ec39f1c7943fe2bb8df3096543d60e68e6aa1db0ee47c446c18cda1b026f4c4df2276015c6f45017868e046c1b24fff87aa0274172445988b2119c0164f9587c2101a7c8d07520fa1b7c8424f8d8eaa3e263c883ea9f033e0478c4f8380fa020412582e69f0301f40408329047a0b8a7bec23d06cd246e48d80649ef3223c2ce46c18d8244ea7bac3cb06bd3dce1648ffe9ecf020c03f85ff09953bf605f80b3010601f477e4f6583fe109a30fc61f0f7216124dbc6ed136d3d863058518932b1bbc4ca4f5fa032405c0cd8fe29eb7238c41882a4922b3d6c48a4f5da54a0d527adc6e7124d3cfe1e7807d00fe3cfa7abc6f725353d261f290ea9e87238c41892a69e7f18140fd81c29e771ac426f49958dd2265279bc4d10bbd3cce2b585869e43020c03f85fb1e413cbe41a87b922e13cae2c38f2786aa3c8e3e7888c9e4315c425d4f1d80fa02041734f1187a23c4278cc9d30dd224aa78ac32905c927164e286e513a53c4611e82e69e0f1d1c7834f0ba29623ea780cf0106e93c1e1ba87691e031ec44764d738e7a35ca77ec5630a313be630985e09deb15dc25d4eed80620194774d2d710053b9e0fa84209dc301f403f860503ee) (ReplayFast.packedGroup 6 0x85e2d185a9042d530e3af932a822f045c01654c1868a0d1c01654bb869252eaa5fd4bf02e605148cb54bf828205caa5ec577292952ee1a5802ca1d31d0487447b38e821eca208c05f082152e660683e5174d52de2a28644a96b185c6a754b3831212eaa57c631295e18e2a58d01706ca0d1401654af830e07ac0e054ad8ebe15ec1a58734a30b1d7c8c254ab986a4a9c5ad54a9813a3d82a53c147071d529608f8366a9470f741e154a197fa0f945cc549f87c20f745c9549d8fda23ea738c6051ce1526e07680ef0e692f363a08bcca6bb07cc9ae5499839a0feaa4bc60b0a3552562ff84b2a9273d0c63354918afe133a6b2c7431ac9523e1ea809d04820b9aa46c75b0d5d522e3a087451ad952263a0874717f1521e72781c0a90b1acc5ba548384c20e52833d05b20de1b7c83354818866123aa3fc6b51b6113462688cf6a8fb50ac3b2547b8ad615a46a64d738f2635caa3cd46d06bd15661f08404889f113c2ac5477a57e152a62fcb0104522dea5e6c74b0e9a2f323c4c74b0c3a15b462f8788999302e431d4559889a33222a9c5590aa6031aa3ac68324dd2b5e3758ad6a8e7184c8c45471897a0a6a946c75b0e6a19ce339928ca8df19d4016445b88b60fb240ec81d0b394e163ec938511f53de67bc88e0a8db08d4121802ca87b1d7ca1e4af595ea1ba46d3546ba57e151a57dc6ed0dca2beaa34c7d50f812bf637686e515f945ce3a39172a8cf223c4705465889e11346634aeb95d6363aa31cec70d22188a04cc09924f54cd699a8d9ea8c305d40e04e1b9c361e329f6c3b927d94f8e9f186e90dca2bca455c8ab0c85517e30986171a99517696091552761516e31f90a8a8b3113493745578a6e18ca2a8c5510aad512ea25915aa8af183c321545592b2124aa29c0b90c7143a68748768a8a3030c2ae544f875e3842a26c245083915e62bc8734a897226c443926ea89301440e25447877a0faaa22c459227543b636490eca5d705bc97554438a6e135aa20c449226d50fe2bb93f6a87b0e9c8c2543b8cda10728c6c3a3194144f63a3918d24dd2d3689e8768953f2a7c5a653df803a00ac2394e558e7219b472a4ef98ad63be2568cad127bd50e61238424a86f0ccc9a0543588ba1062a19cd3b0dd22b72a18c1f5016150be305801f013211b428e542d866a1d1c1b9542b8e821d1c3a18beea85319c411b8418a84f1344a00542588420a0c2115423839a0702a10c0b90c65507e03f807d0389507609083ec8a3b147428d541b8a5a309aa0cc0cf0ac5505e18082b4a82b091c20e54138e8a1d1c5e34919821a24640f25411886a135a581cdb90dd22c0aa07c70d0bc950362349129a2521b9c3748ad2a817151466a54099b061ba457254079b6e34563748b0095ab2b5468a54058dd22ac2a01c1df016150062a290cea7ff1d7413493fd8cda1b0c357516b8ace1c4c8b553b78eba4eda9fdc6090e5e19c4337939507d94fe630e91e495a31ba43738ad0a7ef1abc9fac53d091547069af83e1238145ae8b583eca7e713042b153f182ea17929f7c6c507d54fb63628f8ca7d734ec8519350a7d310d432e53e78b361fbc44d53e59b4a1ae467153e39b4a1bb457d5391a7220d629f0c04d013d4f7e68086ef15d94e263099388a7bb0f843ec46758eba19d439a53db809a033404f53d98c3a184c6ab53d7866a3d729eac5450c814f4e07e932ca7a318746a853cf8ce208dc26f4d118e821d0c6884bb78dce2eda9e6c3e111614eee18b93baa307182c8c15397a72e1d929e5c44d0b094f2602b8476a78f1ba455153c58dea1d243c45173866a23648b953c38dce347299ec1e126794f06065809e9e4f3c9c2c653bf8c2e1e229dec3350ea217da698c6670dea1a62625c42509be11b46254adb95b64ef43768d30a77b1ba456dcad90dca2b6a9dac7c30e9615a430b859aa6931d741ca4b6d8ad24d248a849f196da1b944f84b6d96da2a2265cccb921c127c637689f096db1ba44f64aeb8dd22baa553d3b5154e1bb45b653bb83be10229dcc3a907d54ede13492b2a76b1b943748aa4a767013c05353b1866a0d4a8c9c44123252b5637386e915a92a7e37486e7153d4ebe07e93509a2b2bf43778d14969b2a9c3778b4ca757041c9a853a7809e028245dc335274d22e645c88bb0f9e1ee49d58356a75b0c5c17053519e564d4299ec3e126794ea69d48d8f0dd634029d5c7130b154ea637386e519fd4e9e1128352a74b1c8c89d53a38a5a135a8b3d1670b154e8621d853509ad4e7e35888f4a73b09041704cb9866a32e29cdc9d127331b944e1498988061e1c4c4539791c6226486b531b879a4c6a996d32d0ed14e5608c802ca7274cbc8755391a2ea1daa9c7c6b9168d4e3635c8a528a3b309c296851ca717030c1fe45658c8615943b253898c2e35229c3c845270b1d045c05383879a381a9c0cce30dca337298bd3171b6d4dfe0f0937d87b23a029bdc1e126f30f8474053558182030c9aa537786164dce0e983faa6e305d45ca536f8ad64db604e83d517d61daa9b5c6e51af54da63728dac8aaf155c0634e718e6e39c29b3c57900594b7e96f8768a6cb1b946bf4d7d8dca35f29afc74d07c21e2a9aec1eb018d110e2218c2697d7182c47188eb06821f345f5520b8cce1d0c905535987ba319c8a688bea6af0a948ba8c668443088410984dea6ab)))) (q (q (ReplayFast.packedGroup 6 0x570c4f0416b8ee202fc05d808300fe05aaae1c0bf004a17542e3848aab8301f4040877d05cd56fe1db807d00fe0f3c0fa81c30ef6109c1948f18ab7b02f405d83faab773bf423194feab7302f405983309e2b12fc2124b8f80fa020478c83cd1e2925f61e68b8e925724ac4e982a712f91b3636693b8ab6f37cc4918518ab6b00ac014834caac708f4a5252438c0e11a49218cbe957700a42be8abb2ac612caad9c4e10c5612caad8c2e72b5f0334050433b8ce208e465f40ff867603fc1aa553387ba54cca6655ad850205caad5c2d524f1569624c95a4a90b1ce439b82690d9d4766a428b6e916b22d48ec87110d0956a62f59118ab4f4d6c357420f840e083c1a9425b840e096a3ccc7470f324ec2ab5c507019e55aaad2cf6f00ae564aad1c2fd05de3cf2ad0c2072b3f0bbc1554ccb9996041c528559d8516378a23cc50908f1566e2878ab2ab33198c9de5597a39a022a6afc6e51abd56560258842ab271ce439d8842ab23041c5b7558f866e0a9c1e4558d87722e3a9d6c3d921b6101415193ac92cb1cec1ea8964ab17169c1ae4441888217a46135589a93600b2053c04d014d530ea61802caa0b14fca8253b98eb24ee267cc60b0c0a17fc67c558786720d520f3c63f03cd56161768ec6a6974d2c4af551f8e761dc4a8f55838c26479289fc7450c1e44fa40ec74b103a1e32044c19f0072022437792509233038448c54f18f060b92022c04529e1452689b8569229155de1f2833d07853cde2b68f369fe714fc8e94cb5996a55dc7f9558181d603bc267557f8c120fb2abec39d11e132d60cf8ff2980f1cf41b087770e69097617d825c974332d460383e5174155ee18682baaaf314bc2484841a1b60f644205325874246fe13482989f2b46fc7ca4ff5992e4c946b64ff39fea06647f95577833a40ea3f0c03b05921f8491b482b8d1e20aaabac0e5026d55ce0728180aae30f3c0e1556f9da20ad2ab6c40100c555463449550a6974d2c18d556b8a5a157a19fd2bd067d55a6253928aaacf02d4061855eaacb14b4a0843c5867a0f12ab1c1d503190e361c68383016155868fc87fea69f0bcc9a7524d85ea4932aafc695040e0aaaaaec5050abd1c2e38587caaab719b435f84deaab314d421d8492a63314ac2928640a4db19b498c437780ba017c1bb524da49a49b2aabc12706cd47168e2806482c7015c0b18250aaab121ca5d9184aaa714842a4555180ae0942479c3b3048a553c1af877d11e6137aaa7c73109bd10e61d88438aa9b5304016811306c14c762b4931d0b0d10e612293cf220e137c1b1843900aa044c01647f78fee1e3272bc73d1cad228e311818123f2228aaa5c3cb2a9550c637689eaa2db0e8ca18439b873645b2aa5c39b11e1552602b94d6a95f1df43bd81210b7652ba6fbc5071bed47be8f79164904f1d3441355478bba40fa785c74d1e1645624bac1c9031906e60dc8974a3db016c8f655458d4623baa73c03301c606640c094e700c9105e0718180881b105c2068784aa6754cc42b52918bf64a42aa1cf2f054955060be8033256954fe3dd8064aa7b1b5c163867b103d54ee9628857299954e68df94ccaa6f0f64a975535874e0e3aa99d2c52a5d54c60839150aa5f0cdc1e2552d8ad2166a932c1e324ca0192a95c175252554a696283c2aa4f041c2c65525844a4e42a91c7310e460e52a90c3370bed547e2fd8784aa3b0cf41ec8372aa37490c20c52ff879a4bfa99bc791266d495601c9254aa330bcc1905497813a525aa52c3d329494ae63c992b8aa2f12c496454dd8bf25372a28c5ff28a1391602f8e44a427017490955158932544e01b8064aa23205c3dd8067000e0aaa75fc0771d7d01260249162aa1f09049004e0f87a2383aa86d13b279e1162a85c107054954261e88784aa0f01542395505860e3a52a0ac34b069219b423e8459282a52eaa81cdb70dce3462192c2e905ce0c9415d55018c264562a7fc07d0106146aa7ec07f010612eaa7dcdf312461452a7cc14907290e661c982710731530ea5d94c2a9ef04fc1ca483387ba20caa7ac469227553ce3ae826927ed53c606480a2a9df19bc22f913aa9db109426f866f08e553ae3988723072553a61ca839304ca0feaa73d1f90f6d28261e781fb141153960b48167053d538e0ed83faa9c319c411c84de8443088415d54df8392465aa5ac189022207129ecd3d9296a35daa68d4d1198136d60e681bc8af31d7c2bc4d659b6a359272bc3431cad53763148e0495831b9c56054db857e1012995c45f0ae60fb2846c75b2655416e3be81c69ee742347b9905aa9af020ca6b51138ee2444aa48c3dd0789444ea5d9112a87f1c94a1f545183125242889c577222505ae0b584ca9a9f02d4a2848bd807a22f2268cd4f09a235a2a6cc1c3038e01fc8da80eb24ee015400a94d7886a00b232ec65d0cde10d420c54d581c204da9b0c30b057546d601580270ee2465c8da80c326c20052273c44109cd20ce4198352999302d466445dba58a23642ed83c4a9a714ec2464d798e9a35e2a68cc6f07b22feaa67d197038153361ee8406a997138c28a545ba0a2100ca2d54c98bfe15fc0c494c9288612eaa64c5ff292a133c26b81892241209e9d888271af1531e0c384ce9e031d047809164a9731d74a5d8734a93f527ca5c54c586061aba2d1c433298103d61ca80f50e69) (q (ReplayFast.packedGroup 6 0x7a431e93f28c3758ac7ea81d11fae01dc0ec8fed039e3f7417d805f0ffa1a3c3ef95110d2a186ab15c1cf2c4f49847ee5625850e3f82420cabf26751c1625796251fd201ec0e78fdd2c323fb43828841255e257c0338fe71fb6001c8828695102a46ac17a8fe105a23f7a420c07b039e3f7402f80c3016a1ed43dd926323ee021c75b868f1d660bd41778fe5039a075c0e9962f1fb23f547eb85631cce177431e8185108207a2b12c4af2c49246e17e891aac4b10ec0e78fdd018603047008dff1be60d7489386952aca3f9c01b849b00ca1ed48fe92251fbe44cc2bb8d4f9da20aea382c0c3016a58647f685271fd21c1424a849b2aba3f9a382d6191fda1c143da85271fd210ec032802f006e12bc7f3835d0a0a16f46a75619839e3f740ec81db1faa43d69308fe48e0b47f405781cf1fba1c1434a922505563f7c10290f4ac2712bc1ae50f581820aea382d1f7039e3f743828fe50c363fb40ec92611fa91c160eb81d303b63f547338fed2616149c2cc95591fd1186e2938fe909a712bc6f941cfac3a03047f1827d04e23e5c7ed87050f7a1ea4b0c8fe5039e3f540e58fd9256209647ef82bd09a5073e7f1827d2c323f941788f970e0a1ef43d481cf1fda498c02d961304e23f6cb15808723ee43d4b128ff11fb2186c18d82bf21de3f7ab0cd62b23ee584c0eb81d31faa399c87a81371fe2586473a461b839607240e696271faa3f5c7338fe507be0f6409b8077030a186c8f4562b8f6a58b4382c7051fde09d44af8fda8e0b584c06180c1255e257c7f38fdb0e0a1aac55c8ff10b5e43d47ea5613abd6584c7ed562783960724b135613ac263e5c01a836900ce1ed48fb962f1fc60e0c7ea88372c5558be0eb81d32c4f589c7ea5629893a148c8f641cf83b6073cb1446018c020fb2b0fc52b0a4a14a47f68feb1fd212bcac550f5a1ea587ab16d6131f2d587eb09961eac573f5c0e49629ac4a3f62b0fcf971fca0bfcb128fd90392073c7eb8fed0a56587ab0ed6211fc143d6b0981db1fda14ac0e98fd701863e5c87a961cac4b5884b1256278a623f5ab12c0c11fc2588e7cb8fe508060bc4af58fdb26960af415f84d31fbd588613b8fe2ac3f01dcb0ad615267d43d606180b505f20bfc1798fdf1fca3f8487a81d704ee05cab0ec0771d7e4cfc2cc803715723f9a91cc8150fbe001c91c4787931e031c735830f060a3f7c7ee8fe100f208343c391aaac370bf429785351fd63fa424e8ec2ac331aac2cc802b0a7a124ab0bc1d70295585601a960689b7148421584daac2709f47f156119fc2583e1488fe2918b231409d51ad892a126c24684331fcd21a618992870a7a00940634787931e1a5c4348ff08c770c247ef807906223fc402e82eb018a030429287a1235a1dbc8fc86fd0e021b7c3c38fe91fda18ec2ec85eb1fae399c1e08184872f3fc4292869505d603142cc8481072e3f5402e80111fba0c247ef8ec90dee1c043c3825f8b4e3fb2008c05d06de388c8f4925f24d6004412f4e23801a003c7114397890e0e5ab06c079041a46aab05c40f1059214e17682bf10a64d2a886c523221958262578feaac0f3f8c1388fdaac0b0044155560381a6031ab00c197031957fe03c82f723d1483e29085230a4a3fa47f68ff101065564a82854f1fc1396617782f51fc2483c7ef481b9036095a21bc4371cb157f67008dff12be019c7ed802f042200dc01684371fcd57ee0088256abf30a3c7f155f7857e0c7aafac537088157ce1be8fe2a44f01e491355f19fbe57be71c8fd6abab05c47f155658a0a55923fdc2bf0ff5452e2f5913294eb0bbc02f8815245e081410682bd05663f7a48dc6970c9e5752486c2891fc516ce7f5869505de193c4c78061062e38046ff93750a4a148c7f88fed0a9e03744638fe5247a3f540ec85b3121a0d72327c003001e246a2a7c695039e14ec355869f1fba3fbc177898f0a9e29d40638feb01a23e5c24e8ec31fd2193cac54ec380f614849ba490d89021a548a5836904ba206e8fe890c8c9f120429d8ec28a9f1aac7ee82ef0d2a0c347ef8079041a489440a881b0e2a153c2748feb0a42562c7f4454f839e14ec24a84810c7218f43278feb0a42153c7f495ed89e24e828a5c14b229603cc35455eb84e23f8aaf4c27f1fc5579e0af8fe2abcb0a547f14cbb997654ba7afc4ab250d318e1ea8091038d2b5e3768ad698bb32d47af4bef99160f746164ba19742318c1ec8bee980b2fa465883d918b92e7eaf28b9f07ca3012af2c3e107ba2e2a5c6cba107c20f745c655e38b5a169439a55e18e0a0a82a68d49f29a1577e6ef84031bcd32466488a4b020e2cfaaeed4bb1b91531e2ff94c6abb7182c28a486d996a4062406c86d2aa501a6034880cabb30134098447980a21ce439d8478abaf01540984479886a11e2aa9c4f32aa5575617e937491ef44943f9868f026e23dc0c04183840e060aae9c0512b25302e2b58c0b0bbd574631b816b018d570e07b818c97872f0c61a83d91925543e2e985c70c61274e00e802b08ed27360f0917c933304b4ae8498f938a3c64358898f0482109423189d30dce26624c7c98f2b861ac435b950f139957461e98609283d573e08f941eab9b0e7c67e55cb848a49b28a6d0e1229a436a788c07d01023c42ae4c60708d253faae3c22524d93e567ca92c0ab8b020c03e8518ab87) (ReplayFast.packedGroup 6 0x31c012898f1fde1a8c258892292c301cc18b81c92bd23fbc4c78961018d330e17695f6901b00dc40640739fc201cc75f480d893220321c3c0c7004a1232039d5e5070e263c0e4869700e63fc21c3d21b1fe2263c0e483871fba399c26680c71fbe0c1403c92251fca49acb0f8eb2870f46b490d8ff1131e07249ad851f0606263c22081c9132214ec29a848508fe3fac7f68fe9070e00bc6619120870f01ecaea8f970606263c0e489911fd6127402d8e011bfe019440687bd0f7e498c7f386f10e2a1aec40785490cee3f6427884710b1e4c1430d8fe508260e1c1fa51adabca486c7f881c91cce13347ef922523fa1ed4aea8f97235a57547cb8065006e3f9c21984a90919399eaea8e671f2d486e4c781c900e70c1c0394ec3805a10cc21d8fe71fd23a0e24b955292c33f8429e85351fe23fa44b0821104323f6c73e8fde92c314d47f4853d1fe21104b16849d00b601ec179851f112647b4741802f08664482486c9ad121a169c7f39559006e20347f4490d892a12747f786a31c990e0e0ef83691fc211040e495f31fca100c4b08fe307060e141bd8fd52bfa243476c49619fca3f7c03f8fd7078225841d380b08b671504177805b0d2a3b0c3278fe90fbe16cc2928fef0d3e3fc2903c69f11de4a1c367843f0831391610382ef1c893d7e2198f5e9d7f583c7f74e3782de3f8a711c1c90f6a016c4c780c706222c147f84957880607a20e7c0db039d231671181c9118a0c1c4ab4e238882008c00c8025131e3fbc34f84b1234923167ec8f971fc223147ee8e231f2e2104b114e239f2e23147ee851f0d561c22462c84103924cc491e836907fe3f92420c31106263f7491e8fe4892714dcad44441abce3f5402e92071c0237fc46284930d2a11044208fdd0d563fc453a8fd700ee4a6c3d486f71c463f94b108fe12a320f843804e23892621047ee8267118a0da40e483fe94eb03dc07c93049083579c7ea88c506de3f9490384930d2a1104420836903923f8c53a8fe1081e0fd253ad2070882124c34a92271fbe579c7ea88c506de3f941b48a751c4601dc20095ee9c4729d4190800f243620a2420c30b244e3f7a220c8410882147c24986952bce3f5490380df00524cec24a848b0b3204dc89295111fba1aacb0f8ff08883018428f88c506d2579c7ea80df0f6a47dc8fe81370b3238dc7f585210a4a148c9078fe91fe23fb42208fdd06de388c7f28fe32c16037271bc0290a3e037caf38fd50f6a47dc09b85991c6d388e2498695118a579c7ea81c906de48947f28e6b1fbd124e0148e23091a58240148e230926097c0148e23091a148c75f84b71f2d3afe0148e23091a125424985992bce3f5490380df026e397489280032a7d388eaf38fd5240e037c28f85351fd201ec72e852f1fd6579c7ea805d0a3e481c29a8fe900f61f7c3da80290b32123c25484b71fce54547cb48c5918a579c7ea851f01be481c29a8fe900f6484a462d5e71faa481c01481c927e6122c24685990d2a388c7f58ebf1f2e4ab413388c51fb93afe01493f3091615ec2cc848d2bce3f5406f85a71fda04e489286952bce3f549038e011bfe54447ee93050d5603dc7f88fd70a563afa711c02927e6122c12f802927e6123434a848b0af61664af38fd5240e037c7008dff0a46497c03b8e231fae3f7407b9304a7e757e489287bb096e3e5c25484b527e63f9aaa2d5451fdd1106af380270a4a148c7f88fed1cea0d2c8a5844101f557e6af38fd501be04d2af2d6211fb94fce9578feea6eb0dbc12b53058d4e1ab439a52ad804203548e55207a40e4ab47f882f32c394ab629e920705d64c12903c2eb1fba0bf47f892070e0d4a0e2cc8ab8a40f3f7417e853d1fe1396617e8ff1039214cc72c4e678d2e586a661c6951986098c7ee4cc3840a008c0e482fd198601e403d8fdf1fd20c0410985351fb6580c7cb8e45855647f43da895e99870bf429282051029246e29285291fd6481c7f4490d81be0014733960100c5186e29282ff23d1073e1839282839321040e484950c363fac0e78fdd0186126424e8fe71fde23bc55c89ad0d2a1a7c2cc85af1fda3fc47ea93f305fa004475f8fe503a63f5a0e4c61b1fd607242918fed121a58647cb490d8c363fac0e485211fd2148c7f684b72b1507260e48841abaa3e5a0e4c1c91fb2186c7f596191fda095699d87bf0e2a203a0e4c255039e3f740b681c9039a3e5c7eb8fe500ee0bec9ba42558d2a09547cb84b70c363fac0e78fdd018612342488df3086610f42cc8fe90a2e01ec74181451faa39147f281d303b63f5c1b88fed0bba330a12ac6950186095448d848d1be610cc7f48fe700f6243212ac1cf1fba0bec12a8fe5108258ba48dc695039e3f7425a84a91fde3f9c48d80371fe247b403c807b1fbe4ab47f4490d806e47b2382c5c10ac5186e3828fe10c3657e47cb4705839e186c7cb8705121a0c5c0b882988e0b186caf28f968c37073c7ee805f0e0a3fbc30d8fe503ae074c0ed8fd51fae399c7f6807709624fccb08912526163f8c2cc829125163f847f382ef2c4b00dc90256118e0a3fbc30d8fe503b63fb40e984b127e63f5c03b81cf1fba017c3dd895f1fb6584476353f38a56149c7f893f31fd158460e78fdd05de589230dc7051fde186cb0853f388764a1a30dd62b1faa072c7ec87051fde030c05a84030c36))) (q (ReplayFast.packedGroup 6 0x49b210cc3131d31072628493e8837f0dbc0be8ae704b9052e1e78422827704ec84782c520c104ee16482c120b901ce3bd905a8023074c6da400f99b63384673400d8a123b52002c0051fba58840068fe0800b3f8c00282fb1fca0bf47f88e591fd60bbc7f095d51f2e38dc7ec800f1fb6257c3df871505223fbc24e80112c16203c7f64011800a579c7ea95d51f2e00440078fdb12be1ed48fe91f705f63f9405c8e011bfe0da41c083790276096c2cc869528a9003e00282ef05063f82006c00505e23f941768fdf05e63fc41778fdd2be643ba002c011001a001473f920f0a46097a002c00d2baa052c00880dd001e3fa47ec95e71faa3e5c0df8fdd000a1ed48fb91fd095e0d746f985990d2a5814985400fabce3f54aea85290a4e003a002cfd9037e3f74af38fd52baa3e5c0a5801101ba019c03984af000a3f9c882928b0d2a1664a889125261506feb0395d51f2e052c7f081bf002202dc0e4895f0f7a1ea410c8fdf2562214c7f242198f7a1ea40a58fe1063e084615e84ee829706fc00695e71faa004405b95d51f2e072406d891b1fd63fc4291814b1fda3f747f1960b21e906fe00695e71faa57547cb8369037e2b8c7ee41bf802257547cb814b1fd639fc06d8fd925c20e0a0a5d5d51f2e148c2928fed1fe21aac486400f9fe223147f6400d801e052c7ee800d2baa58547cb400dabce3f5400880b72baa3e5c22081c91c0237fc03c807b00ee000c0068fdf1fd23f5c03382191d4a1ed4159919723ee179c09a8c63081a22020a5c14b1fc2084420081bf2baa3e5c03380030561084600782110563052c7f095e71faa004405c95d51f2e016c3ef91e9240a10443da926b000e166499d82ab092a1a542484211abce3f54aea8f9700f201dc7ef8fd724b62b8a0a5c00f2bce3f54aea8f9715c63f8c1b4840f029601e403b95f08297579c7ea8011017257547cb805b240a001401b8e5d25063f9a007d5e71faa57547cb8fe52c4e5874aea8f972bce3f547f296272baa3e5c02d800f0fbe1ed40398fe7029600bc01a8fdb0422004405984411ccd052eaea8f9700b6003c9024073abaa3e5c01b814a801f3f94af38fd50006003c0398fdb02961ed48fe93752bd63f720a5d5d500ce3e5a039c07b1fd2003418b95e71faa3f9400895d51f2e08941588fd91cfe052c7ee836f252a01cc40b829b1fce449425e81390b320d720a5c0111fca052c1588fd91cfe57547cb80791fbe000c86c86951fc609fc7f7849d00ca1ed43de87d70f521bc435583210d7a3fc4380937912b50ac6aea8f9700ee3f5c0018441039258044d7414babce3f547f295d51f2e11041b4814b1fba0ac403c807b001a3f7c7f4821906123f9caa483111fb50e5e3268492862304d455f895e86130ac4006800306d2579c7ea80112baa3e5c1848fe101b63fac24c8ed900c90c2615880771fae00341b495e71faa0044aea8f97088207241848e7f1fb2100cb0092c286130da4af38fd523d657547cb87b52a290ac61b495d51f2e016c3ef91e90f6a1ff490e8309056254547f34309abce3f54008844103923fac73f80db1fb23f8429884031fae58040f142b1abaa3e5c00880b9016611047008dff1fc60dec1c282b11fb600d48f6849d2a890ac610884368297579c7ea8fe52baa49847cb4073806e545424c91ed0f6a003c8fe8256802300447f5830900e6052c7ee82ef2baa3e5c1588fe7006e12648f6864f00f61a547f48df30b8a5562158c2b11fbe02040088feb061201cc0a58fdd05de57547cb805b039210cc18891e900f63fa429a8e6b018e3f941868ff109a61a541cb864f0a9f12541ae44d380f63fa429a814b1fba23bc4e586971fdd0c461588fdf010200447f580730392134c188848d1cd6031c2458fe5061a0e5a188c4d30a6a3fa403d854f091e1a54188454f80e6052c7ee82ef2baa3e5c02d83090a6a3fa403d922f057a03141588fdf1c0237fc2d285ad2add0ac60088feb061201cc0a58fdd05de57547cb805b039201e410692271d9247a434a88230dee498ca8a8fe70866134c6f991a1091a3fa47f880c50dbe4d3c15886ff08020f744428fe489a757547cb80111fd6498ca8a84a91fcd00460088fe900f60c44039814b1fba0bbc0088fe900f657547cb805b06121a5488296251fcd0c46184807302963f7417795d51f2e016c91c401189a61a54257814b00e60c447f283091fba0bbc1ae8599002216bc7ea43118a5e0c24039814b1fba072473587871fbe3fbc2588df30d2a5832184d5e71faa01ccaea8f970392587c7f883091fda148c2938feb1fd221048fd4309ac3e3fc4af38fd500e657544d685a71fce0c247f584af118a153c7484309abaa3e5c01b807302963f74290849900ca3fa43da85b32ab1052eaf4814b12c201cc75f8feb06123f7caea8f971fde127466182671fb637cc711414b92c20c447f880731d7e3fac29283091fbe01e41878fe505d602f4aea8f970882072424a8cc31fb6084425a8fef1d863fb44868695090209ac0a5863b1fa93b0eaea8f9700b61104b1487df005e21e47614cc3806a01943de87a919853afe4b083091fbe0c447f880732baa3e5caf48fef2bd63f6c4328cc30dbe20a47f492632aca4abc7f34e23842257547cb896105d6031405e84411fd2388c9578fe700ae399e219802c92c325847f581c90a5e) (q (ReplayFast.packedGroup 6 0x35b436d83e5186e30f46088613284e305a36dc78d2a02193a2d0c7450db61d9462988e111d6439444787cd0ede236498086170fb216841b7908a91b32eb45ec8bb5118b185c9ea48918d620d74245853b17a61b843a286db0eca2384872876f17ae311c872936510eb0f943ec476f9a96361c5ea8c450dfb0f948ac46e1a5f2359a36dc7450ada183c8f787648ccb16ec2e6835d091e122c29d8431043e0d24398872704364fdc33285cf0d861b6c6db93f5091614ec1998d6b0dc21d4c5fb46db8b9e2f4c6be8d848ccb173c2e58d9b0dca1b0c6c944d18e8e1d045e74431a136172c2e685bb0b9e122c05f941d09a219943a284310a7603149fa833317f6426c2e585cd0b76173c24580bf283a134433284310666367c2b687450c3a166c44887c31132236447e91e50db64352332c4311aaa122c29d88b306ba19943098d6c8ccb3344a138cf522824be2218cd6706ba122c29d8bd3091e1a5428f88b3066636642b687450c1e166c44887c30fde226446c88eb11fa22bc86b89a708621d94320866519ca1ae49ea8da92282345a332d179277e0bfc43a86fd0a8a1dbc4c687a089a3123c34a848b0a3e160426889d71a7a27546cd8dbb0ada183c3a5859b0f8623f43ec93bf05fe3d5a268c35d091614ec5e988b3066613442b688c5175236d43a58f370b36341444891410cca364a462c35d1166122c05f853b09a203149fa8cd30e661d2c5e694bb118a4f0a669c33317f70aec37044d197a6355c26891411abd2f365e6875317f51b862b6860f0b36224444c88d921ae1b6c370909c89a313446b78cd319ee4f64a004f378ada4f9c79b509b8b761734245835d0a76172c84d8bd31ae9426e2dd85cd28720d74245853b17a603149fa88b3213645049b58d82a1372f4c62990cf21a2360c36f82bb213550e62dd85cd09160d7429d8bd30b96193a6c6d3d91b19507608a81250059424e06c9092a77f1d2c9df4abb89c62aeaa0bc3cd2b19502e2928548a52b009c94a528b8e5e4a2a0adc4af02b5136e27984daa7e712744b852398e3648e29f4c0db1fe109261e8824888b7181c22d539d8bf256ca9bac3b12ac54d9e3c895bca6c701f49b1535b806201926fbc52d1bed105e0cc84169acb1d8c6b24bd38bf62f4a8e3c1d1238d23ce36488f2a66314f43b8913323a60052961c0cf2b354ab60ef945a81eb0d2c07a4325879a0c9294ac01b29914a2e2be943ea4eb1ddca6c52718bfa532a6b2c7411ac919d61a4867482b714bc0ad47eb8fd6535292fc35d2516146292dd5e1053d17ae25388a68aaf17ac2ab516380a6458a4c1d21d24d657ec4c1524d87aa505a735c52d2ab910560e98e6a8817102c20a8784861b0c345c852398e461cc43948dcca44f180c2aa84630a29486ea6692b722c9483e32085df0a821324aed4beb8ad22faa902c7ed06e5385e30b93dd1c2e45828fdc8e3258a0f128f8c4b5250d47be470888f0b353a961e78ea4a3d707847ca495b8d96256a7bccf790ec946de07e9460a35b19b465f51a188c6461e3659308a2f71b2c7cb515586ba1452890c25d153d444e39c90f2a1eb07dc88050ef87b20f140cc8e80a12714cc10c508f846e2582830c17b07ba3b9a82ec3cd06524e720d0c1070341416e6c5817b15354046849901105824292802cdb10dea36da800c5fd09c6117428d4ff980ea016c8f84ff18a66158a7f7d26b10522a1a526cc93020e29327f6c07924e13faeada89589fd31dc48db4fe784a60c5c14c4fe5866e0d5a7f1c6c9239d3f86187826c9fbf08349264fdd83fa3f527edc33d11b135a62fe91028e1700f4228870b011534f66b485bb1a793c2e78588f911fe20c496287d3054a53348a194909e873d0c8b24fd98daa54a212fc25f0d5d3f5e1ee87d899db5194666844b19d93f5619784269f871ce498a91129f2f118c2124ee7a2f223e49628899230d3b660c6819303aa12ca76ac08505823dca766c031007600f47e14ec992b2122a761c02700564f7c62584769d7f1b149dc4ea587463b9a73bc5271ced3a660e1804d03813a4e02d92749cff02cc05d82029ccf09848c24e5981de4d9a72bc3a704ca0fc4a534e37a27619bc28e4e238686395ca374e018dd61b9c6d44dff97ea092c20c4de581d6063a6e8c04d014137364ac848e9b6b173c6d04ce18dce346a220c24b0f0611046f2836499b7527c5fd48ab8c2622aa661c6131d9a1782629d40b19f52ea69ec8da0801f003c5d486b90d6e368a5d4d47f1b552b8e03886c705410ae601582b8935f0ec4a52496197ea10724add50d279e2fd422c943892374ec48aa935e921b0f44a608364918b11ac9394885879637321cdc3cb2a96014c1cd439f86860e7c091836291030d0c1cf8ca090a70e9ca53484187aa0702411c343073e46123ebc7411b151e1e1e88dd08e030f4411e957c8dff020c29b8e92827704ec8028ff9057e400237bc6131aa91a5e3078d6c8c9f35d4a2f8d8a8c77365c3098db28aaf07542ab45e78e4a1ccc1c945b38f260f3c629459580ea0bb4160922e89a7169c29d831089270bd4913445f820e45ec2c6444188be11bc2ca94b0886f1cf4a844411a52e0fea207c3d317511036304941c870711148f74381844a32fa1bcd48702e50c460ed863884930924097836486131dec28a851b0563033c04f425f8e621c8c1c8425d8482) (ReplayFast.packedGroup 6 0x1cbc51dc14901f528de5148358946b170c63947c982f615ac3e483c4944b05ec77340bd817a52ec5124a11960e28440838b8494532cac51b81071869218602b868910c120ae119823f00590c6e18d882b03d128963af92032bb9288e34e88ee90b3101c42b8859106223945f94a1ba6a22ff250bcb1b25262c22419c3d907891fb69c78b7a8edb31ec2248c748c5b0784a66447b8e620d2ca2242018b8a080222fca97275634fa195c44d08bd080623d878307aa2e7c100862f0c5a18a43f6875f0aee53f41e683a729d20cac95083cd07aa1e0c55d94bb17a2026c11f82e288f71fb41d385bb040211ec3c183d5173e18bc30687ed0ebe2ed42bb94fd07a20f34a7487312b860d241a58ef50eda111421a95d72a92535c7e184df00961ac40b981df1066285c6128a5f08be33ba50bca17143630549d58a28942f285c63c4a1ba436241653093ab19e11db639882010c5218341ea87ed176a15dc3c194fd07a20f343c087770efa106411288a5049a52ec89d90010d621db4419cb2d163a2d4c9298b508edb0ccca1b8d1d1a0a309452f8c8503c220ca23dc78307aa16ec2bb847b005219bc55d85a10d9237a223dc3d504021e0c5cf862f0fda1d7c2bb94fd079a11eca5d83a929d111ee3c183d5173e080431787ed0ebe15dc1e6801b049a168423d873129d2510c3b6846d0849080610087830fda241425a825d21fd285e9d58a3a920b15dc3c184b3087653f43bb89051caa480412694ba920b15dc3c184b30a6a10ec24684a9261108062e289050fda0f543c18e0513b608041c7826921fd284e9c3898c920b1fb41ea85bb07a22412506cb65140e078459b490797de34da482c3a925aa2eac37293eb1b6d08063f683d50f0638144ed875f079a4dcc0e9830f2b86080247fc6e518c91fb62dd83d507a20f344828907141a1fb41ec83dd144a2f0c083935119b6170c5d8845f088a113499c89d48fdb170451a8907079a0f441ea85bb120a1fb447f8a17177e284c2e38d2c942f0f542dd8907146a1fb447f83cd07a224140f08a170b8e284c53548ff9a5e078453647ed946a283448383cd07a20f542dd89050bb216643f685c711fe041c0f093511b4123fe19b8a9d144a4d4478390e1228647ea3f6ca35141a241c1e683d107aa16ec48285770bb216643c18a1b03c21fb4a978175099e183460885c72312288a3f6c2bd079a0f441ea85bb120a283419b89070b32211447287ed0b8e459451147eda58a215c3e888ff108a1fb48a38d7922724d7c1aa840529aa0bf45ea4a1b866e17642cc8a1b1822183470281752a6e21143e891470fda23fc1aa8d7926be14ac3f54a1b9436041c9a885c717bd28d61e683d107aa16ec4828a0d066e241c2bb85d90b321e0c203885710b620c496287cd06aa54bc0ba94dd099e18343218a35020e2a146088a1a946b34bc6088bbe941b241c1e683d107aa16ec4828a0d163227dc2e08b1103c2171c90d8b16946315dc97782030c5e133a506c907079a0f441ea85bb120a0f645068e811426283c0f085c116d528361e88a0d0b8e2dfa506c907079a0f441ea85bb120a0cf43c185c70b822da450681e123d6183470281752a765242483c3cd07a2241c51885c7167d28c61e883cd120e2c245a083d50b762414509c74d07ca1e0c8c487690c1a238c70292c52a55241e1e683d107aa16ec48283370b8e241c6608ba71922527c509860d1809284e1e685bb07aa0f446488ba7066e1e0c702817523220f12483c3cd07a20f542dd89050f0615dc4838a1327562e62483c7470ed2485c47188e1149a4b1487283e52526269c8ac4905920a2ff458d8a27020e171c9a88c0c920b17044828b2b13f22c8c58383e103c23a042e38b28920b16642e389071462041c4824a31a6a2314451a8c6e920f241c5c24905945628444828a30946b2e4c19a874d267a3d7451a4b93970a4d445c94907986a30cc515937b1855241619a8107146e241c51a890507c23c1c87494d50df21bec90f4c37986228cc0838b2698230f6419e8f0b258128c65188107185d30168b4915897f730b4a988a2e97c34da46dc4bd997ca1b945f84bd5a4661fa25e8cc0925c20e3a5e7c2fb05ee41d2195c323065657425dac5bb17692f366ce92f715312ed62e38bb4903f0bb440f4bc9833253325dacbb517921b9c1ea93ea97931b9c6db4bc5888a117a1abcf2306ad2ed637383d116ed2ece1ee9188975b290c0838c8a97572a2c5b78d33275636aa5cfc5ab13b638124ebcd3727562a3a4eacb9f1809269e0ba8c68931b0f74a9748d9964a30b451793ab18b52246393871f0e5a1ccc6a7476fa71a2a2a368c3c5078655d4573922481e703ccb0b46658e621c9c39687331da24b84abd86ae8b433b6425d443181ee064a10dc7310e4e0ccc2e585cd0b760d74245848f0a762f4c218821b06924fdc35886650b42504c368876f17a22f8436d946718cd1dbe2e585bb0b9a10c41a4821b0cca16846cf83330b9616ec2e6835d091614ec5e9843106921cc4393848f04364fdc35886650b421b44a098c6711c2223c36d8c4107ca193c8c446db8ada18742cd46d1a826354c6a38d5918722f1c63383e511c623d487586d10bb516863988727091e4fdc358835d091614ec5e988b3112245042d084d10eca238487286db178a2eac5e48bcf1766184ca1346db97a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x497444b85c1242e1c343eb817b172a179436c8d98855b0a943e788ed106a1e948b2905b25f90836087810500160a943e788ed034a1d8c1ea85bb26a21dac8bf86b914ce09744fc41a58b76043c082800b041a0a9441a87a5034a08041ea83c1139a0ab21e0c105021e0f549a88a68855b4d44152883110ae298c3168d26841b08041e683d5034a043c00581050b764d44152882f24ba225c19b8c87147a05ec1e141a5834a17041e68ca6834b043c0058337020a08040d2820d02f60ab2106c10f020a002c15288350f7208342e0820107aa294453885b714ca15ac2c58445230d0696087810500160a94417925d0b820f544c683c1034a2a121e0c10f020a002c19b8201055b1f5c7ae4231828e0e9c6e441a5821e041400582a5105e49744c688350f4a225c10685c1034a021466c85b7046213f459d8d2e8463043c082800b054a20bc92e8337131a225c10083d50b6e24143c184631c6e146c35884c9281e45da106c10f001604142e0820107aa0f341068ca314f635c40bd82a5105e49744c68d94841b1b942e08d98827348dc9118a868017170462781390b76041408783d526a2002c51541398b76043c08283cd1435002e0f0800b08124b7c42b870f2371002e09c800b265a1d04636400b83c22164178867f041a1da43878355106a1e943e681a7170e458432285230a06488400587e0841b238c47587e710621f340d395870c8a140c3f0413983c2216417882bd0ed64e4447188eb0fce1f340d391610c8a00ec291850312f21a2a087c1050b8208041e883cd021e04e45918b1b164208342dd8b1e841b07845ff8de1165504e61e885c116ce043c10083d1079a04e459981e1144904e608785c104020f441e6810502f604e40f0820d0b762cbc799914f22b508360f08613168104e68be87f9110e3ccc09c85bb165d04e62dd88d8821f0f441ea8a0a820b16ec2e0820107a20f5415683cd041a1e0c082898f128224fc49c890302f6242a082c5e3028e0f44156820107aa08340878599079a0e9c218810503be05b4118813902f628945994139a05e3ebc0708139006620f2118c2ad07a2170410083d5041a0f344fd8a051406177c507410587aa08042f183a70862051c15683d10b8a16ec08780fd0b3205cc0358105046228044fe8a030ad61e9c3b78a070ed60904471834124de1114513841884630af465a819905b20b7c8179041207a038409c803f04122542082c5e3028e03f41d3817307aa080421883d10b760ab41e6820d021e166415e90312076038409c87e309da18941e083d710da05ec65a8b3316aa2d0c16f8bb9020a1ae4118904a90db0ab41e883cd07aa27ec4fe876f17710f0681880e1207603f4829838f078209cc827904b05b200fc436810a886310c48de81d31941289690d8b6292171dac47187e7068222649378b3b1df2111427c84c916822d4c5c180850a3523665ad83dd162e28922f1c2ad021e0f441ea89f70b762c2c1008b0f079a17045848b1103c208340bd856b19862c62156c5bb05590f0e1e4890b11b2178a156c3cd055a0f0c647490b8db2323246cc61319250f0e1e6820107aa0ab40838a3f0ad6242c10683370786089446c86b10ed6238c1a0926f088a10643368a472416291246cc4252402137c2228a450cc21d0c30f43c3879a08041ea82ad020e28fc4858677041a1d8c95388350f9e1ee4476926f0ed61da422288d90e860f0c522490b855a08041ea83cd121616040838bad147e15ac3d385c51471242e2dd83cd055a323a26ac3dd1539117e88f8d3a855b171415643c38d8227e2156c20d066e08041ea85bb055a1354083810308be0f745d991650c32284c2ef88e311da01dc0c0890b258a1f4c3f983c32b0a4b2a22fca5514f215ac3d38a8f08be1adc12e8a9288bf15ac3b5934111c608941a0926f088a1064336845f24162a4a3d3c6b90f4e4f2a513ca4d17e927e61ea83d1175523663b783d514a51dbe1ea86b7152209743b744d5855a16ec106820107aa13545318a6d0bbf184c5d944d5841a0ab42dd81e12436350a156c5bb041a170410083d5055a1354690817b14c913562e085bb07aa332c100820d066e041c538856b09aa1dac471834124de4d0422282250d0629ec20c8a7f0cda482c53e44d58d721adc53d825d14f90ab62e083d5041a284c156810715090ab610685c10b76284c697420d8b760f441ea8c36821f13542c083cd07a20f54087820d0b82177c08382ad1645177e2c0820107aa1d8c1e88a2d13f244f42b58cb9088a1a0c8b9822511b2198420c44d587aa043c26a85bb145513561e683d107aa043c10685c10b7630ac156c1e126f228a2106ca271636041c2dd8bfc821f08041e683d5021e1d1c1e8820d055a28fc4fd856b197245cc3b482250cf619844718a43068237f420c42ad820e2cf2106c3cd021e16ec647410f867a1d1c2cc82bd07b22c748708e811e0e238c47088ed01c25354962889910721f4c3f187e921b60f141b98405248e13b43d480790332450c17a820d1cba0ab426a85df0ad657dc65c810e963b16641ec833d21c23a0478388e311da0384a6a92c50fa6487486d83c5080a200403c82ed0332450c72e861103c92c5e5ab861316a91b463688372960f0c4c1fd4a9d880e4adc6334a978dce2d3a535cc6514c31b9c6114a5f8052007c0984a4d8e62) (q (ReplayFast.packedGroup 6 0x2bd65458d3327562dba579ce5902264a32564c3b714fd2a4e0cc9170950f0f54542c09d0c16070a1e2c3e521ca49748ac860d078a05d4948414b8f2607ec0a54a7f8f263d92249c3e5067a1d042f190e111c6238471692c5107214acabb849306e510de30184369497182c5254a7d876e25f2492c127124929e61918e3294eb02dc8874a6d94da29c653884f709e6401a538d0b10a024022536d00b217613ec8594a67844a2952532d3b122a20894531c0fd14ab38a49dd89fa948b0f545224379851a0de2528c1d3284529361978b78915f515c45787451701187e2b4874f0cc6187a525c3d5013a525c0e284c927e1291e1e68329106a05942134a45813a0b9a521c6e519c529061e68426947f0334198444f999e113c66f4a3d876e02c208bc129022d28e601394de946b0ebc1e5879303fe1082515c24b05d128a63018d72944f1e4c1e79240881f04b420787332afd2896825906b0c7e41a250dcfb91f9618fc7e44a058ad2187a2fdc5fb1bb127f61ec94db21b527ee1ea8dee92f30f64203495380aa5122492ce0b110a3e041a3892528d9249e57986ef1a112496705873308b64a82410c3b71fb91e5e1e090ca8d5b0c2c44846a7824e18be1d7883484fb11a4303924484631c8c20e418b869608c206fc4f71005011e3cb80df03160d7424590fd0a76011c39d87370ef21dfc28a89e721ea175a023c18b091614ec355827906ba25e487e806b04c6037c03e802d04fa1a9c35687970502011c53a862f104205b44fd85d72bb60fac022877b108120861ae86ad21fa1e5c14089e70a2a1dec30383eb0bad18be31787ed92a6279a317c1f722021814277c77d0381062e06f827900da1e5c244818b0e0a13bc13995db25c2011408282e089df09cc4f3927915920b8e97082e0831701ac131848901be01f40368267018e00b4899857b0bc218bca6385fd13cd037e131826704f201b4035827d0d560a0413989fd0916249c01680c701be44cc0c5862f1d75037e139827913fa122c06f893f09dd037e35686a704fa01ac13982810d5609e44fe848b0b8e249c131802d0af628143cb943b05c6037c09d892514361fb435c8821159d286e1718af320ce40447b982bf143524961398797050250ec4fe848b0b8e24946d54a1b8dbe427a492c2730f2e0a04a1d827d13fa122c2e386ab0d4e1ab4035827904c6249c06f813b005a15ec50287ed05c62c04410c22920cd04ee9f28db681bf0b8c01680df027642dc8079091254642f483690c7124a10ac4104a058226530460349278102020c4934a0380fe4c42500c71d0e3e03ea4fec797050209cc29785352876145c95049fb8e76086c86f930493f314949a749878ef21e042134979815a00524a0c5250a5614a4867479784fa0574256804b08660a0413987971282520424680bf018a09b42dd8ec292a30afc7fb4941895a1e5c025959308660a041398867128202fc29a8263005a507486f821b260a03ec6558014928310cc43385bb0915249e4c782e302764a8c493493f820a0ba2433d20108ed1e5e02584ad04c2564c2198269234a0d2c01094812bba09e4435831d0af219842bd848d1d0a111412980610b76059c2e385c1126203ec4f28175127e1e5c69c8d810c76512a3cbc9410d6e1d0c251869b0f2e219a4a0cd9d1a823624a2586131b7924fe66a8ccd19ae512c3098ce89273549c083835689cf17a429b84e69217149495544d18e8a1342481c52109ee151c95f808c87db437c1f645798af2530a2bfc57f120524160fb86051081240e2be802c91b3447454a48d3a54a575c20c48ab8e9222aa44bc6c92771224e2898ab290b3216463b4385870a1cd2436cc59195a476c6d6485999ce33a45a39359182521166c88d5d0c2e36b241ac3d11ef91f8699a8d988faf13bc8e483908a7314e426b47a78afe03ea3b7c0770fbd1db60e995c28e1f02d406185628e1b4f446ca46d98e76234a2f1d0e121ce4d7a023c0472b1117860c5862f1c09177e29288928b8706f48d491c68b73276c822458b80f20bb48f443c381b6158a1e0d0051b790cae39387310d5d083628c927d0a29080604e851c834b2bf457a41a1844a4a9a087c34b07d104162e383d500162a642e0800b0402171c0d2820d034231440828d7702f6041ca85882f106a49743d2810e8343068400585c7040236220d0c1a10016171c0bd8c6a85ef041c79941a1841a0bdc08381a503c2002c10085c703421fe48a388871e66542c62442f7834a078400582010b8e16ec6928c3302f6002c2e381a518660834a998d44834b083400585c104020f541e68783034a300c64c8a41195205ec2dc8c890b86542c083856b105e20d444b87a50f722cec5cb858b09920214222851b0ed9069610083cd07aa083400581a5193e28fc60085b9190e0bdc64d832b14690bde0d28201079a0f540058c9f0b72321c6008a3f041a2f1499c41a580160f3465e83cd034a16e464741a5841a002c1ea83d1079a0af40d285c7181a05ec52541a58b8e15ac2c08c0d130e32440d28f332a5e2e54441888d05ee225c3e785e116763f9430886d9055b08247f6420d8b8e0f440058b7a834b21144438f32821f263497e8da0820b16ec696400b841a0694087800b020a3d6c35b86b9055a0f3465942ad879a0974656420d87aa0804082810f0016083415682a5105e) (ReplayFast.packedGroup 6 0x23b43e985e30a5648bc2ac418988923422005c00b009319f46d6400ba7c60af42cc85a1001601248b288e311c223b441890e510721f4c65692c10bc614ac2ac82f3063e20a490e8189128a250c9174189a2a253546bc404983422f92005c00b0eb606844c786b1076e0ca453f8d9116de2f94699833522ca23849d590e510722a2c0fa80b1130e109c1eb877321d250b478095010de6094c0998d7b090e0cac14f8299031215dc0244b7fa24a53525bcc6730d5d2d9663086b718252d561ea8bbc965f4d740e34b178cda10cc9fb437d85420df414d49b588d20e0e4b086b7070525866878dae903b2c9c5be8b17167917865a386b716e9119e8c3912887072d9467141a1870617340d044398aea2d8a0d0c43903421adc6748ce30dea33441c18afd0b96335a0d0c9b5070606846d7846708d2343a233c9b503422d541208b50887316ec1c1c1a10706178459786b7087225840d0838308ce118c596898f0d62091440e496183420e0c2f08b2f0d6e10e48c3896107062dae5bb8b698dd22aa24b0c98f0d62091458495cd0226258221cc98f0d6210e45a34b2f931e1ac421c8b74903b573426f811317e9062608881888bc306842f093ff0d621d74134853d23a6263ca0a92b28bc30684358866d0bc22cbca79447b8c0a15421c1c9b50bc2068423d83831a721adc6668b6908bd0e0e1c18db30d6e17446744383903a17441c14b69aab2489a1c1c6b719a20e0c6714b658dce331a1c1c1a10d621ba41c18ace903b358c0d086b116a20e0e1208383084915463c9914488f726d42f0847b1a56350c69d933316c911ee4da81a108f636cc6dc86b719d22c0c37391a11a3511ee1d385e1136a522c0d0898f0d622da45b5807108f644a44ad813f0aa24c0c1eb94ea8aa315446b3881d1b31154637a90e888f70e9ca4581a10e72263c3588f972342118c9e7847b12b60894123913b027e1cbc394872307320e541328b790aa2074c9e980fa96f35564a2a95db0a2e02e404f4b6b8d6e335c6688ce30dea2bf25b4c5e1291606843588d631b2e185c5a88241084a11148a449b58342263c9ff89b5269a14f406383070d621d74134866d131e0e9c3158299165e2d8a5b2cafd1a3d2d5e122957c965b2cb45a74931a7562a422f0c5c5034217841208b5716a21adc31dcce30dd22b3a2f0c5c5074e051c0d086b109be53ac1eb8b570b8219bc3988729084a4f3c3af8739131e2d94498802d0bc218ec35b8cd719d251cc66a463b9b66360431d91888bc3068435884df0e6250f413283a7028e53ac3948739131e17f44f285e1018e01b4150840b25992d96358842500d6015415091e302e52d5e39c866d27fe121c99894ad16ad2d8e123823700592d5e4c786b124da4f3c123802c96ab1ac42124b538cde19c408d4b519b5e1ba457c4b4d99c236e25a1c66d1e7507c60f88172967f2fd489d4b2f886644ea21cc34308712cb63738b76960f074c5834b2988ba44ea591c42508ba312a590c61722c12c7e4c786b129de11a413e913b0ce2507258ec9230a2d080e05c80c304052c6657b86ef1a19207630b8569103a385470d80fd026647522fcc5f90f092b6630b8b4c954b2a949d58ad88e1b1c346b84a13816a514a436c73b21be52e23fbcddd11f11ece7008d0c825f0414173411b825e046a31cc63903aa12ea3d3d35d023a05ca3c4c7410c262d3233ec6b919d119ae8b293b511d519a60ed80c68433171400741a183421ae49c085c5043117ce3728d3a832703ac0c945a18d724e0210cc1a10d6608643b1800f1ac61acc87188e3068216842e68d388433068435c82192701168633e913689cb1b946b342198eba09a41d3862b131e11f4358807116320a720d0c1a10b821d8c10c85f28237046c016421989ca06841d18c590d621d746ae8219151636b42e882690c560d742d08d7b02f619a43d387888b4317e494585a089cb32b46ae8219151636b42728d7b0c3a418462c44e59aba13941348219151606844c786b10ee24a2c3358b6f231e172c69947a78de60caa335c75d04d20e9c315873d1612388a334c61d0ada0e441ca83d702662072315c34b29ed086610c87630be7003c272c5d10341097e71492a0843336b46ae87450342263c35882691c7a2dbc27283cf07421e4c0fd825f0842109c62c83d707e20fcc1978337018e08646bd856d0c3a1fdc330848529e513966ae81a10ba2438c47090e50be613946bd45f3a1ca36b430e886c89cb38f45b7826903421814358928b195a36b462c886d134e284a12fc3cf03f60e843c9842107e60fc4213832f08fe031a10cc605251618ac259939d257213949d141a19b22068471e8218831306243d3421996de1d8c10c800f1b46097c2e28d5c84bf1d0c3b488e1111e238c41889c113860da462c9217254e00fc2e68d330ad2040ca90866b0cd24a742f99125026908660d08269131e1ac41d3825f1aba2c74a53918503e60cac29e821884bf0e9c13486b11b5a1d7430b87b323121bcc1eb825e963b09a44c781472aaa04740358172963320ac9f14b1787ba43a20d0c1a125ca2a220d0c7630342003c58b8b188343068462c8d91195a078490d8dac9633173457a4b178e024f8a0d0c6b118b236b48b293e311c61c04194883116de06849924b0b87e6031a1abc569020e0d5c2c34b0984860e7a57ec6170f65))) (q (ReplayFast.packedGroup 6 0x1b6a332c71f0cc9292e0118b8c9333125452546a787961a9a096c99902592f160e991bc957717f455d4b298f22505a2b9c77524e90e263378b2881e70e24079445b8ae6116a5dfc2ef1fdd2ed630692ac976314f490348f781ca23da2efc2f30bbd2e8618b8ed4971b00747614a4b893a5692220cf83088124967c18dfe8d4f0eb435389248ab3292c2ac81618762383c41a823d06520adc97086ad052e0584058455994960ec411e8e0f06661c0412e869529120fdc005876511c223b487288390fa64e6c5f092fb17b20f842f192c10ab2418c1b982f30a56081c40a4095812a4bb25c0c48729812b8e1748a5505cd2b2652289fb14ab0c8c15d426784ce0c8c14c4a4bab964f8a4adc24300aa0d9a33cc3b129822ed213ec445149501266d28cad1a6601245b7400b834209f45ec81a104fa2fc400586e70dd22eec8d08ab084fb09f433c93e326ea4b549f192a1013a1d1c3b48cb927ae23b411280fd0fa64c6c52a92fa8cf3002c13e87470d6219e47cb82251972437233cc00b131e256c01485cd15c6117c94a8769088a238c1a085c5171916de194912884fb2ec45c0827d17620ec400580710cf216dc56487470d622efc5d081e125be0c5c150823d27c52efe5d8827d001601c435882e2976b5534013947885c70f2c9f1823d06520b8a5d8c6b1131e002c207827c97331df417044598dce320a207c24508b20ec41b1811312b504b6096840f2afe093c5cc4bad8dea178a5d5d2d916ed11663988345068e1164a264ba785b638c25d0ccad0d6632ca5cfd2db1a7528ce5108a9513e629249168a329703002c5c0827c910b090c091888497030ec44c793e31c1e20d41a28347024611f4016470d99f61b9c6c145b78ba2002a230c25d225109f6005827d0e1a11845c085b726a655648a04b818e1a002c230846515c7119c00544618e1a002c358846115c643747cb4ae388c22cb20d1c17503451186386800b15c646842304b65a26e29ba571c1a115b2485422f810711b12b665dd86e717e12b266c886b31b2d1c3600585cd0e1924c62b48a6e8cf32a443598a8a88c30684564427d8cf2002c49886b11f2e11840d08ad904fa03f45c0921521b92b6633c800b12621ac47cb846103424374564d3eb154f2a9c37489f2954f50cc3748107242a2ac2498c461225119fe5b28bc08cf34f8c230c00b0cf219fc2304679801624c433c49c9879a0ca4564467988c2002c33c867fa30e4b0c97f46798cf2173400546798cf2171400546798a82068457a84d10cf22d9c5ae8ad916f919e60d0867e88c3002c4e485c900162a9c8d089c9154e15040d0800b0b6e1344230860725aa4bec0d0876911c623ac41887cd22d62b8c372867922e62fc2571cd9124522a2a553caa71393002c57189c8971b51ec2c24b65a7562882571d1a10e192a9e00592a108ca461a4e4c00b254212e48c349b599ea1b9c6b349318aaa4a82386c1a10ec64b545d5867f8cfe1b9465c8bf08da30bbc8e246b7a7121c32171c2e3053519ae5c68ba08c7727c456d93ab154d0f4e3b681d31c060d82094ccb91669045e0948243046a045a094c3d312aa0d9c09494c0822f0f4c08b94c106c1178629592808aa31ba43768be28707014c016411b876e2b8a005c763131e1ac40058383001e15444988747174e538498191070e6219bc222878701fa046c9938ccc8aa3002c3b1800f070606844c786b10d6e2fb45cf94e12606441c398866f088a1e1c87080fd0236238c9088d388707002c35883830aa24e042f08241136a10922f0c63b0aa3002c35b86b91b460e0c3588b9f0482109423489608707002c3588ba70aa24e042f08ccd04821094222866b14a61b4418b832918ee002c9c082410d621094222866b14a624c43a392df242a077c07e8e2907051b461ea8bac8cd724c419a8b648aa32e9c15e800b03421ac435c86b71396368c5ba8bed1a7236bc4e4873904824c0c19a84250e5211143688b65152218142a88cb30cd636ca5b2c1071e4d1b460d08bed1b2e2d943688db2975b27ec174809729d92e9e31d8b9f8d6e002c5a8493183422eba154c9311a71002e005825d05524e025ccc23b21bd15d62ba90f8972f2f944e089c3057a19ac6d64b4396ee2aa459e8493164d002e89486b100164f8c33694f485530aa412e86b10552002c33694f5225126be12289ae8d4f0914aab42a98d721a540d08da517ca4f8c15e86a7195a0aa462c48bb94aa4a8243ad0e111da1f4c47587cd0e8e455c0f083df25be19142a1922e8553438447687d311c220e43a383d9229a547420282a9225e4892353c00b0d720ca40d08be50e8e1a9c5b78769066a238c4708831107222ec1db86b105420a64129837307ae05b405846d18e8e1da4470883921ca238c962833507ca21d43688f068017002c12e8b43044a002c0d090dd172732e45c0d40517e12d0e5a1800a8eb749bc5b0467d905e20e489c45a1820e3cba005c00b03421d8c9c0813b0d7236b46ae8d3317ca270c4e093e3057a1684656866b87c2178c33e91888b430f34194866b15923642249c2a72299012619a874721c24eac65c8f5d11da2a2c11280fd0fa6295494f400b8092168400593e303422f9411e90e111c220e4249467d8df619f2249c1a117ca1d0434a86b118b20cf41f290e906e61bcc129832b2262124c656467da1c2) (q (ReplayFast.packedGroup 6 0x1ba40738abc825304a4024810506ca093c0058049025a0d942dd836d0e8e1d9c47090e508721664206825d175510363a3876711c220e487288e310624544a98810312222a6c9af8d790df6103221cc59914d21d1c3b388e1107243944718831133e350c5ac935f1af21bec07f840d8df239721b6c36500920414094836d023e08ba1b6c12d025201241b285bb06da1704082860b0ee22ef41bac7630f290db63a3800b0ece23b43e988e3106229941a0836d03ee38a407e8b591e662d821b6c7470ece23b43e988e3106229941b68b5884fb3ccc93780fd04f90db65b3936f16c10d963a3812d00161d9c47090e511c64b143728be106ca316211dc1e112f1039e1ec92c50e8e0cf4419823b06ea039c2b5888a86cb436c36a935e825b2b2c0248129025a0414978824f9f0608bc0918113124a117433c422f84960d941178731286908be1258f8306ca24343989314825b2b2c024800b0b7624cc0248129001604b404e860b020a07dc0e1817524f603f43a3876711c64b1458d9177142e2d02096c763009204a497885bb0016323c096860b020a1dc43ca8bbc825b329c9b78c9c825344a422c90e111da1f4c47192c500920414094929f049608ba094ca970016012422c810521c223b43e988e3258a1e64112822e80930124127812d0e8e04a4005876711c60d0496286e928662b844f9917121de2af2124d0ef22e10126096804902520db43a3800b04910db609486e5172d09263b388ed0fa6238c1a092c507a2092c9d68c31187e092c124423b8e8e08ea127c049135e093a154c347068a106422e846d0059093e024937527c5092623791368477453436b8fda825b172c0248127055204b45a995c90c0e11a411d824f07d904b60948049055204b409382490dd21b9c56889e926fe2ad2096c1270492503409642a980922cc49f1406981c63f7a024c2a916d20124154806904ba002c2068b5885530aa402480690252002c3cc8225087250cc93693ab06d910e621c93ab04ba0db63a3876711c2223c474879f14de0db4548443984ba2eb2154c2a9025210e40cb863d1292252c5be85e30df21bec44a9378881b1d1c3b388e1111e23a43cf8b5d06da2dd2154c0690252002c206849305522da427882bd0e8e1d9c47587cd11c60d043f3894914162d9c5ae8b59129607848b09171226e4df45dc8645115e148c020810107be3b1c34587f3030a2e0a154c493081a01a4024812900162a9c3a3876711c623843f38bfd057a1d1c41c833506ee09748d082a90cce4ef42b893ab126115c65348d2b10ea3332249c40d00d2002c21c8b4316ce2d745ac856926d910e620680690e8e04a4005876711da1f4c471883114ca1d1c005876711c64b143749433171a2af42b4914d0dae45ca206c069081a2a5c373845f27562972206d12907aa01243a3812900161d9c47687d311c64b14120822fa75a2982034c5cb00d201243a3812900161d9c47587cd11c61f9c54b860708d208bc5058b6716ba45843078b610ae217ec07e81a2845f2a5c23495c902421034921845b0871068e8b089a725f901a62e587470252002c3b388e31062454407e80490f320894921806900161e643a3876711c620c48a8803f11c220e419a837711da1f4c47587cd0fce1ba437389b514ba340c8b0915703c2183430a860f07be33ec948868b034501a63a3812900161d9c471883122a203f40248799044a490c2c08677032e29843cc87470ece238c4189151007e0cd44708839258a124c1ec8833229a0dd40728209045e01a408640499176244c37280490c7522ee96a87470252002c3b388ed0fa6238c418879922a2089407e88bb27c5244e2e593e325aa1d1c094800b0ece238c4708839066a0ddc15e87e7122617349c092e30f0e4b92489c7470ece238c41888ed0fa6299494f4787970e21d2237d171088a03f43c3841882532b2c64b92fb02521d1c005876511c611bc1a08c8f22e203f452447878e621e1a237c12708dd15d623485fa88df09243748ac1122611062348b5308b615d4939424988823e0c12582490f0e4cac23794c09663049c524c3b1106904a6094800b25e224cc59e87470eca238c4189151276203f4112924308b124ce59e87470ece238c4188a492a62323a094d2f1135e04a22c4c45d2981159e5b1926c825304a4978800b0ace162456581f71c5211622c4c7470eca238444788e90f3e238c1a0883101fa04740889151166224cc2b48bf50b1211141b6913b0d862ce22b3c5cb191d04a6094874700161d94471883125e2159c6448c950ad2300c7ed8667194a2fb44d78b348acf002c0948c8f08b2325c2b4936d159504a697881210ace11642349243025a0894094456780161d1c3b288eb0f9a238c44c812108b211a4921840d025a17ec112856719722ccc598860f241d2ede3728bb6980b08e420c4b1b866a2c6a600c45d24e12ffe11280fd24852ff64de8b87122104ae9218cbf023304ac08c8bf497e7477ca6b94a895831ba45604bedab8e4ec25d6cd43175a34e25d5cbab26be2df2565c6e915952c6e19e8b1a97bf436414b436d8ad21d1c1b64bd58d9609147cb4303860609b21b6c66724161a6c1b6929c97a3182420c951b285219bc0959394971b2b849168c3e96a732fcae48b53248509261e89017124a10643988248881f1b2c20746db8e96) (ReplayFast.packedGroup 6 0x10eca3646d787361a9c33f888506be1b5a442c01900fa020c78c85171f06210a36bcdf3064e0ca49ed86d7048a090c42185170e1e264236bcdf3075a0f2c7ba86d70b462c721afc1ff075a0f2c442835f046a090c449488583fe121c44294c09067383c9f1481f848a4f8a36bc3ad07960d9c43a86d7064e1b3c419439b903e0eb41a181ff0ebe1cf44ac839b2a960f2c11a88af234a008444948af83fe09a4411481f903e171c0ff48938e7a578c21f954c903f16dc40f48339eea0a741a2826c903f156c1d686a7103e20cc6e0938108e2222e367836490670eb443a82450d9e496c14f830f106521d61d68f75052e0d147f0883382ca02c240fcf81075a07fc1e5881f06ce0d841218b80903f3e040ff873d103e014c1ad823515e5207e1d687f385421a8c14b45a392b6168a345c69d2bc50ebe55f94d486db00a423b41ff875e0db41d683af03fe1a2c513828529490ebe0ff87f30f220eba3f9c1ff0d161e4c1d7468b8d4e175a327c55b06ba14bc28d80930ac516462978562875f07d408f83ae83ff1a9c0ff458980aa11da1dac6ab1d210ebe1d783cb0c9e10821bbc2f505fa0bec84c41ff83fe0db41bb89c90b12501a1bbc1ff0bae0db61d783cb0b223e240b3872707690b8e47993e283ff07fc1d6836d0ba628d44e482e32a9644c414e834506ee3f82171c1ff048a0b8a1bbc559280d0db62eb81ff11e60b8a0ffc3ad079607fc7c088850cf20db44e483770dae44a21bbc68b0fe507fe200834f03fe091434583768fe70d3c0ff840106ed1e1e2c694328d2f1a84764432d87b21c3c8cf856283ff07fc1968589875e0f2c2c483af0ec60f2c1428786865b0ebc0ff83cb0d2e3dd44788345065a1564150829d064e09b23c3ca7f0bad1b5e22e91ae865b07fc34583af07961a5c7ba872d0dae1e4c53f8a29065a44a236bc7630bad1a5e12281ff05c61a2e3b185590d9d19fe29783c282470d9c091873d034628ac17080a1016e353a327c36101e605ca31dc0330062001220fc29f1fc2107a2c8c3cb051a16260b383668ae314ec9a1436586ca15c424e84971f8d15c67e68499216d124e6b58d890c3a36f221cd20d1faa027a206c207177e567a1c0c40d087107fe1b685d3146a0f2c1d78a7f03fe2a641c08167027a1b946d5879307960ebc53f8d15065b0ebc1e591b30496068c1968bbd11264f7c192436d86da175a237c5451a3111661e19347084d110630b8a9a887335546cf861d0c9d1036a2f86970c9d0f66062924e87a7076c18880c507fd0dde5bb8377196d0ecea0381a32a050e061b383d3234631721bbcdb706db23cc1d78791148e4f8a1b2d0c11f92126c859424f8eaa0ecc9f742498ee217fc5de423bab9211a49fd412d825a490a117cd3118fd04b6ae484690c0e4cac28e804f07da0cec04f80b9019e309c8a04129957652ea073c98d17920a92024c04917e208ec0738249025a0124005940507a244b411784d10226048c3b3892511c611141a08bc1226e2f2a073c0490492039c5108bc11796463c58a40e78252039c124804903ee002ca028e2901fa2f045fc931d179509262e58128847717040944115ab92490c65f8115024a2fd20d1c3d1045e3e0c12591b306be048c2c441298092002c0738129025a50141bb83d1045e03f40898123124a11143b588e3068216345e0412980922f7411d8049162a002c02480e702522e9433f876b11da1f4c47188311782068c58a423b809250120d1d36d26a21c4c07e8a6706a504a602480e7025a5724234860700161ba40d18b11155a0cec09480fd022a04949c88bf50701068e024812d280a002c024876b11d61f3447187e701ce572423485bb0c0e0cec11d8249025203f408a812503462fd45869525197d04a6094951a83471d14ae4860701fa0454092859117ea32fc112932d13ee07840d188af161d09260248ba4847711a43038121292e477c99585fb283504b60248bd881cf44b4024c049025a08ec127836501ce0f641b683770b821d1c005876711c60d049629433152a31941248d6687b304b4894424f825a01241b687470016039c3b388e311da4b143e983d9189a093c57643d9952a07849be8c6486ef5724093844086db0d944d7823a86cb01245bb800b047619dc65b8c650e8e1d9c4718831276223b43e992c513fa0db2127c3d921b60b0c202423ba7c604b63a38049025a0f44073800b0ece23b43e988e3258a319411e93ac825b04b411d80490e8e002c5bb8335049e0d94851917686db1d1c3b388ed0fa6238c9628799066a45dc01f83d921b6207c2024365866a1d1c005917717fe32e2127c04916ee0cd411d8747001632dc8bb90a30b9a2a542e58b7700160cd43a3876711c220e41bb88e30fce0af49c087871b3104b6024874701ce002c3b388e3049e4a8496283d111da1f4c125812c849f1d1c005876711c620c40248b7706ca172c005804916ee1d1c3b388e31062093c1b2c3652a62117a1b2c04904762a52127c0e7009208ec2e68d13152a36643a3800b0ece23ac3e681e1296e338a11dd3750092039c3a3800b0ece238c47687d3258a0f545bb8799044a04b69d68c64825309341f640e7996e012602485c101ce04a43a3812d00161d9c47687d311c64b143748a33157a08ec57740e7809216ec094812d0b3250cc0cb874700161d9c470883911c6)))) (q (q (ReplayFast.packedGroup 6 0x464abf43b188be44dc4da422184420e742db86cb07423c54150439fa936234a110c5b704410ae60b981470bad08861ce822107621b0c8df4221873a002c110839f079e182489482e1054602045e884450742289c2dd812122da07d40e083d702ea35943b288e90f3a238c96283c7057108861ce839f079e44a4170916d07e208821d8c3a107390e7e1ce9129079a0b8417492e113ce0e8414b438d87420a5c1c6817282ab0e8c058815526190e7656c800b2252012482e82a30e8e1d9c47192c514d655dc5a6422184420aec36593df28510de62d4876086c70ca418e436188be49bc386434f8dce36e21a3c75b16b10d0e0838f2b25ae1d92173cee9116d0b8e25e85d68573308c62790d318250ac63538dd1016e0aea0e3c785038e07dc3ca42a98f26106a122c24515790a9e3a28f7884db02d4a1042458dde308a121cab10dde2eea100c0fd025b15d409641178c160802089c113022e1c0417141dd8aa6446a089c1170e02044c0d283b102260eca0b0c273071d053e317844e8227058408987010091044e2ac93e3048a05842d5839d16ae0d0c67e89550f0644a4089841929fe1cbc391866f04da053c13281dd072603a41cf8bf482274f8c122912916a616ac5ab8777073a33f415381131046098412142a7888a03f40d08d650eca238c1a0878684db147402682b1013e145405c8442849f054c1c742438686058439e8b09110256f42bc843f0059053e1a1839525ea053a11ecad7163107769b994e3099d053e1a1839102c233f49668395029e0a5a0d1c7450e86356a09dc4f92491045e1d88116823f0314136411782c2045c1e8811f0baa168a093caeb0dda2bba091c4bf0605047e08f85d30245047e08b83d1103e045c3c1811f1dfa049c1b1873105520772093c13b024e068c0eec11707a24f8a0d1c8f30bad04ee2e3812382c2045c1e885a2823f045c1e8841f02c2045c1e8804915a9045e08b88f31066068c09181170e5a39c208bc1170e06058402483f7081d045e0918e1102c20fdc0d1824f047a048c3028733068e090c4d79375023e529477081f7022e0704727817300e209cc9c0832b057207742198049269a53448cb94950c9242b409d8c6b16020a9c84a8497212d093e3c7824e848708f409181a30c0a047ca5281f706f108f62e081a2846b33b40c4422d818a4e2a0d1c1230346045cae7860b0459068e0158123034608f411a838927c508d60d18123005608f411a8bd527c508d609181a3005608f412182e304690ade6a193331a7508f611e8ac8848711f424381a30246182c0ee84330c9e145211ac9af0d9d08b678886d683bb020c21d81168347048c9ba89af0469064e3a6878b240a23ea091c5c30326090c11e81a30d4e383c1a287270e5a1ccc52a81228327170c707822d0326090c9508345047a174c3e4955702c2171ca878333069e0fdc1e541938486170c9508f110cf220d47078345047a08b42e987c9032605841fb86c50cca05940b381532a1e0adc173829d03ba12149b1434f93aa21d4335866307023fd4a3d885c845b170c11e955708ae383c396822d086e090cae0867902c22aec02494d10b82124c1b0422d88ae17442e1883501fa08f4aab816107ee11c49c086b9009218bc11686cf001e0f0438190cc845b383c1a2823d04860d3c34a870720e20af419195af0576404c84a803b041208b4403862523fa1edc91288b7210e09e47e8470785d2279c3f946a7ab620b8222bc2430b864a8478886791c1e0d1411e82bd02c20fdc1a78797092a01c422b80490e0e534423e83c120e643247e980430d4d1e5e2e18e0f02c2090c7888679047a555c41a80fd07ee4e0435c80490bae0d1411e8707090e1b3c00787968e0f1c0cabd82e10646121438346b993aa534443a86b9089a16343dc88eb29121d92353c0650f6e18941168eaf0412422486c90988c5f18bc3538d3490eb2f0ca5083dd07c22e12121c2431d55170e17185c286070a84181829c8f9305ac55d80212a991b5e4ca89148d4f11242268d0a8c5f112c2268cee8bf324b4153897e8b87501c2d5c1610091168e024940688b31b7c09d441f91e608d220dc7710bf1103ea6883c1215d0f2e1c090aa875b030405a833082d72aec2fe816b005905860b0804f1f02103c9f1439ba5a235fa1b0cd4117ee2a646c487c918d50d7e3bd841b2ae108d649386eb0dda2b4a0ffc6ed1b5501ce9ec8ba91b1a183c6b7404f80e6013c0b38dc080e74f8c02781670c5d013e0278e3d0469013e02793750469013e11a944f06be3c6411a83ad03fe0f2c0fa811f294a05cc058842700e605142d5877b009e07041ff94c1297e02dca5e84e301450d7e1af944f04690d7e78c836106bd06260c48d3286cf34a42248cfe86c30d6c1a38235075a07fc1e58327065e090c0fa8173028a170c0638ba713ca182ca67435f875a529411a4309889611346754235846a17040ff4235875a04f40ff85c7046a1c0411a83cb16ae4f8a11ac6a707360eb41e586d7110a0d7c6f9841f046a0d9c1b085a30a2e013c1e583ad06c20d146e0862f0d9e0c2220fcdf30a5e441422c85630ef6033c28d42359be60eb41e58875048a08f411a82430d9e210c184c309083d0d7e1cd86d706be2216040807d1e3253c477e46d78d4e0e6c1d683cb0cfe221436b836706c2468c1a385a30a2e) (q (ReplayFast.packedGroup 6 0x1dec74c832f06be028c0068df7038203f422a81951f4a060c7d38fb11f56078c17d88008307201c0f18fbb03063ed20cac1f5076e020c29b8a4d03b2100419481970992076c0ea85b3079e10843bd8e99065e0d7c051800d1bee070407e811108aa1de43b98197032a0a1c59f881f1f4906567e08fbd1f463ea40ca8fb2903f065c08982510f4e085c2bc8695103e078c7dd8fb51f4e21bc7db481f9002201c9358fab244a3eb222ac4f10c1a09bc13c827b08a9201e3ff91f9100248740729575030216642ec863088ab3ee47df8faf1f8e3e947e683650086039434081e310021ffc43191f908aa302c0c041f980fe02fc0fc85608fef00b4a5d94828fb7038c3dcc5dd11451d361128fe68ddf1bbc3a6800b19cd1e5e16584088ddf33a49c0879718ee013c5a3874d19ce319c47188310dde08943dc46ef8f2e31dc0278b470dde294c1e7874d19ce319c47192c50366182c609935701fa07d471481c1159e05d4ac78ce28f2f1d346738c6711c620c49c08113168e1e5c3dcd2a718251e5e200874d19ce319c47687d30dde294c11281b31826216496582a3057e291456746ef8f721d346738797086e331c37586ef19ba090456747978e9a339c3ed8ccd06861d3467387db03421e5c5d747db8e9a339c0058197148633743a68ce7025a03f49c8822502291e5e66681070e9a4854673474d8e9a1e5c1eb85c719a21f6c63b804f0f223a942e78b4714a63334083954318251f6e674879707ba304a3cbc5c719d2174c66b8cd10fb223ec3f786170e96173ca968ccc8e9b33a45d78c1307ca171c6688ce90e9a173c2e98ccd19ae15a430b87970fb11b5e3aa86d686e71d341b9949d22b11f26a9c8fd68f73044c5a3424d868220c416740e78fa61f3c3e880e68473093411c802c8c7718ec03347ad81964e9a35bc2ef24610db66568a8b03c23642039c07309f20db435b8d608f4f084c08982508f2f4c8c47d478f86ba55e4a4085148f171a7c74847878a4213cc9a247618a76534c89393fc87371f54944436d8d6e0e6a00dc01b06d9025e8bd80968eb7025c3a1c46908491c2692180968e0f009c00d82508e03068487545f98bf22762172cc09259a0b9236bc6bf07d50c9600e824d01360c921fdc671180902f6120917b04ba041405e8ae301362fd4a1a802c8713090419492ff01361b5c1fd829706922fd41c446d7a0ba098413282ba8c4b36f46c48db1179a22aa1fdc75f0c490d2e1a583fa871301ac016838908ba0a3420c445f820e303c22f46cb822a06ca35cc6c30cda0e24a7946a7806e018a0a4d239290244ea08cc687023102f600d8029029202f4aee4679959632da07ac7590d7e0fac91a92010ee619b439b826901ea10cc5b1466b8a8a3422327ca8f0c9e2dca32ec45d08da52ea327c1071a6d18961a594f88bc30ca40d245c38fee4efa28dc35d24be146a237cd9d08de339a2bdc269269111ae0cc92d286930d24733444ba65e2dda1fdc57b147502f605e83fb0186123202cc06b00b107c6226844b18f1050e0a181f0824b19dc97d40598136049423580588b6f0b8497082968b574a6499d45a9809611da04cc4770b1202622d1c831258a119a2bcd5592bb515d601d88cc8ab313e4024455382da059c71444bd9f9a0b9c80742a78c2e0a9a23ec32908fa12f228ed1b1084113e622181f50886119457d809d0c1655c427c8b1306523ffa27ccafb097b0ca451e447d96263ffa1d9c3cf076e0eca233c2a5236e54ba232c677254111863768ab688bf05ec77c44438092002c221435784520cd41ab44438886115e33b8be0889f19dc97993ab1a75110e372811315f6319c47188310cee2ddc54a844317b254c469d87411b3216ec19483b71ace185c9c2856507ae500a221c9c915f5046e1db807106520f34170811b17bd10fe1eb87ac85630ac457142cf820e0d643419166834f0b3c0d3443783664a8220fc30916dd106e52f848e86c300741b042fb86de0bea056c41101860fdc1348709015a09e48cd813c87d3507c59743d180321e9a1d8c11310ed0e763ed956e86cf0bfc2f043618046423a17dc2fb13050d3e3758d1a86131bac5a7424985e61eaa117c30906cd08861e78fe88367118404b413f8e4618ac5fa4097827e08bc11087630f2a025c89483d51e3a06cc2c98bd0836718241ea89650492197400a929714a20fea04bc763027e08840058113045e1e5489483d504921dac47183411e3a0e74596845f26a20d8407e84450832025c39787290e6219c41f48b5503662b8a09fc5cb045e44a41ea839d03ee3b841a78419084a025c3988723074e044409f95ad0729025e1ea8096869f17046b2800b0ece238c1a084450761025e20c867117ea025c57142b1809a0ac2117c3d1045e1194233422f886e044c110800b07a20d3c20d8d1b1a221dac47687d311d61f3447090e511d21e7c47192c5106208ba20dc7630f2a1dac47090e522522584082951f1a36344c37a8d032b0633ea1a7c43700161dac47587cd07a216ec373834f136a338c4628d98845f10fc117841b083e110c7eb80e714b1110e60d8c1f277d10fe6408a5b1a0218b4610441b8836295c0738b48845f1b9c11744378b960f46089800b07a1107e5a58b2113fd106e60b86e71879103e2b6952087a3117c596834311b10f2e062883e876707d421341198e5e) (ReplayFast.packedGroup 6 0xb8e10b821d0a9a41fa037c21d20fe42042918217017201d4037903300ba1f7c3d088790e32151c278850109ee41ec83e9135055f1764941862280df01d410e907f2102148c10b80b7055e166417188e700b600047e280d320ee01bc83e8903057a0b241609059172241d2037c05b1f8a01bc1ae42e3842e087483f80b910f2151c2808ab920f50abe8408075043a41fc2918217055e1f7ca3188790bb2151c27884f705c50abe10b805b1f8a01bc2d7898a842f125410e907f01723bbc77882172106127424b8fc520f6034c06480d108662ae44d690771ff6413424685990b5e1694840863f206601741af82f3210a0abc354435f843a41fc29180750f56518c27884f70bb20b8e89a907c855f0bb43329074842f125410e907f01720d7c7af878b0d3e16bc2d382171be640cc84080d3019229c47fe805d20ee3fec17187c111ce0bb4157907486bf087483f80b901663bbc77890850a4a0d7c840836320f623bc2198ab914461a5434586a10b3216bc819805d06ee41dc06680d71ff6413403a863f077e40742c9805529362e041bc95d720f2065c17f8894877f067c46a94d486f302d405b80b329760ffa1bbc05d2102421405a80b701660c5c1bb8ffb00a2032ca5d904d07fe02c483c898906cd0dde10e907f210a420402e852500ea0d9c83c86ad0b2a41d21b1c35f2102087483f852509323f1406980c901a241dc7fd904d0a020b8c31f947686bf087483f8525092a26b4ac5907b20fa126403d84f31f8a034c064815d20ee3fec81982e305e60174973434d82ba40ca18ec21d20fe02e427884f7282241f2171d237051a416210ec0cf01aa3fec7e2821d116d098e0cb819b207e03ac934421d843a421406a80db095e0b8c83e82632102169c3c5829e85c7036c06a821d210a12bc21d9287053d098e06c904d019e3fec06a8fc504c640743dd868f0f6a016c05a8eb705c6078c0cb819b1c0640fa171c0db20ee03547e280cf1ff60c6427e82e684c71edc044d1cd011108e65d19078843b0874840823920f6036c83b82f301aa3f1402d80cf1ff600c406c904d0b4e12bc1ae907d0a5213ec8fa903f04c622da10ec0db20ee0bcc06a8fc5019e3fec018807504390aae9ad8fc484c71ed406d907705e603547e2805b019e3fec03a87df0a52452c83e4261a4a2407211cc0db20ee0bcc06a8fc5019e3fec0188075135a420410ec52b267d085e7e2907f093223bc83d41dd9ca639443c241c9838a0a8c9b84187866e1dac7ad9341042e23b209fc57f296600b2095c2410365045e0d088f4817b090405e842504ba46840c38241017a109439c80ad0f0a144c09585fd1e3a444c08b846d26061c8c27882bd027e511c0e4413f801601241d3813f04f212f208bc3cd065204aa05ec11703ba097408b86870cde468405e85fd29f502f612e81170d0e19bc8d080bd0f0653ea05ec0bd015a444c36481c984ba02941e086251b3902f608b8671048207240828f1d03ba01241d380bc83bb19c482e936114f9072612e91a1022e19bc24741178482106439c80ad022e04ac8d0825d030f0414a40412fa6262dea095c7850a260ba208bc241083232fc36480ad0e720c8c08b812b017e030c0c3896705c604bc44895e2830f02b439c81dd05ba43ca095c241083211748d0825d0919045e8d0825d1be502b639487710eee097412093030e061064056801503920ba41498291027902b6396872106c60c7420883f7015a0a441df40a58e72027408b80a521ee1ca42b9930e814b523c0528773022e38a41ea8a8501d601fc04e8739025608e422e9001292e464c9aa8e628257045c71483d5150a03ac10e89fb06020f5408b8a8500fe38a40758b23025602943b9809d0e72061c15d8d4f07f615dc2f681dd0d920b8a052c11707aa2a1403f8725291e09044fd830104c2061c05284e114f1029630594a9014a12ca130d48f07aa045c5428e2901d608768cb80b501864d54a5486570439045e0f581f3022e059412083d50c1602740e28f61148a27ec26684e114722b8a08bc117013a0f54a70824115c5045e0fb860b2b7609840f58117148a27ec1808990822f027430583d50d1208e4a5a811684c31174337930e843b52a4a4b84630ac5085e11287d314c507e6a68855913a9076621584fb1cee51a404540fb8e5e1cc407d400d83ea0edc1978327001a07642d984af222107660ed88d11e7e07e205dd2dd267500360fa800d0a76076403f807d01763cfcab885ff0c6d00360388285052601ac00683b706520cbc193853b042e076cadf8a4c842f14ec0fa83cf0b6610843bd95d1295e02ec0ea835f0382028c0888b231086576a0ecc00d03ea0edc1e78329065e0c9c29d8a4d03b607540ec842107a20d7c05189ad2bb5003600684b52b15060e24a958a801b020c29b8a4d03aa076c2008329076e07d42d983cf266e1084a5787730ef21dec74c832f06be028c0068df7030607040888b3f042e57d413182ab04c20de410e42ab810610ec0164263822609a4131834d2609085e03081db032e044c14e82510f4e081410b85d70af2125434a934d26761ed43dd91fd0d1e0aac0f1904c85570ddc155418383ea0f3c0418537149a07541db81db08421dec0e08167030506565fb84f917c9060e2008329032e0edc0fa84c9010614dc52681db03aa07642d983cf0842))) (q (ReplayFast.packedGroup 6 0x40fc7778ef1135a059c0a9816521023f14819904d11ee032443082152bc652042eb8755162d03263dd895f20b102e60488055108601fc0758bf5086611cc05c860b035e159cadb40b980aa210c08988d2812755d481940918b9a024483f8093012241fc2c9907b016a16042dd81671f8a00dca8a87b70d1a1144215835d20f902d624c80b382ce3f12049c59309fe41ea048c001095e1642047ce9f053d02360ac903280df149429190852a0a4202001c5010e1500060008ffb01923f1404890810006413410e907f042e095201dc05b0a46213c2c5400181224204001904d043a41fc31f8523042e01d4131854710f621e443f91cd0d1e01bc0f3808b000200ec01888e720b23f1414290770632023a037c06f203a000c8268093016a065c0cd821280df087483f80912102000c826863f0a46085c01c819f030241ec18e946b0115000e00180b9016a02dc57480d71ff641dc03782bd058241d410f82b480df01bc3e280b5016e02e45748ffb01a23f140188093043a41fc4bb80df011a41ec83e84f1233101be05a80b701722ba47fd80d100de3f12053d0790d5a41d2049c5d9012602cc81f80a71ff6066c0ce904d203a034406b80cb00a60a5a065c0030bb2024c059903f014e3fec0ce901d01da024494882e2814f024400187330bb202cc26785fd0f064a4481f8093032e032c8268199203a03b405395d906b60d1415840b38126065c00180b52b85024e10b80931ff602cc82680d11f8a056481982392ae6063c81f4239855e1fc20c7c0d720ee03447e2821706c62022059c0931ff6087483f80912102148c10b863f030241ec05980b925050606280946b117902ce3118719100a0792049c21d20fe024484080cb209a18fc06481e51002498c1af40918006085c10e907f0b4e0de482689ad20f6024c7e29513006e1ed43db87bb010e4734347818f207e024445e926503ca3fec31e80cd04da41dc2ec8403030241e407283b08123169c66482391ff60de4826818f207e066480e804d000603b44d6907b0126085c10e8fc52a261ed43ea809120fe02cc2ec928920fa10eca60821b2bb1063e4d6907b042e08740498fc52a261ed43ea8091000641fc05a80f7031e4b1c1bb4239935a41ec10b821d06f2024c7e295130f6a1f54048904d000641fc05a819b04c240fc83e80f7031e03762ec928881270de482680c91ff608e40cf80dc812326b483d8379209a085c10e907f032e024406980c920ee3fec28088bd23061f2c38a940b210a3fcc83c80b1080612dc6384091812240fc0cb89ad20f6000c2d38379209a085c10e907f1f8a544c01b88dd0f6a1eec9328ffb010e1a3c06681e520ee18f4201826d20f21764079818101ca40ca048c197135a41ec00187270e66085c10e907f016e3bbc1e88fc500b6544c46e92631ff60334048809320ee0e748c5907520fa14842c543d1832e08e64d6907b06f2413410b821d20fe034c06490771ff6140445e87c70f961a3c38a940b210a3fcc11c43b181e640ca130c19f04c10e0ea73903e86f30de483d80b3017202dc74a9077016a2ba47fd80d11f8a087483f838309e213dc83e843528850e0e10b935b0f6e473400180b71dda48dc15e82c120b241d410a82b486f302cc05c80b71d2a41dc05a8ae91ff603447e280030e4e1ccc10b821d20fe3bbc778850106f240fc46e8eed033a0af4164901d20b203b40299163076210a433b91d086f302d405b80b915d23fec10e907f0a0202cc74a907701a23f142d3836310061f043ea864d04da155c1bbc5d906ed0d8e00187270e6602dc77782bd05820d8a1bbd28920f90d8e1ce907486bf3f1410b933a85c7065c08981308557148483e4263843a140c83f426184c64072109cde5207d03760b3901c8007000c05c8eef1de2098406e8ffb0192033414f40dd8172000c4d6907b0b4e085c10e907f0a02037483b80d31f8a084ca059085221641ec10e907f0a02021400182171dde3bc435482ab20fa14842a3863d14250aae2f484e7222a09b206ec003135a41ec10e907f0a0202147788eef0172169c10b83170dde12dc7e280dd0556193488c880d0a4a41f484295590bd21aa2130c5a7096a1a5c7244003843a41fc05c80b5016e420429180030c7e41340688ae91f8a3fec13082ab842e087483f8e6d26b5098600180b5016e02e410e907f210218fc8268ae91ff613c427b93a120f9084e43e806f842e0aba001c21d20fe4204291800304c241f421d82131ff603240668fc520ee0bcc171908510fa14e4931850900dd084e840821d20fe148c10987cb0e2a0b8a109d0810006098483e843b01660aac7e280d301a241dc82682f305da421483a853909e244cc91b92510bfa416480e958104260e0a157d26326b50aae130907d043a41fc291821701720aac3da87bf11421c542a384f10a0244d4157907a8557085c9ad4261843a41fc291821705c621f443d926306fe47341309077019a034c1558ffa84c3085c10e907f1dde3bc417882f305da41e4842907506be3fec27b923720b2084c1bb907b00ae4d6c7e280d106c609848264377a51222f42ec85dd032e2f1481f4363817202cc21984ad005a123489386a529350d7e10b80c926763f12037d51520f5000e10e907f2102148c0378ffb01920b8c7e2821d20fe085c02d887d10f2498c473800300c9) (q (ReplayFast.packedGroup 6 0x42040da903f03360474278850900963fec01c819d0b76022c23b87c50ace48740a08092836b125429a835d000206d489a85d9037639ac83f41bb8b3200c480e80010a4616bc81987eb0c7e15140c1904d1ff606ac55941b5892a0d742cc853509e21414284907f1ff6148c0c181a98b5e40ca0c1c0750062407400080e11cba535417587e314064734928904c823b3f140c1849506ba1664018901d006640fc0cd84f10a1216bc7fd9033033a0474045419b9be610d41ae8001226a537494885eb08e611c483f80572ab606cc237417f8062407481f819d1f8a000483d88dd20fe14b40a6c6590ac104fe018901d027e13c4924863d09d504fe81980ed0062407409b907b09f6492431e84c3022104de2cc95688223000445340ed80624074a6a87e3239a13f492840eb8a5a00040758fc50986157a075c52d0062407400080d70f761a3c0758197033e3fec050801f09ad03ae29680010ac203a631e81e481af00c4730901c81a300c480e84f10a0e49447fd40c9800202044639081006240748498533209a105481f81990bba0794ab08416816b17748ca403d800200f421980b5009612b423b847329020d749fa825d0d861d8430195c5041a420c9e785d30016420409f8492816b41fc01e843309520d7483e80531f8a00c480e80330c7a445c412887c80a713c427b847300a23fea01ed07b0c7a41fc01e864d2102148c02980b382da3f1202ac75527dd014ea8a803b0f7e41f438a95ed268900f683d863d20fe413401e8fc5007641f42e8835c807b12dc1ae907b20fe41f427985210c7a00c480e92491ff61fb40cb81e5100a1c542a5403baa2a4a643c34031807a014c7778ef100760324018907b00aa164c21980d71086541c07686030a3656dc336908c806302cc02981671f8a00ec7fd80310c7a02d483f86590c92413484080d120fa149c21584fb01d240fc08881e9026e03ac4384137880241f401e84d90bb237940e9907908060eb483b4111900203ae93188b681d3066c0ec40d180a6032406840b5819202d2059c03b1ff6059c7e282bd01d241fc059849509523bb4280907a816702cc83e805301a317041ae40b381d241fc15e8053007a059c7e2803b1ff600c431e8521120602cc24a849d20f6420c02a859301ae034442140e9857a014c01e81671f8a00ec7fd80310c7a3bbc77886590ca612bc82688cb247e066c082903f06ba22cc07580df887a3b6201dc00100a600f40b38fc51dde3bc49f08dd10076416401a80df20fe1924283923f210241f416e82d90a4e01ec83b907505da4cfa06fc053000200f46e886030a82037c2e485b50b26455206fc54100a6000401e8dd10c06059c7e280df20f61454059852321021744ac540df8076000401e8dd109e2013421984a901ae11dc01380e901d640cc81f80df01a2219a01dc053000200f49f081671f8a3bbc77891a305ae0b7c088907720ea48fc840907f0a4602cc01d907b093a164c43090828223191c32588a48193174402940b3807a014c31e81112a2a4a649a2403d80a618f40cb803d1ff606d482680c920f604dc83f81e51002498ca8a80b2826f00f47fd81bb0299032601e8ffb0376014c09b80b3007a3fec0da904d00a618f40cb81e51002498c064933a81cb13c428482ab0a8d032601e8ffb036a4134029863d032e41fc0f2868f093a420c2c98861019100f60298605032e18f4042803d20f6059c7e280e5209a05fc24a84330b26541c2e0925e82ff230c9ad414d80a604de7778ef1247d03960b3803d20f601540cb8053035207b40fd903f01ca053481940e58cb203947e2805b00ea18f483f81e72106084c8fb817f026e14842cc907d09560d72109d07f1f8a00c43e087b51cf6022c9ad907d09e2125421a85bd06b905fe8fb80870fbe14c40bf82eb07c60da41fa907883cf00c424e88db26b613c427b87b50f7e41f404387152ae617648cc851f0a9900f60298167007a065c31e80011f8a237483f8659209a079440087ff24c64734957808b210613c42978c56812301c47e2405380a612bc04841af80ca3f1208eca1f2ae9014e83f8091092a00042e2816502ce054c8268fc52066016c25484b520f6420ca8a898f0f6a1ef493187d50f52047484080dd207e01dc0299077101641e448588c721090476a8a87bf0e2a1eec347863f0a4607949a281970221037629d855703aa41f406e863280a754543db868d0f6a47dc4c7803700b600047778ef100ee0394aba85310ea606bc47387df21021494290908520fa231c4b6843b20f20dac0f385ef040a00b4029811d20b2044422941e7885a10bc42f41afaa2a1ed48fb85310f7e1c5401b800105d602bc0d790790a9a18fc840853b0cd106be00083df179e49940cb819b1ff60b549f0418f801606920c0c84f1f89044600084f10a0237447fd4091812241ec077907f016b02d437740ef80021642065c3350cfa454205cc4f1114d024602a80911dde3bc4421843308e613c405c903f0196035c01380ed01d240cc06f866d211a526c3aa85d681bf10cc6f9848f091a534c435907d0b32031428f90812aea17743f1837f09ba0aec7c840d181de03b42198eef1de21a1c89180d12935035e08995d68197024402a843308e6210c30595bb0222032a068c5ad091d032e0488055108610cc0168bf50122015442181970172) (ReplayFast.packedGroup 6 0x41fc31f8001097e0604400887d011e0792043c4af010e024c83d801300de41f4018901d014e02347fd84fb24a204ec3e287c10c1e487475b94d50143016c0689032811b023403780011dde3bc429787050141029e046806f20fa024c83d842b006240740098527014e3fec037907d0a4e00c480e80011dde3bc405085990b5e050481987e30fd60dfc31e80b909b1029e21584fb24a251a426c40a1916610f4014852f1d1a144493381b11db10236046806f20fa024c83d842b002600c480e903f0bba105c3fa80a91cee13c427d84491ff6539c7e289e7008a2414088408d80624074049907b0082004c037907d014240fc07181990bba023408640a181de0284819815d0ca618f4043806f20fa004c293860d00f63f1402d8895032e03c44c084b30afa22ca050c0ef0ca618f40438031203a024c83d804100de41f4009852700f6038448c8e5d032e1664459802901bd02369258416810f02847e2808d098600042cc88b305d614bc01280c7005601bc83e8eef1de20574043903f027e074c7fd907905e22f3c17f90772b564934842923f27d1021e0508fc50026130c0ae903300de41f4049907b085600c480e81990bba23dc20b8873010e39dc3fe84f101d20442050c4af011a1664049907b1dde3bc4050849b210614bc248869f0d42421476482ff05f2029a050c061011a166417580310026077c000852f11660094063817300de41f40e8954701b90236049907b011a40cc0508fc5095e0bac000852f0b5e22cc2488cd1004a126c46f908320f21a7c17f908481430d34046c0ab05d601bc83e809320f610ac018901d008201ec07094d5115202847e280ed1ff602340609076811b081414290590412023483a40c180de41f400082f105da0bcc83c9075210a0324299863d21f5028689287bb01ad024e05990330062407409b94d5243a200404981e50c7a028424a806f20fa03b47fd850f0ab502ce2d79568814302cc81f807f0142074406080d182ba3f12060c06f20fa004c018901d0002016c01980650f6a3adc17591ca814300c480e903301823f1401980650f6a47dc05040c1897201bc83e813f1ff6143c09b8cd10b82156a059c01300de41f4018901d0bba539c20b8fc50fe248740ae9033014304dca6a4093806240740cb819f25863fea047c19701ca2aca009c0132101000e018901d033e000a046c2d50569004e0ef806f20fa00044d6907b011641fc00984b7096a3f148418055aa2a1efc38a8e8280270004018808b0b4e26b429d848b087a004c300803c8027169c29d848b087a3934037801300aa18e43184013811a169c29d848b087a007c0008031011626b42eb85fb2afe44ac31980a102e607547fd8c5d002501563bd8054811b39342d3853b09160004018808b135a01bc22d803d0bae1d5428a877b27dd022e29d8649171101be037904d01163fec018901d033e000c2968001095e584c2cc85af028240cc3f183bf239a18f4068855c8117022c283907f00de413405990810c7e0234285809320f63bbc778808f032e07a420080c1023a1ed4a8a8fc524f2170408285c706290306045850720fe01bc82680b3210218fc29184f10a9e0d742a384b70b563f12059c06f209a00c480e958b2296125425b903f1f8a539c2ec9132811f01bc8269081011a18fc0f2408b8116169c045806f209a00c480e854f226a0d748c585d9096e40fca738fc4811701bc826808b20fe024c83d90810c7e02340f2819713ce3f1424c8254811b024c83d88010ffa498c08e95151f8a12dc1ae408b80de03ac826406f8002022c7fd806f0a5a141c0a6406f812641ec041800120fe02cc0b68fc500b654543da8087011a14d421d835d096a420c0ac903300de031c37f8a03039a420481f8edd20f2148c3b783e3030a1764613406f810641fc059816d0a6a0d7425a809320f63f14a8a9263018241fc7e2805b0002023c83c829f00de1334aff9074811b00c480e80e1011902ce049907b023a1ed4a8a80b2823b47dc0a0408b82da04742cc8075012641ec018901d00023f14045819d207e14d421d85a70b5e280c840903305d6050407091251cba1eec29592af210a47c4841408b80060474018901d012641ec020815b09e2022c50f8140823b153c0188093203a047481f819d02da3f1483d804111b613c40bf411dac2605648198397210200c480e805d00ea024c83d8041000241fc291853506ba280c24a84b705d647fc0d74093823a024c7fd40dd806240740e581d107064132001d07f0062407401c80131f8a000c83e88511cf5000e0018093812606d2009c00302da413483f8031203a26b40dd9081036a18fc83e84f72491000e83f907b11ba22f47e287c10faa000c24a8497210606ec3c5835d210a41f436984da800741fc83d88bd0f821f5446e8fc50a0200c480e80850006160425b81bb007a0d74668907d0a2e05b49448cc5149e183c0de80dd2101000e45e87c50fba00e40018013021906ee018901d007212dc2d79033028203843f191cd09da22f4045810d20f613c42c0804b113906d6254835c833710cc2eb858f04361cd20a0c031203a16642d794d52065047628493a0812712a421a85990062407404985af206653543f19125239a1eec9ad8fc5009605b482685bb24ae4942049c4952b1612541ae85991be610d40418031203a))))) (q (q (q (ReplayFast.packedGroup 6 0x212495d896e833b173c2ea83bb0b8e1e440ce889f0fa206a495d81ae8353067444d87ef110e24ec49a89370ada183c9e5916f035225120d7c19d11361fbc443896912d6258c2b5860f279645bc4b981a98dae272a0cec07700f62cec86b899a833701d44df89ab0b8e26942b6807700f6044c2f28b67113e1f4495d8c4e80eb277c3c8873712f6044c03a81858b9e267a03ac07700ea252c95d822110922e6c48841838b8e26a20c0c3f1161505fe471883102c30d64075415b85360dec150415186a603aa0a6c28902c1050698b9503014a501a09fce3f1c821e1208fc48f092200ac08f41378dd633c209ac8fd0fb104ae35a86ee82534a9c627411daa5e0664152411188d6515a080c3a5027903d63028b5481e34d4c35c4039806600e204bd26d012d03be1d3834881db009c1b040eb81262dea074d2a915fe1cb41fc8777236a2b8c3908398809b013421c40e5806a4cfa06fc1a10ed5037695382a501af089407e926d0e1102f612080bd036503461a18d2a811b0d0444c808c8193486c62740c1875203d205ccdbd07ba32f205ac3a71ea502ce26086ce807300e40208f9a815732fc0d940a7a6361e52050c17b22c207845c18b3b0c22101c20483db059a2852049cb6b16fa024c05084450155024e5be800b18ce2384872809316c2560c9fc80a716cd02865be800b18ce238c1a08b7725aa02445ac809308961b045a3834708922d3c05286d3014102ae049809122ca1ebc1a340a9814a04aa050cb7d0e822c9c0498b6101222d64505817b1676226c44f88e50fa21d9c94980a0814f17045ae4093a5aa024c05381b281272c9c0498b15067a002c5bb8b7d18ce0f944718fd921d5024e5be80a916ce2ddc593800b0ed6238c0498a0b16d223b43e988eb0f9a2384447834125aa25343168b3d064a04a405583d707ce1d041b4809116b2252c8c68b5d0ad245c430b8afd0202167498c92128157002c3b588e121ca2ddc3b892d50fb24e4c5ae85771ca902a65bb8091164e002c3b588e30126282c5b48341258a17f496a87710bb21ce45ac8949129618f48848b3d16fa20745d984d507ba1be437d86d5078e2a4ca3140a784822a7a048c091153e029c5b780910255029e1848091a5aa024c2e5812d16ee02445b3800b129a1d143b288eb0dd21f34554833b014e2d845be86170c821504600941c814f1d14005913f272e150426491408143068458a409396ee4b540528b68812316ec5ae408f879a07d4305809d08fa070a046c56b04f9022e30583d5013a072452240878056007c128406fa3b22dea02ac17b252500f61ee87008063180c21b40138b2e4d6a001c0b7060e569a000c00100263f14037907d095e12d4254907f2106015483d400180263f14001904d000200f483d8031093241fc029c52f02a100c60298031203a004c7e28033256a0502029c08720fe014c001904d00020542043c06f20fa00f483d842b00263f1424c84f314864742029c03d20f6004c7e2806f20fa14bc29d907f21021264a8a803b19a21ed4307839a807b10cc01e859909164fd4001904d02b2004c7e285992ad241fc842851f00624074019806f20fa01ec029907705e64cfa029d03300263f1484280c3018a016c001904d00de41f403d8031203a014c3da926323ee186c0be907906d2104c1fa40538026035c7e2403d806240740098fc5006600f441e8140807b00f40438eef1de25204350869d0d8a066a01ec08b007a014c045806f223600c42da80530c0618f4037907d010e3d7c84285290006413480e8eef1de20144421808d032e06e40d58651207e1f6c840408d8006413477893c1020a196c5de405380a6022c0438f5f210a00f42da85bf0912218423881b3078100f62e5803c80a7022c83f8087086601bc83e848b0b6a16fc029886108e206cc68c408b800214bc2af8ef11dde00040468ffb2ad214bc037907d010e3d7c842852900064134018901d09e214340459033118216c484084b30ac618f432a808f207e06b4078408f81c606743dc408b800202347fd852f00de41f40438f5f210a14a40098fc500624074019818329aa40fc3f1819d2b2d021e001904d00de41f4018901d0002021c83f852f2ad202cc819808d1ff6022c0ad908109e2149c0a081830fc640fc8fc80b4811b143c7464087a106004c7e2849d19a206a40098fc521061274018901d00660ebc0324013800605b482640038026021c83f863f00063fec047907b000202442788ab3032e0794400921d00a2028c046860d03be01bc83e8031203a10cc02984750c122f4c42091c7206653542cc825d29010246048805d01410246009808720fe18fc037907d0a4e01ec3d5808f20f602340489033014e4214179809320ed029e21985af27e9024e175808700063fec047907b00a200047778ef105fe0be483c90751d4e0b54289840b06610246018901d01c2023c83d8087002641fc31f806f20fa149c2a5887d10fe487434794d5026a07a42cc836908020f7c55c822d20f1023e046808700063fec009907f0c7e01bc83e852700f600c480e842b09e600ec7e2808f092e420c0ae8293051a40cc83b805d049242143c585c71761023e0898041088a151c43e887f10c61a3c22881e5020e065c3f68b44811b004c043907f0c7e01bc83e808d20f600ec048408d892a021c0018ffb0026) (q (ReplayFast.packedGroup 6 0x37e478f8e251dc63c742fc82c5002624841b48558809b12d402640bb85220a4c6f1404d809a02ec05ac049001602d205dc7390e6e4c5a039c73927c5013603884950f021de41db8073149a07bc21083f30ba20132039c5d1076e000c23f877f0e3a556429d84b307023d3a026c3b7065e0ca4193840100061dfc3c087790e3a29340f784210622237c0e98173099e01cc75e8df51d2e02ec4648197009a3882039c7390e6e01ca001c2190602000c13b827b028a12042e0867e828b073c24086ee800708642448003028a2e3c526414584321204377830100060edc2e0870f028a073a180c00304320a3c14984811ea612244c78a4d0dde1ce439d85c100d61c3c4218f4b034b125c7a240038432000c149827b0522051614386951bc60004767895f0f6a1a7c8fe91a71ea9000e10c8481028a0864adc83ad00060cc406981cd06021c6c37781cf04ee523437987370e720c8c2ac81a486471ce439b8dab195a2f942f18dac839f3d4c7a5849d1bc5000e38d8717018a000a0e6c3ad2b721c6c38b80db039e5314198414584320d8c3bc83010646076c0eb84810dde121c0a281d3039a16643bf87390f021cec2e0867f06f20dec1c18f4b027e125c1b5438383b6074c0e6877f0e721e0439b80fd14a23d3c7568e8907063d2a1bdc6ef0efe1ce43c08737051e4bac0b4837b1b9637c46e78df51b860e0e31f819915064e3453d437b893a392c73983af1cc10de63bf87810ef23a6c73c95751ea6449414781690f7637e473081dc828b0d8c10c83010646073414886c705261bbc39c873b0b821c3c0a281731e96121c6f1849906d716247a2432386460ff21b1c36b04321c6c1488277050652341b18489269a29e21bbc2871ea50dae1808f410e6e0124a68430184321c7c134943c85cf1c0c1e08f5485a31c5c38f830506d5086610c87370e7212d436742198e721cdc16885e10b821cdc39c82190e6e1cec16883170e721cf47a982e71a662dc46c98caf074e2f9c7178a8d0e6e0502173cf53051e37e41bb87370e760b4418b873d1a8203ac62f8d9d197a1bac3768d1905ce0e9c7128bf7013a38bc54c42d18e721cf400587031f260de416883011dc60dec1bf855906d23d4c37586e516ee08a413b83a1051e3c0c6fc82fd2462204c8e688031c4a0b5451f437f9b4a1bd46d6437b8e72368c3728dae86f3002c3818f9300163c7c36a87391b4a002c7a983a70ab10dde77182831ea50d9e7c28df906ce1bba1b5c39100910d9e43584991edd0d8e3c08f1d2b7107e60fc8f40855f20ec47c913925824d7c17e8621055d035e3cc80d724310d8626a81df07ba119a07ac793015a03d21afc00b02260d0c049435b96ce034453d434d97f628420c1c183153d0aee15d8abc802f1a4c00b43498226024a0cecf73033a25448014347852a0a4c05843459516024c1a18d32863b089418e400d801a0eca19ec4f9063b107c65c831c8677002c21b82250f320c765db8be2862b089408982ec86131ba454a42ed8ec62e4c0754205840e0812171c3351e4d0b7e06f947c825304a45b342dd822a175a050c0df11da1f4c47587cd11c622641a088310fce362ca5582dd16ce2d045958a0f129e028493742dda54e28da16cd35f258214ac1f083350fa61f3c3d88405276208ec89c42cd8eb60464055420d8a460832122c3d708cd03c6078824485771ba463242458576037c4718831048a06cc11292a71845091615d80df11c620c40d98225254e09140ec8341186230fca2086ee8583180c0569258848b0aec33680ab04ba091430382c0848b037c4718831044a4a9c12242c183b20aec06f88e3106219b4055822506b203f4336932b0d8653ca15dc11301e2448215ac46118590ac64db891e81cb1ce41cf407580ea0392157c07511290aae03a8366851301d4749427d80ea4aaa136c075267d098e03a861a84c301d4886425580ea177a125c07513f1092603a91e6848701d48f6423b80ea477211cc0752425088603a91aa843f01d4759421d80ea397210dc0750f41085e03a8ec6842b01d43ef421380ea47a2106c0752535005e03a8016841301d42f8420580ea2052100c075102107b603a922e83d301d490441e780ea46ea0ecc4a90d8107562d0953083a329dc0e5d3ab1a4507263728d8283771d9c471883103920d6410081ba83931d9c4718831254e28b49d58c288377002c3b388e310624a9c62286e7183106e63768b5e836b090404b41b184821b2a0d7c1b3285e08ec055419d9ee62e84162905e83371a7c367418580164c5a0c1ccb90485056e150815b070901ee04e8a0880ef03f4045407580ee01d43b5800b00e901e608980ea80ef25ec08988e3258a4aec049807580ea261403c8077125101e6089894b033626f403c89df170e1fe48a3807b06b2041c0c2407b80f22e1c3d2885b03c21e5a03bc07713c501e60c1891080ef274403a807b00ee01e44bd8dd5130901ee03d8079108e1e8c37286e3139606744a581af12f506764ef819d138506be4e189df00ee01e4aad822522a50676125955a8307277c03a85d3130a06740d789e3036223e44bd8fd7030506c603b8079258a37544bd41af923a1ba44dc419d833a274405293988353076cae8419d932e1b9c4e8407580ea066e2e989de80eb01d40cd89df0226067449e85cf133a171c4d189b3276a) (ReplayFast.packedGroup 6 0x388436f956b1eed027e01d800306fa52141d38296810b014c00187390e6e021404f8f8b1dbe3cd4367827f0d2a391477f409f83b60edc1fe40858006261c7a781db07f901a60298043007637e403486491bea01cc39c87371bf21b3c34a803b1ba6000c6ef8dd7081a08ec6df85272ad637b2034c7390e6e1b3c34a8dd30006377c39d85d70b3201a46e38073052e375c0b495a11b862dfc40b40698006057c0a38987052e0c3c942404380d237e4260803b1ba6000c6ef80430d2a02046eb840d047636fc28f80cf2ad6158c6f686490a4e37d2040cdf900e709fc6f14069895e01cc034803b00060a840b780031e723d8c1788ec108060b2c9a5407380d2010c34a803b00e60214029809f0c7a05cc13f80810166257c3da87bb23fa1a3cad08ea312ae3bca059c0031e523bac0df8e64813f014c39b873b0ab6175c27881730b3209fc0408591006a000c06780670f6a1edc8fb91fd239a027ca6a8e64813f568491b8e0c80a70364029408581fa000c35180810fe501ce021803b0006057c3f94069808600ec7718ed300061a8c3f98ec502be498472d4043808601cc0348f631f1602142aa80031e7237e401d8ee305e21dfc3c78df30b5e3dec73c852703d102163bc807300d23d8c0018f390f0219642118ec108061cec6478739220a12bc7b786ef089207c463e40738076000c3c0807305d2033c2c880430e0600ec24a84c1000637e479c8ee31ec63e2c7c9803505e214ac1214043808612bc2744043800601a46fc803b1dc644140218ec1013e1ef43d480850535027e03284951c9902160018f391ec64ac412c82111e3d01a639c87370165010e10c8deb0086374a01dc06900750206001816902be370c71d8e351c8648f4715403b895e00ec1458081010a37e414580031e72016c39c871b0e2e1cf41388f0305de027c7c986af1be6248c7bd80870a520af40f6409f806e057c73c80031e723c0c177805b0efe1e043bc83a729ca0edc930806703ba3d8c3da80e1105a47dc10a8f8b2616149c2cc835d1ef50216040803b05161bbc00187390e6e126c007808504e21a546eb815f1b8e0e9ca72816f076e370c6e780e1037e379c189809f0e1e0ff204fc0410e721cf431e85c127ea0d7421480871bda3f7c09d8ddb05ae36fa040c03b051637ac7b78085076e0202042c7390e361c5c39b86b1001e09c435740818e721cdc0098f6f001e09c434a815f1cde000c7968ef705de016c1d394e524c254447238f59224a3984a6a882d0f6a16647b6835d1d6e3da201dc03b1e8a01a602b804d8e721cec25388428077378c01d8f53093612bc377403b9bc600dc01d8f5500063c9413a8001096201341ae8f470a520a22026cde300063c947aa85a71e9e14ac144403b80061ce439b8013053e1aac7a984af001d004e39c87370962066a001c77f0e721cf400180130dde013401d8069060e020435880850a7a4fd49a1809f1bd605144c895670a3602ec14e82db010d02ee00980030076027c377808100d214f49a18deb0efe0514183804d1322559c28d80db010a375c9fa84291d221a541418169076e057c6e98dc311ae371c02182d501c23f7c6ed409f839e0a3c7a58013000601a4147853d268602040d286ee810b00ec042408180760202042c27904ee378a034c06900261ce439b800f010a0a3c1498f52810b021401d800b1bc60a446fc408580d2004c001877f0f1e0212034c03b01761c6c38b80690d5d021601d80130e721cdc39d808480d3000c009803b0efe1ce439b873b04f209bc6fd8df91ba6002c034851b010b11c40a78dea80d3002c01d800300260d746f687390e6e574c8ae8deb1bb61a0436f8da68077004c001877f0e361c5c01d878f00d2021413b8178810b004c3bf80030076146cae9835d010a525c39e8329009a14542978a79116600a439d801f026219fc03087390e6e050c1fb81f880d3004c377809f0936000c1ae877f0076146cae98515116600a438e8085292e0b5476c82db04321cec00f873d026210a43c786950f021de43c586ab1e06077474d80691e3d027e009800306ba1dfc01d851b2ba6145445980290e3a0214a4b82d51db20b6c10c873b003e1cf409884290f1e1a540e68f131c8e3a3c35580e31fbe3bda042c01300060d743bf803b0a36574c28a88b3010a1ce439e8087013d0736009877f000600ec28d95d306ba3da439c87371ee2073413d915d1ede116478941cd80261dfc001803b0a36574c3c7871b0e2e1abc1488f448077004c39c873b08e200ec1488f4500261bbc01d9517052212647a5403b8e721cec009847100060d7403086ef0e6e175c31e92c9007612740a28f6a80773dec7c2803b1edd027e00980031166007cabc956901b61bbc39b873b04320b142eb8659039a126c712809f1d81073639d800300261cdc2eb865901b6386475a809f813e065cab681cc858b000c00988b3003e036c3bf829104f6545c33f851b013e065c31e923b058a07ec75642c581b61c5c38f873706622574168839129a207dc7584219806e00d476b41cf84f20a4c00980030e361c5c297957925d21aba0a2c49b092e37c2040c0bb1bf20a3c7a9404d800602fc00980250915004e3c0804d131e004c04083771e390206009804d010224ac7864013809a02043c0898f00fa125439c873704ee0a3c14882831e06))) (q (ReplayFast.packedGroup 6 0x1a4037808100660bbc99d87bd0f520c7c3df8715010a02bc291927e815f0e9c177933b0f7a1ea418f809f05de4cec3de87a9063e0c8439c8f951d0d0216015806f00ae010c034808100660bbc99d87bd0f520c7c1d3805b04c2202c042809f8e721542042c02b00de015c0218069010200cc032c2ef26761ef43d4831f010a1cdc39e80eb000600ac0378057008601a4040803305de4cec3de87a9063e0c841d386ef0e720194112822905364e7c6d640658e6e1cf4075873928ba1e646d686b30165001e39b873d01d60bbc99d87bd0f520c7c1908739000e00d440d945d1d0d00ce77d8ea3076e019401981691c69019603287bd0f7e1ea438a880b101e3bcc77f83a7105a3c141798525048502060b78080810b1cdc39c81fe81031cdc39e80eb000601bc03486ef00ae010c39c8297053e089435886c700020bbc99d87b50f7a47f43d4831f00e707fc3cc825705be45d4107406f80de370c0b48de280df01bc0b78de280df01bc07e8069005637c40218dd700be015c1778dcf04c237d404084f11bd613cc6f685011b7e01cc041804300061dfc3c0829b053e057c21d918b25d6280441593b2810301a40158df10086375c02f805705de373c1308df50006020414f83a7076e057c6e382551bf620b46f395df06de2e92040c06900e712d4377406f80de567439c8737030a37e2037c04300d21bbc001947080d3015c02180030e721cdc24a80691bae01bc6f580730536374c3678695081a574c6df4073892a1ce439d806900de37ac21993c880df00ac0348df1092e37e4ace802b00d237c424b8df90e721cdc24a86cf0d3e37ec292869500ae010c6eb823b1ba501a624a8057008600ac39c873700d23bec0378f6b028a3e1436786951e960a2c039406f80d2125403740739c8a3b6a037c7390e7611c401580431df6015c3bf84332ba64f24adb8e1d1db61a542064069892a015c02187390e76126424e80691e063bdc23895d310c23d7c2788e0d1d8a02147824069893201a44cc828b1e8a1cec430406980ae0bbc24c84950086000c39c873705361b3c0348ed72ba63d7c7048ee50a4a3fe2034c6951c89015e021802b00061ce439b873b1e62377c77580570f6a47f40348495093212747968f3910c23d7c3678ecb2b46557a034c069000605a47924069800638ec39b873b0e7a01a4097806f0056000c7988ddf00863bac3bc83b300063c940cb803300ae1edc27687b523fa47dc3bf878102be399493080e11e52042c086816f25d63aa471c954124ca535478488b1080a15a417a92252a7a4ef442a406980de00ac0018f311bbe010c77580570f761a3c3da91f700d2065c03980031e4a45940af816f11c2399475490e524c207943ec94d480e71ce42ac8dac80df000c1d38f2480d3000c79283a708861ce439b873b0e7a03ac69981071515015e99d80032a2a3cb439c873b092a10ccae985890c75010e02b802b0e721cdc39e804300d23e14037800b013e01cc1148daa80e7000c0158057008601a47c2807304e21e04057808105c101ce01580431e9501a613f8f4a8087015c03480730086020415e827f0e721cdc0c780031e723b8c15f8f1e808701cc02b804301030e9c86c404380e609fc03480030056015c3c082e1015e3ce47718f1f008612541b38df31f2639f47bd404380e609fc00180570f0201a417080af0102010a057c73700162c02040c0031e723b8c05b87031f2501ce001806900ae010c15087390e6e1b3c24a86b100063c947678073059625c43df8715006a000c7928739238a02bc17982f10a9243ac70040738e721cdc3678ecf00063c9424a89710f7e1c5401a87390e6e1cf40758dab0452471405786eb0a9101a602b827104ea3d4c005873705cd010e02182711bc5010e02b80731bf2002c39b87390006377c0158df11b56277439e806f0f02374c0218c5f04520ba4170847921b237b41be85211bce0bc40f6405780d2015c01580810d461aac7c28f9301763b8c1388f5281770bcc39c873b016e125424c8f6f08e2574c27881391c4902de01a82f305964712040c057010101a602b80030d463ce202bc0690006015c1388f2480d3000c02b8ddf00563cc424e86951d964fcc3de82690de202da02bc69500d200ac02b82690167125405980b78d7a156435d40b38e561efc99d409f9db609c47a540578e721cec3778145093a3dac42186ab08e2574c02b8f8709e238740428eda80d300ac39c873b00d21bbc0a28deb08e2574c42186ab09e236fc02b8dfb1ba60216179813880d309a439b873d01d61a541298739092a01a4a4485590d762f946d687e50ed220a447088ed21ca20e416c942d05e20c82034c7390e6e36ac6f182710952010e6e986811bd500ae015803b8e6e1ce40c2402b895e010c01d80030e721cdc03486cf06fa0a6c7f0802b124501a604f808500d200ec001869501661fcc001827f02be02dc7658f3d1dd6399429595a303d102de02d80b71dca3b14295827d109a088205bc0b70a56149c7828f7f081a55ac71340b784763c1472f82f303d102ce0018f391dc60a847c9815f05e614ac0f48e78813f010c01d800300260df4299800305361aac73a802b0919021602180690076027c04280430076000c39c8737016e0314189830b061e158c14d86490d9e3b7c79a8eff1f1e3c6c34a840d0ff6) (q (ReplayFast.packedGroup 6 0x15dca5e85ff02de133c88185350356280c13582e5071d023606f88e3001e02341a740e38342323c6958adb01c606848af80df11d61f3432288ed0fa60da4203840905e203c45ad89a1041a055c1f78187026d03c690d86e5185d038e6478d3717de2a72009ce3d034207d40fb85bb03be1e0c08281b7035a038c37686e5019203c45618aa1056a245c56f8f43044e004a064caf101922b12078c0df11d61f344718341034203c2071c0df11da1f4c07180df11d61f3447183410342036c078c64522be15043068e05001e184c93791810479038e6478907080d036e65180c91b2903663ba8ae3236a070a02ac0f500aa4a8206bc72d0fae3c3a067c107197502063018080818b42d485885dd208502ee07d8bf4816f1bb469940b59552041c56e4077a54e0a9411280768007000c0ad40b380063faa057c003055102ae00181c6814b000c6e6409f800652e2049c00321ed021600186748103000c884407b80062562039c0030e6901be44e89e50c6901a6120804e80cb146c297941880af010c0328057025a16ec3b18113009e089407e84d1163e05fc3b240658086013c11281130482060a02bc043015244a4021804f044a044c05282ec809f010c0d9804f00ae02ac3a195c90231015e02181b3009e182c052800b02261d8c3b588e32866015c9d780ea80af4b1402483cf0ec603ac1768b03057607d40e085a302ea0f945ca9405058e2aba027c0430d96010c005926d009e0b7c474879f056e50ac69d8d390cce1a62027c04324da002c089942b0eca23a43cf876301d60d0c54a8a911a622a6a026c5fd001d010e02180488097000c23d4043a7c6013c0218437044a0cf2021c04f00ae010c27c8af4808713e40258d9109e2015c02186ef009a01a4032800e80d3013427c8bd922ca23841e28c5880cb459447587cd11c24394471889910621d0415e84f90ec6184c3c495830f1a150c17f8a8b032a27048a88215022217d42dd92f880af023c27c87b30016012c2ad86ef09f2319c47587cd1b2234249ea8545108a16ec2388189076e42ca025c04b0016013402a860503f61e4c02b80fd18c60ca40a583d707b223d4306855f0cbd015e005804d008613e49ab8c5880ab000c0fd8793079a01ec87b809d150e46d493b942515c5013627c8dac8097010c27c804f0016012c5f483350e8e45dc2e5864e8097000c00583cd008613e4027804b0552003c0268c672432238c41892c500aa172c1a6404d8006010c02583cd009a0aa4007860322124af427c800b171605ec19f8e9d052a3a2a026c4f90675012e00584f9143a2a2419a8c6711c623848728003258a1d041e682a9145e003c7a486fd07ca55dc36e85da8087013c27c8b6e80831d641f5400f839235ec007804115ca02943864041857a5022009cc6711c243949ac91db007a0be42958fec801f003c0098d8880771134377401394ee004c1af8d22805723b43e988e3258a4b2c43294a28027172c6ba8013001e362406f88e121ca362c020802b00764f140e48d8101e235ea015c0410c7a0e04009800f1b1206846c5919d022e0bfc01582bd01be23ac3e688e3258a1d040898b61188e29dc4d8833726ae524c2b2931903320ab41e4403b808218f41c0402b8086044c025803b0055012e9e38b768087044c0218ae50082004c0078d8901be23ac3e688e3258a362c0d086ed188629cc6a4833726ae524c6e28199058e0f22021c1b9154501060078d890226024c2dd802a8077003c6c48d8b0e82004c0d081bb044a1b2a015c00f03a23622007c11316c2171c0078d4d188e550c0838a768027004c0158d89088635ea015c0131b1200ac5eb8a770016035c0e5402b82262d82009c11316c2171c0078d4d17ae075453b400f8b9e348a003c4ad2901000e001815d000d000e007800700061dfc39c87170e3e1e0439b873b096e00ac4d6958b0dde192428a817114fe00ec14083950092004a01dc6ef0f02000c53f877f0a2a1ce439b873b016a004e3178f44801f012c007803b1ea5003e003800f0e721cdc26286cf0d2a001c146801300060a541408040801f001c39c8737001e131c367829505020a3434a8013000601067678f551e9e3c9400082f30a560812007c013000e1c6c38b8041009a003c24380470d5d003e02186ef0efe1ce439b873b001e37cc7b7851504690136003877f0ef21cdc39d85d702da197a009c013009705c40034013800e01c400980070efe1ce439d86ef00963d4c0268f4b1ebe1a7c3c58f451be6169c28a816d1e9e08bc31f8eac809b03547f8404b80261bbc00380431e8a125c2758f4a8087001c39c873b2b29004e00387390e76004c7a580410dde010c24b95951e89010e02087390e6e066c7a94041896e001a009c0070986004c00380411e8a012c02640418e6e1ce47a9800f0d2a001c06a85330abe000c3bf87810ef21cf4355816700020a6409f85c102ba010487e851b1cd210a404382d701c23f7c7864033862606a2015c7370e76169c2eb4007800600ac037805b00d21bbc02b80430e721cdc39e80eb010200cc14b829f044a1ac43638f4b00023ab417782612676001c3da86d123fa01ca019c0570056010c034806f010200cc177805b074e4cec3de92630f520c7c04f80851d72202c03282bd05de084c2958f8705963b6c18682c31e2d021602b802b0086) (ReplayFast.packedGroup 6 0x10c01e80df11d61f3400188450c81013e0018dac805b00f402485c50086037c47587cd03be00b406f88eb0f9a000c37384ff0c8a363a016c0031a1a00b467f40498086002c3b180490026175a024c031007a010c3778049010e03f406f88e90f3a23841d381a100061d8c15c806100ce112402787411a19019e377800300ce3642027c0030892013c60e4067800619ac252404f86920424081802b057a000c22384490b06264ca90820b002d012606f88e3068220c41a4800306a64a9c389858508923072021c00b007a037c471883100560d240fb804306b203f412f4043801600f41d381f7005601540d082bd044a010c02484f1013a2a1c4fd8e29097a4b3c13d824e80930e9c2e881a106d21d8c2388049216e3f1c367803500ce1a5413487b5000247f412d40498ba21bbc00181888087002c0158553254100f60248043001600ac0898003011e0c7408d400b8016044c0018344806300ac3b1803d0062090405e8069036657041d3804f05820e242eb404f9a8600ac018806904ba013c15b8700809f323c1ee8c30807b00ac00181b51a6500c60018d328057002c01880df11c600ac112883106924a9c15d402b96061d049f180df11d21e7c936803d08321984398802b16a250f4129869a80574f8c0d9809700561d8c16e403da7c6025c0d9802b0ec60b749f181b3012e50cc222922b001e11b4936806e80634f8c18a804e80572c0c00593e3069200ac027822529260aea015c2bb00560e84581800b18ce238c418943306924a9ca8582250062022c9628831079e07ec12285b280572c0c0058c6711c620c41a48679057600f49ac8337254e1b54015408b861227ca027c097009d021e9a8834880d306d4034408581ba03aa01ccb6514d100be2e68056805b37146794029835e06cc8d68f210599006606f88e1111e23a43cf81a106d21a6434d859f05fa095c573817c800711941a4855901be238c962883115f61b94001807718c9000e001867725e5000e37283490ab2037c47180030b76093469d40038dca359c001855901be238c1a492c510622bec33b86e518ca01dc97940038ab2037c471834100061bbc98f834910621b9469d801901fa00a200cc3490dca156406f88e310620064014c2a518c900662ac81a10692115c06f88e3003217ec22288b50cf6089c11586e500061bbc41880ff0e8a238487288ed15f60d442fb856f18ca039c09283cd015e36644e79385277e127c104826280330d242ac80df11c620c4470800f11fe4a9c014867b003100a601485bb09c900a62ac80df11c6003c1a080030dde51642f940238c0e53fc1f640038dca000c2e6844f0691000e2ac8afb0ec6182c1ea809d000638a40e281f501d202aa001cafb0b9a0d242ac80df11c602741ea88ed0fa60d0433b876301fa47cc11289fb062e000c06c80930ba2029a001c1df03ee07d40018409192e45c464740218966003a00cc745081d000e01780df11c620c40a3876300060e9c2bd82690666529c8f1816d04d2044c14b822502a1000e0098021005e044c2dd80df11d61f34471883103be00640078003044a04a46f080a080070084017801314ea52640118147074e080c2e2816d0dde18d4001827b07860d92001c75f07261cb42f394eb0ec61b3c00140198026008453a8023293200640428105005e044c2dd81a1005210dc04a85fd146100a60c58975028e0e9c1b492a51056053413a85c5157640dc8138fcd20921eb42388039106d008e010801314ea5264429802e804300bc0778085004208fc1948437013624fa010c1fd005e0e8c00c85bb028e1d7c0098021005218acaee81810b8a1bbc23b816d02ca0d2c21889e5086e09d44918364804300bc00c802d03de07f472b8483018d00660118019004200942e291a4810b00bc08985bb00260214011801900420ac41288437010e05ac007808d0c260322042c5bb005e037c47187e70026077c04280870c1a35a4007808d011603243098b671a5629ec08381a68193275c5b9408d81be238c1a086ed011a184c4fa8aab05ee2b7a046c6ed01be238c1a0883116ce34ac16789ea810f077c009802f0b76021a045caa513d9021e0d0915f16ce0344a18835a810b16ec01781470ebe10dc0b183a70e0e021c3fb806b0b8a1bbc01783a70ec6248c4454013802600be2e28042802700bc71e81f716ce313c2dd8d2b0026037c4718341258a20c40d081f503be021437686eb01160324937807719f231ec1b08d06811720c43418128810b07dc01781df03ea036a017c1df03ee16ec0fa8e3d0026038c06f88ed0fa623ac3e688e306824b1441881a106d21664322915f0a4600bc0428b73138e32c49a88409080e03f4178821b042e1c64983862707de49bc95384ff044a0b2c686808b15ed021600981df01be23ac3e686450342457c291860d06d2378400794bd0bfe3814881816f02ca06ac34a853507d20bac1358201000100be06f88eb0f9a077c32281a122be148c30688e90f3a02346f0800f0ee251442bb94bd0bfe3d9c70291030b8a059421d81ab010a1bbc29a83e9005a113425182eb005e09b2046c1f5034238f406f88e303be457c37688eb0f9a191429188ed0fa60d0441883690b320234555892f159a102420382f1042e4c1c34883ef0c4e51d4953408d83e607d40d081df22be18340a381eb011a)))) (q (q (ReplayFast.packedGroup 6 0xa006c003079e1e44213800d009a10849f68287239e3e243ab801187b21242006c003079e1e4421383290006013c3c883cf0842109c182800d008a034c0b381bd00220a4c03f80c7239e0f6200fc00304623e22006c003009a00a49f6800d0d923f8c1818a4b01d900360018791001a171c026804f007a156c9f683cf084e007c0cb8029080211c4aac8a6d00b2015c80390551d9a018a02bc0a700ad01667df8fb9143615d47cc40579f921a9c82b401f80060334051801f27da171c247404f80061754001804f27da171c0618490809f000c3c8804f079e1472027c0030f220f3c213860b239e0a4c09e8e06809b17540014031a7da000a016c00327da044c0148b5900621114016811316de010e00190ed0d924e92018c113007a00c45b3403d8ba6000a018c031006b044c5be40318056044c01885c316b900c6089844a805b000c2ea800302260eec2e98b6700522d6401d80310d8a000c08983bb0ba62d9c0148b59007600ac5ae85690b0a22243cf879d0f3600b45ba874f0cc6452405486990d361a1430a803505fa09b2018c0030052044c5ac802b16ba1e441f58b7d0e7e00be30b9148805b000c08986b102563e345ba402b8b8e000a014c5cf0005008e00187550d7e2c5c91a401993b625d40b940138d8a000a005c2f303cd000e0158019002601e4014800b009e00bc011803102f6000c067402380ae008c08280ad0052002c0268bbd0062022c027802f00061e54067808d015d00a6011803d015a0204021811301d6002c027802f00ce015c016806f00620c94a85845f105e013404590e5013e01a402c93c51d4218341eb8021011e00a204fc08b0cda121c04f406f84ba00f4005811300de1c0c02c824120ba0ca486c83b7052e059c81440578062002c02b802f022603ac037954281430eac0508fcd27721dec1d585c70b9e174c1ae80652182029c85b8ab90866520405f80c081434ee43bd83ab0b8e173c4c780c901423f241ae809d1f8e10cc06094808143263c9dc877b0756171c2e7809b014242cc219848f06ba0306068851900a2030442140d1919e556c23840c9a7721dec2e985c700cb01942ad40b9817242ea02ac09d2af2408a00ac5d30029012e01d861e802b172c00a811300dd005607e8a0900aa1e4c30281fb0192197c1e781c1009605d4390819123c200540e98cab07e213d406b928f02ed03263c9800c817b402c85082c920d102e685f85dd208902be0ba800e8157128437740a989461bba053c4990ddd028624e86ee813b125c377409b89361bba007c4cf001d0266265800e812f12ec007409386e2003a048c4e1001d023e271800e811b18a4007408b8aee003a019c53f0065021e2978900810b0264238407787c2215c157840680e312dc7264003800602e2037c003025d01a60018db080cf000c4f040598006401202bc0031ad5013e0018a988087000c6ce403d800636f2018c00318d500be0018d40805b000c6db402b8006008c00c931704820452014d4bb2319008e00194068033000ca81401380064c5a005c1410007002c01880570006006400586cb00250066009800b08d250a406f88e31062044c3b18225048e008c07e81608007000c8944013a7c6000e001843704824a82001c02b0016172c014802f0b9a16ec009824104660e9c11f822501be238c41886ef057a044c00181290086116c01e94bb02ea276c2bd8019140e4a9c51740198006068c08980df11c620c409488ed0fa623ac3e687e70342013c01692a706a630ec62a87110e260ce400c402d805a000c014811312862cdc506840917721914178854303d9013e016811300060d6497e8b368087002c01780df11c620c43f38029005a044c00180fd283a0d6455d8b37140e2c944e6800e807b004c11f8233001600ac86f802f08b6043c415402b8016172c01783a70026090411280df11c620c4014802d0226000c03f807d121e251c1ac8e7f1969004e00586070b9a16ec3c7800b002600bc06f88e3106206840168113000609a44e2802b066600f4a5d845b074e03f40a98167052e0d541c78317087e2cda01ec059001500ae0058059001600bc2e68607005609a43ae802d074e172c9db93490c563bf40eb815302ba19cc208845b052e21b411182d30db100ae01e802d06e900a602786e90052010c005803100ae037c47192c5106200b408980030056019c59b8077158d019e014802b27c600c4021800b00ae06840898187012100ae014802a809f00a40018da480930dfc6d140298016010c0148247046e11a4090802280874a84054912880631734005402d8062037c4718831005a002c0898763057602149f1403d8b96002a016c02d006300bc005402d879a0ca406f83a111c64b14018822506920b842db82a325c205541eb88bf005900c606f88e31062002c089802d254e0242016c0130057000c62c40138362002e01587630016090405e8069036657041d38013071217043ca40138056002c12e8241036606d405e877b0f1d002e018802b0692000c00583d5007a037c4718831258a010c04380fd005a0274714807703be07d400980db17d630ea016c031007a037c4718341000601242e2802d226e3572016c04f007a010c0248031010e03f401683a700e205cc00193a90266160c2e281a100ce13fc1538cf280cf010c02493a90b8a) (q (ReplayFast.packedGroup 6 0x94c008829d0d8a1b243c59481002a430a008c003000a004414990c102ba40d40b3902301c241a401f806b00da006485d8007040e017c2e7801d0d2a556c0df8843215242cc4ae868108560af400b401d8006004414985c70b9e3a4491c94812186107400ac00d21650046001815d206a059c81180e120d200fc00c8007040e094c02f85c721420a6417786c51d2201c424790c3128210a412440078002000c00880070eaa09a47a681130166011a003c003002209e4850816d20ae057481a816720460a0483485c7002a0da49dc817d0fc648748e6880124aa402c003800500321dec0b6905702ce14544f38045032e21045cc807103ca078c9bb8bb5217d006600185c706b9005600185c7023d004600190691f92016c008827b0d8a42844af87b50006171c748835d218642ec1798b048023000c7e485c70b9e0284860809b023e42cc3aa955b08e2210ca2380510ef6146a006c04900760ada005c0030ba6350c0028c8f1a56078400587c91861002e0158d1e800b000c1dc80030baa000c01e8029001a34ac00281df0b8e002c5e08d1f1a86387c1f28c30801b000c00880030b8e1b8400c800503be00340168569002a185c32188ad068244dc990803b15150056005803d006200b400a8d9117ba365c2c395991105006600180190b8e002c018802d17f236cc6d68d6d066a1d4401d86631409006600180118b8e00c4a408042800b000c2e38005088a004401d800d001600b40218a8b17ca07546ae4011800600a400284450f22384c56e86ed008634ca002c003005200143c88e132865001600180110b8e003400280191f121cfc00e8a6f005e2a6a00ec0030022001400c8f890e7e171c005802d12720cd45fc802f17950066001800b005a1ac43648019020e24e445c8711066a1a145f240198006171c0148031001a00645484005800600443c88e130b8e00a4018800d0226007400286c913de006601c8883111e29bc2b4874f0882166a002c2250006171c0058031000a006200ec225000a009c00f801c804f000c01681071e4e1c4ca93888d0f9e54c444187911c26002c01886c900b22f9200ec00b006200340b9801d0605007e001815d0b8e002c0188019823e0a72008c0030f22384c2e3800b005200f4018800d005a00546958a81004e1b24876873f0022001400c858d1106223c02981730266015449c82250606292c00f4055801600f40168713066a167c5e3405380de000a00cc031001a044c014809d014e106c7d0401180061e4470980270d9200540058031001a004400c801d0606089402984450085014e006803d150200a4695800b005a24e419a8bdc804f00f409340198006171c0188053205a3e7ca40809b2055004600185c7000600f43c88e1300221b240934011800601843c88e13004e22243ce8011003211140554027807a00a469580150b1a161c222803b0ad2354400cc003274a3e22008c00b007a003401680291a562a045ee8d911aaa0d5c577400580061e4470985c7001a00642a0800500aa3e24391801101620a1426f802713e1004600185c7001600c400840558006005400687911c2649e40058029007a00b4089840105260d1c140828d00c6019c1eb80010c2e387c3ec88f907a630dc41892c520a22894806811d1031001600180190a8200343c88e1324f2059c2e3800b007a00c42009019000a01548138293068e0a04146901f0002406c17782c907a6409418d405580aa520481040198006171c0189579000600343c88e1324f2059c200902320ae402c0cf81e301121ffa005c003001a1e442008369239e1b34029807901020064005805d20ae01ec0ae8293051a49e481a900b017a286203dd0571f9205cc42585b880bb000c3c886cd00a600647a685c70eb200c400681ef1c92123c6f980a5087a570c05c80928017000c00c87910d9a014c8e7803108020af41e68e1306522ca4410815903de42841f8903510d20e1c02e90c30a3e002a00cc003010200547f187910052003403180670c2e01ec222801903be190c70f88ad07ae0d044be913715b500660018079001a02043c886cd01163f8c014807b003600644e991cf0226384caa8838d065e49f465a89f08117000c7f1879102da384c9f1407b8006020400a87910d9a019c00680630c2e044c0148c370b8e3f8c3ac80311c92123c6f984911ea242d421e807b0186029cae18fcb208e024c0b6817b1c2627c2040c00300f2171c3c886cd00a6473c01884012046020481080a71f3a05741498e91202a407c814805d0495020600187910d9a171c018948080f3000c2ea806f8b8e00c400681130052106a034d0651f7e029c043906880cf003401680291a86041c54d4063800600a42e3802d14de041c68f4015802a003401680291a56041c540405380a600f4031832d0cfe02c2031c0030ab6018c2868efd0a1e1c3c0068759239e019c08093830a5e0f0c05880690d0e197403991c900de03e40c6406981620034014801b13a60634159806880df0034089802900d21a24343819d01ca31744f94069801a044c014801b13a6575caa88c5d033a27ca033c003239e1e441498a411fc64f8a031c0030f22384c02193e2803b044c014801c804f00b40898029020e02dc05a401d803a009c098405984522be4acc8ab0801b07d400640578e921d2c6b1404f8d92) (ReplayFast.packedGroup 5 0x26402e8241088a00a4581874b0db645243e18d2b008e04d200fc0190036013c00f401d8032013c936801d0036007e2cc8148803b0064936804f279e048c212401b804e00a4016802b003e006400e926d044a013c336913b04ba00e401e8113162e2f2c5ae8d551a3e2b8412980cb0036209c9e683190206186410e402d8032076400e401f803a006412e8b02803b00740158d62803b00d40158019009e044c5e58b5d003a1bd46b3401d866a0f848e0891b0e9a064a00cc02b0dc200f40188051003200ac02b804d022600745b38d9717ba0cd40258d90803b007430b91492a5a00ec3e18be511fa4f7200ec01d0c2e0194017401d806e00b400f801c80cb00ec8a4405180522e7a018c031006b00ac6b6403180522fe46a18035066a0134018804b1b5900c600c8db2804f00ac018401f8ad2044c331803b226e009c9de88828033013400c401b866a0f84a2e91c30e9a0dca00cd2a100520064028854127c600e4009801f0efa1dec8ef94a9088a274c00d8435099255245f9808504ce02544a98a0302ea02449948b9e80a300f401c8013003e00ac3bd8065000d006600c802b00a2019c5458be51aba385c6d64067a5e600ac5ec8be10dca385c6b34019807a01340148d2b17ba00ac0898b6700ce34ac0838d9f066a26ec00c8d911aaa00ec6ee807680cf044c5b3806700760b8c5ee406797b62db46a8402186ba3924010406381f203dc039405d8c1e18746cf40038142000a020c0410005001600283ca80b700145834059800a0db202ac6d70005014e44b800280a3001497d40499d7e000a023c00510e901169b38002808700149b9403f8eb2000a01cc755000500de0028ca48063001464b402f800a32b2016c0051945009e0028b3c803f0fac001401d800a2e7200cc005194d005e37b8d6c8017002c5344015877a000a007c00f012e14dc188400780061754001801706d2005400080070ba6171c1ae90bb00324284177801d1f9205740b39035029a408c07084d30472149c85f401d80060064850801500020bbc00b80070b8e173c03080a10d8a218424890b30a3e00dc1364017800a0054000801d02ba059c81a9023002e1a540df83f72151005e0018019002e171c248401d8006006400b80150b8e0a7c36284908033000c00a80070b8e173c14282871f92430404d90b3290210cc01193c8802f001428f90a1002e08b48544017802a0004177805f042a084c3da82fb206a05740a98fc91cc2408a00ac003000a001c2e382731f92016c008869504d209d4860809b076a42cc86193430ae208b485f82ab2151004600182730b8e047c13a80a0800f000c2e385cf000e))) (q (ReplayFast.packedGroup 4 0x314007400d800200a4005816d02ce002480c8059007656548104009a4da09cc0158022800f000400c802b000e09a4011400782da059c014800700fe009403e808318ba16a453685171211001e0008005803200fc134801300d618ac5bc4001805601340068001010e5204003804d014e0064030800309221e2c28f90b9000a54d4853801105fe01d40344001810e054c0068009009a006401f8007014e005c8108491014a398428f838b01e6498c000821f214d005e0269480801b013472687030032013400b800d02ba00740a6400d803201340018fcf009e003200bc019009a0da400b801f00063efc7e58fcf04f614ac000805f040e0bf412b926b0425007e00c804d02ba09e41c7801d800a124200bc019009a0da400e8fcf214a4314837815d02ce40e4814817d0fd2475c35b8001050201043bd848f087a008402e8016803b007400f800d80520134a40800d1f8d007e00f815d003200fc97083950d5a0e3a00fc01f057a01b40b6815d003201341b48b9900820a04000838f05fa00143f08563144a41448979230803f4f8c00ec019007e013402780530006553c14c815d00d6059c13284df0726011402180ba80371dec2774019809a0064027803d0036166400f80550cda44ec2b8877b06ba00e43b9801d157202fc2428b6300c6) (q (ReplayFast.packedGroup 2 0x1340098002800b0004002815d02ce05b400c804904d2004c2bd801b2a6a016c1954005809a001c00080d50ac614cc05f8004800f000400481130052002c00680072b222a2a003c029001600ec000815d005600a40038009003200fc0248269002601ac03690f10af61deca91953527ee00cc3b6843b1086) (ReplayFast.packedGroup 0 0x2a00f400c8001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41843 : (runProg 6 (evenMask 217) (s41843,get4 s41843 0) p41843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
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
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h8 h15 h28 h30 h46 h54 h56 h64 h76 h84 h93 h99 h108 h117 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s41843 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3471,Z6980,(R u1 Z3 1)⟩,⟨Z804,Z4942,Z804,Z804⟩,⟨Z1606,(R Z5513 u93 93),Z1606,Z1606⟩,⟨(R u126 Z2386 126),Z6032,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3696,(R Z7594 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1006 84),(R (R Z5039 u56 56) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u99 Z1799 99),(R Z5604 u117 117),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2576,Z6240,Z2576,Z2576⟩⟩,⟨⟨Z447,Z4056,Z447,Z447⟩,⟨(R u71 Z1158 71),(R (R Z5310 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1937,(R Z5734 u117 117),Z1937,Z1937⟩,⟨(R Z2850 u56 56),Z6440,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4453 u117 117),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1374,(R Z5418 u93 93),Z1374,Z1374⟩,⟨Z2136,(R (R Z5829 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u126 Z3206 126),Z6672,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3521,(R Z7129 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),(R (R Z4963 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1655,(R (R Z5538 u93 93) u117 117),Z1655,Z1655⟩,⟨Z2418,Z6090,Z2418,Z2418⟩⟩,⟨⟨Z295,Z3750,(R Z7692 u28 28),Z295⟩,⟨(R u84 Z1022 84),Z5198,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1840 u35 35) u44 44),(R Z5631 u127 127),(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,⟨(R u99 Z2647 99),Z6296,(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨(R u76 Z479 76),Z4232,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u56 56),(R Z5332 u93 93),(R (R (R Z1207 u8 8) u20 20) u56 56),(R (R (R Z1207 u8 8) u20 20) u56 56)⟩,⟨(R u7 Z1981 7),Z5761,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2954 121),Z6488,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4585 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 Z1425 84),Z5438,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2214 u35 35) u44 44),(R Z5852 u127 127),(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨Z3322,Z6746,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R Z7333 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z903 84),Z4984,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1703 65),(R Z5559 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6132 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z3795,(R Z7761 u28 28),(R u71 Z330 71)⟩,⟨Z1079,Z5236,Z1079,Z1079⟩,⟨(R u108 Z1861 108),(R Z5652 u127 127),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2695,Z6342,Z2695,Z2695⟩⟩,⟨⟨(R u76 Z523 76),Z4288,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u57 Z1254 57),(R Z5351 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2030,(R (R Z5786 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u57 Z3019 57),(R Z6534 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z701,(R (R Z4681 u56 56) u120 120),Z701,Z701⟩,⟨Z1461,(R (R Z5470 u56 56) u120 120),Z1461,Z1461⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5956,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3372,Z6797,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z141,Z3633,Z7520,Z141⟩,⟨(R u84 Z945 84),(R Z5011 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1749,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1749,Z1749⟩,⟨Z2507,Z6184,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z389 1),Z3858,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1124 u118 118),(R (R Z5282 u56 56) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1899,(R (R Z5699 u56 56) u120 120),Z1899,Z1899⟩,⟨Z2738,Z6392,Z2738,Z2738⟩⟩,⟨⟨(R u76 Z583 76),(R Z4372 u93 93),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1337,(R (R Z5394 u56 56) u120 120),Z1337,Z1337⟩,⟨(R Z2080 u120 120),(R Z5806 u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3069 u127 127),Z6592,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z774,(R (R Z4724 u56 56) u120 120),Z774,Z774⟩,⟨Z1560,(R Z5493 u127 127),Z1560,Z1560⟩,⟨(R (R Z2318 u46 46) u61 61),Z5988,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3422,Z6890,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3489,(R Z6995 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),Z4947,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5517 u93 93) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2393 126),Z6046,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R Z268 u8 8),Z3712,Z7604,(R Z268 u8 8)⟩,⟨(R u84 Z1010 84),(R Z5043 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u99 Z1808 99),Z5610,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2602,(R Z6254 u28 28),Z2602,Z2602⟩⟩,⟨⟨Z460,Z4080,Z460,Z460⟩,⟨(R u71 Z1167 71),Z5314,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1957,(R (R Z5740 u56 56) u120 120),Z1957,Z1957⟩,⟨(R (R Z2876 u120 120) u127 127),Z6450,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z632,(R Z4467 u127 127),Z632,Z632⟩,⟨Z1379,(R Z5424 u93 93),Z1379,Z1379⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z5835 u56 56) u120 120),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6688,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,(R Z7136 u28 28),(R u65 Z32 65)⟩,⟨Z882,(R Z4968 u93 93),Z882,Z882⟩,⟨Z1659,(R Z5543 u93 93),Z1659,Z1659⟩,⟨Z2428,Z6100,Z2428,Z2428⟩⟩,⟨⟨(R u7 Z309 7),Z3757,(R Z7736 u28 28),(R u7 Z309 7)⟩,⟨Z1038,(R (R Z5205 u56 56) u120 120),Z1038,Z1038⟩,⟨(R u108 (R u99 Z1846 99) 108),Z5636,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨(R u99 Z2656 99),Z6306,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨Z483,(R (R Z4243 u56 56) u120 120),Z483,Z483⟩,⟨(R u84 Z1219 84),(R Z5338 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1993 7),Z5768,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),Z6498,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z679,(R (R Z4611 u56 56) u120 120),Z679,Z679⟩,⟨(R u84 Z1429 84),(R Z5442 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2221 108),(R (R Z5859 u117 117) u127 127),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3326,Z6765,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3595,(R Z7360 u28 28),(R u65 Z64 65)⟩,⟨Z907,(R (R Z4988 u56 56) u120 120),Z907,Z907⟩,⟨Z1723,(R Z5564 u93 93),Z1723,Z1723⟩,⟨(R u108 Z2485 108),Z6148,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u71 Z361 71),Z3810,Z7775,(R u71 Z361 71)⟩,⟨Z1088,(R Z5243 u117 117),Z1088,Z1088⟩,⟨Z1871,Z5661,Z1871,Z1871⟩,⟨(R u84 Z2707 84),Z6356,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z535,(R (R Z4301 u56 56) u120 120),Z535,Z535⟩,⟨(R u121 Z1276 121),Z5364,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5790,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u57 Z3029 57),(R Z6548 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4697 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5477 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2279 108),Z5964,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3378,(R Z6843 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3656,(R Z7526 u28 28),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z952 84),(R (R Z5018 u56 56) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1755,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1755,Z1755⟩,⟨(R u57 Z2521 57),(R Z6194 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u65 Z415 65),Z3862,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1128 u118 118),(R Z5291 u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1920 u117 117),(R (R (R Z5706 u56 56) u120 120) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6404,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z4383 u93 93),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1341,Z5401,Z1341,Z1341⟩,⟨(R u57 Z2086 57),(R Z5812 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6606,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),Z4926,(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨(R Z1574 u15 15),(R Z5498 u127 127),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2332,Z5996,Z2332,Z2332⟩,⟨Z3428,Z6895,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R Z7000 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z4952 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1638,(R Z5523 u93 93),Z1638,Z1638⟩,⟨Z2403,Z6056,Z2403,Z2403⟩⟩,⟨⟨Z287,Z3718,(R Z7650 u28 28),Z287⟩,⟨(R u84 Z1014 84),(R (R Z5048 u56 56) u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5615,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R Z2611 u118 118),Z6264,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4111 u56 56) u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u71 Z1174 71),Z5320,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1965,(R Z5746 u127 127),Z1965,Z1965⟩,⟨(R u57 Z2946 57),Z6460,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z649 u93 93),Z4524,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1389,(R (R (R Z5428 u56 56) u93 93) u120 120),Z1389,Z1389⟩,⟨(R u108 Z2166 108),(R (R Z5840 u56 56) u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3303 126),Z6708,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,(R Z7192 u28 28),(R u1 Z36 1)⟩,⟨(R Z890 u20 20),(R (R Z4975 u93 93) u117 117),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u1 Z1678 1),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2448 u127 127),Z6112,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u15 15),Z3762,(R Z7742 u28 28),(R (R (R u7 Z317 7) u8 8) u15 15)⟩,⟨Z1049,(R (R Z5219 u56 56) u120 120),Z1049,Z1049⟩,⟨(R u99 Z1850 99),(R Z5642 u127 127),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2666,Z6314,Z2666,Z2666⟩⟩,⟨⟨Z491,(R Z4252 u127 127),Z491,Z491⟩,⟨(R Z1232 u120 120),Z5343,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2012 71),(R Z5775 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),Z6514,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z686,(R (R Z4637 u56 56) u120 120),Z686,Z686⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5453 u127 127),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u99 Z2230 99),(R (R Z5866 u56 56) u120 120),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3339,Z6770,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3611,(R Z7434 u28 28),(R u65 Z68 65)⟩,⟨Z915,Z4995,Z915,Z915⟩,⟨Z1734,(R Z5570 u93 93),Z1734,Z1734⟩,⟨Z2490,Z6162,Z2490,Z2490⟩⟩,⟨⟨(R u71 Z365 71),Z3824,Z7847,(R u71 Z365 71)⟩,⟨Z1103,Z5261,Z1103,Z1103⟩,⟨Z1879,(R (R Z5677 u56 56) u120 120),Z1879,Z1879⟩,⟨(R u54 Z2720 54),(R Z6364 u28 28),(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4316 u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1296,Z5371,Z1296,Z1296⟩,⟨Z2057,Z5796,Z2057,Z2057⟩,⟨(R u57 Z3033 57),(R Z6560 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1544 126),Z5481,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5972,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3385,Z6848,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3665,Z7531,(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z998 84),Z5029,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1759,Z5587,Z1759,Z1759⟩,⟨(R u121 Z2542 121),Z6212,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u65 Z424 65),Z3868,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1137 7),(R Z5297 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1924,(R Z5716 u127 127),Z1924,Z1924⟩,⟨(R (R u54 Z2795 54) u56 56),(R Z6412 u28 28),(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4392 u93 93),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1360,Z5406,Z1360,Z1360⟩,⟨(R u121 Z2115 121),Z5817,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6626,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z791 76),(R Z4933 u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1584,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1584,Z1584⟩,⟨Z2344,Z6010,Z2344,Z2344⟩,⟨Z3445,Z6900,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R Z7072 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),Z4958,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1649,(R Z5534 u93 93),Z1649,Z1649⟩,⟨Z2409,Z6070,Z2409,Z2409⟩⟩,⟨⟨Z291,Z3735,Z7659,Z291⟩,⟨(R u84 Z1018 84),(R (R Z5054 u56 56) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1831,Z5625,Z1831,Z1831⟩,⟨(R Z2634 u35 35),Z6284,(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨Z473,Z4221,Z473,Z473⟩,⟨Z1184,(R Z5326 u127 127),Z1184,Z1184⟩,⟨(R Z1974 u118 118),(R (R Z5750 u56 56) u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2950 121),Z6476,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z653,(R (R Z4544 u56 56) u120 120),Z653,Z653⟩,⟨Z1393,Z5433,Z1393,Z1393⟩,⟨Z2189,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2189,Z2189⟩,⟨Z3318,(R Z6721 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R Z7256 u28 28),(R u1 Z40 1)⟩,⟨Z897,Z4979,Z897,Z897⟩,⟨(R u65 Z1695 65),(R Z5552 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2452 u127 127),Z6124,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z3782,(R Z7747 u28 28),(R u71 Z322 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5227 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u108 Z1855 108),(R Z5648 u117 117),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2680,Z6330,Z2680,Z2680⟩⟩,⟨⟨(R Z517 u12 12),Z4276,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u57 Z1244 57),Z5347,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2019 71),(R (R Z5780 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6526,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z693,(R Z4659 u117 117),Z693,Z693⟩,⟨(R u84 Z1438 84),Z5459,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 Z2271 108),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3353,(R Z6783 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z87,Z3616,(R Z7491 u28 28),Z87⟩,⟨(R Z940 u20 20),Z5005,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1741,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1741,Z1741⟩,⟨(R u108 Z2498 108),Z6176,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u71 Z369 71),Z3835,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1110,Z5271,Z1110,Z1110⟩,⟨Z1893,(R Z5692 u127 127),Z1893,Z1893⟩,⟨(R u54 Z2729 54),Z6380,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4356 u117 117),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5379 u56 56) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2071,(R Z5801 u127 127),Z2071,Z2071⟩,⟨(R u121 Z3048 121),Z6570,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4716 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1554,(R Z5487 u127 127),Z1554,Z1554⟩,⟨Z2295,Z5980,Z2295,Z2295⟩,⟨Z3412,Z6886,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3689,(R Z7588 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5035 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1763,Z5598,Z1763,Z1763⟩,⟨(R u54 Z2561 54),Z6226,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u65 Z431 65),Z3882,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1145 7),(R (R Z5304 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u54 Z1930 54),Z5725,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2839,Z6428,Z2839,Z2839⟩⟩,⟨⟨Z606,(R (R (R Z4409 u56 56) u93 93) u120 120),Z606,Z606⟩,⟨Z1368,(R (R Z5414 u117 117) u127 127),Z1368,Z1368⟩,⟨(R u121 Z2123 121),(R Z5822 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3200 126),Z6664,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z798,(R Z4938 u93 93),Z798,Z798⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5507 u56 56) u120 120) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 Z2377 126),Z6022,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3454,Z6957,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3472,(R Z6982 u28 28),(R u1 Z4 1)⟩,⟨Z808,Z4944,Z808,Z808⟩,⟨Z1614,(R Z5514 u93 93),Z1614,Z1614⟩,⟨(R u126 Z2388 126),Z6036,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3707,(R Z7595 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1007 84),Z5040,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u99 Z1802 99),(R (R Z5605 u56 56) u120 120),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u54 Z2579 54),Z6244,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z450,Z4060,Z450,Z450⟩,⟨(R u71 Z1161 71),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u54 Z1940 54),(R (R Z5735 u56 56) u120 120),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6442,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z4457 u56 56) u120 120),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1375,(R Z5420 u93 93),Z1375,Z1375⟩,⟨Z2145,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2145,Z2145⟩,⟨(R u126 Z3209 126),Z6680,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3524,(R Z7132 u28 28),(R u65 Z29 65)⟩,⟨Z859,Z4964,Z859,Z859⟩,⟨Z1656,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1656,Z1656⟩,⟨(R Z2423 u15 15),Z6092,(R Z2423 u15 15),(R Z2423 u15 15)⟩⟩,⟨⟨Z296,Z3752,(R Z7694 u28 28),Z296⟩,⟨Z1023,Z5200,Z1023,Z1023⟩,⟨(R (R Z1842 u35 35) u44 44),Z5632,(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,⟨(R u99 Z2649 99),Z6298,(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨(R u76 Z480 76),Z4236,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u84 Z1209 84),(R Z5333 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1986 7),(R (R Z5765 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),Z6492,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4591,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u76 Z1426 76),(R Z5439 u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u108 Z2216 108),(R (R Z5854 u56 56) u120 120),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3323,Z6750,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R Z7354 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z904 84),Z4985,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1704 65),(R Z5560 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6134,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z3799,(R Z7762 u28 28),(R u71 Z331 71)⟩,⟨(R u54 Z1080 54),Z5237,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u108 Z1862 108),Z5655,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u84 Z2696 84),Z6348,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u76 Z525 76),Z4289,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1265 121),Z5355,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2035,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2035,Z2035⟩,⟨(R u57 Z3020 57),(R Z6536 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z702,(R (R Z4683 u56 56) u120 120),Z702,Z702⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5472 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2276 108),Z5958,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3373,Z6798,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3635,(R Z7522 u28 28),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z947 84),Z5013,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1750,(R (R Z5580 u93 93) u127 127),Z1750,Z1750⟩,⟨(R u57 Z2509 57),Z6188,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u1 Z392 1),Z3859,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1125 u118 118),(R Z5288 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1902,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1902,Z1902⟩,⟨(R Z2745 u61 61),Z6394,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4375 u93 93),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1338,(R Z5396 u127 127),Z1338,Z1338⟩,⟨(R Z2081 u120 120),(R (R Z5808 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3071,Z6594,Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z4727 u56 56) u120 120) u127 127),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨Z1564,(R Z5495 u117 117),Z1564,Z1564⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5990 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3424,(R Z6891 u28 28),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3491,(R Z6996 u28 28),(R u1 Z10 1)⟩,⟨(R u1 Z821 1),(R (R Z4949 u56 56) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1634,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1634,Z1634⟩,⟨(R u126 Z2394 126),Z6048,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R Z269 u8 8),Z3713,Z7624,(R Z269 u8 8)⟩,⟨(R u84 Z1011 84),(R (R Z5044 u56 56) u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5611,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R Z2607 u118 118),(R Z6256 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R Z461 u12 12),Z4089,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u71 Z1169 71),Z5317,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1959,Z5741,Z1959,Z1959⟩,⟨(R (R Z2877 u117 117) u127 127),Z6452,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z638,Z4477,Z638,Z638⟩,⟨Z1381,(R Z5425 u93 93),Z1381,Z1381⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z5836 u56 56) u120 120) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6702,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3548,Z7147,(R u65 Z33 65)⟩,⟨Z884,(R Z4969 u93 93),Z884,Z884⟩,⟨(R u1 Z1666 1),(R Z5544 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2429,Z6102,Z2429,Z2429⟩⟩,⟨⟨(R u7 Z312 7),Z3758,(R Z7738 u28 28),(R u7 Z312 7)⟩,⟨Z1044,(R Z5207 u127 127),Z1044,Z1044⟩,⟨(R u99 Z1847 99),(R Z5639 u117 117),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u99 Z2658 99),Z6308,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z484,(R (R Z4244 u56 56) u120 120),Z484,Z484⟩,⟨(R u84 Z1220 84),(R (R Z5339 u93 93) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1997 7),(R (R Z5771 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2959 121),Z6500,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z680,Z4623,Z680,Z680⟩,⟨(R u76 Z1430 76),Z5445,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u108 Z2222 108),(R (R Z5860 u56 56) u120 120),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3328,Z6766,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3596,(R Z7401 u28 28),(R u65 Z65 65)⟩,⟨Z908,Z4989,Z908,Z908⟩,⟨Z1724,(R (R Z5565 u93 93) u127 127),Z1724,Z1724⟩,⟨(R u108 Z2486 108),Z6150,(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u71 Z362 71),Z3818,Z7796,(R u71 Z362 71)⟩,⟨(R u54 Z1089 54),(R (R Z5244 u56 56) u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1873,Z5665,Z1873,Z1873⟩,⟨(R u84 Z2708 84),Z6358,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4303 u56 56) u120 120),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u121 Z1277 121),Z5366,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z5792 u117 117),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u57 Z3030 57),(R Z6550 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4699 u56 56) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1539 126),(R (R Z5478 u56 56) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5966,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3380,(R Z6845 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3658,(R Z7528 u28 28),(R u84 (R u76 Z181 76) 84)⟩,⟨Z961,Z5019,Z961,Z961⟩,⟨Z1756,(R (R (R Z5584 u56 56) u93 93) u120 120),Z1756,Z1756⟩,⟨(R u57 Z2522 57),(R Z6196 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u65 Z418 65),Z3863,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1129,Z5292,Z1129,Z1129⟩,⟨(R Z1921 u117 117),Z5710,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6406,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4387 u93 93),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1353,(R Z5402 u127 127),Z1353,Z1353⟩,⟨(R u57 Z2089 57),(R (R Z5814 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6610,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z785 76),Z4930,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1577 u15 15),(R Z5499 u117 117),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨Z2336,Z5998,Z2336,Z2336⟩,⟨Z3430,Z6896,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3500,Z7001,(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z4953,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1640,(R (R (R Z5529 u56 56) u93 93) u120 120),Z1640,Z1640⟩,⟨Z2404,Z6060,Z2404,Z2404⟩⟩,⟨⟨Z288,Z3719,(R Z7651 u28 28),Z288⟩,⟨(R u84 Z1015 84),(R Z5050 u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5616 u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R Z2612 u118 118),Z6272,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u76 Z469 76),Z4204,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u71 Z1175 71),(R Z5323 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1968,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1968,Z1968⟩,⟨(R u57 Z2947 57),Z6462,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z650 u93 93),Z4529,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1390,(R Z5429 u93 93),Z1390,Z1390⟩,⟨(R u108 Z2177 108),Z5841,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3306 126),Z6710,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,(R Z7217 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z891 84),(R (R (R Z4976 u56 56) u93 93) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5549 u93 93),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2449,Z6116,Z2449,Z2449⟩⟩,⟨⟨(R u71 Z318 71),Z3763,(R Z7743 u28 28),(R u71 Z318 71)⟩,⟨(R Z1070 u93 93),(R Z5222 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u99 Z1851 99),(R (R Z5644 u56 56) u120 120),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2668,Z6316,Z2668,Z2668⟩⟩,⟨⟨Z493,Z4264,Z493,Z493⟩,⟨Z1235,Z5344,Z1235,Z1235⟩,⟨(R u71 Z2013 71),(R (R Z5776 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2963 121),Z6516,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z687,(R Z4647 u127 127),Z687,Z687⟩,⟨(R u84 Z1435 84),Z5455,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u99 Z2233 99),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3341,Z6779,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R Z7444 u28 28),(R u65 Z69 65)⟩,⟨Z917,(R (R Z4999 u56 56) u120 120),Z917,Z917⟩,⟨Z1735,(R (R Z5571 u93 93) u127 127),Z1735,Z1735⟩,⟨(R u108 Z2491 108),Z6164,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u71 Z366 71),Z3825,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1104,(R (R Z5265 u56 56) u120 120),Z1104,Z1104⟩,⟨Z1883,Z5678,Z1883,Z1883⟩,⟨(R u54 Z2722 54),Z6366,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4319,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5372 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2058,(R Z5798 u117 117),Z2058,Z2058⟩,⟨(R u57 Z3034 57),(R Z6562 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1545 126),Z5483,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5974,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3386,Z6855,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z194,Z3666,Z7538,Z194⟩,⟨(R u84 Z999 84),Z5030,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1760,Z5590,Z1760,Z1760⟩,⟨(R u121 Z2547 121),Z6214,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z427 65),Z3875,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1139 7),(R (R Z5300 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1925,Z5719,Z1925,Z1925⟩,⟨Z2825,Z6414,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z593 76),(R Z4399 u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1363 u28 28),(R Z5407 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2117 121),(R Z5819 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3195 126),Z6628,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z4934 u56 56) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1585,(R Z5504 u117 117),Z1585,Z1585⟩,⟨Z2345,Z6012,Z2345,Z2345⟩,⟨Z3446,(R Z6922 u28 28),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R Z7085 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z4959,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1652,(R Z5535 u93 93),Z1652,Z1652⟩,⟨Z2412,Z6080,Z2412,Z2412⟩⟩,⟨⟨Z292,Z3737,Z7679,Z292⟩,⟨(R u84 Z1019 84),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1834,Z5626,Z1834,Z1834⟩,⟨(R Z2637 u35 35),Z6286,(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨Z476,Z4224,Z476,Z476⟩,⟨(R (R Z1203 u8 8) u20 20),(R Z5327 u93 93),(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R Z1975 u118 118),(R (R (R Z5751 u56 56) u120 120) u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2951 121),Z6482,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z654,Z4555,Z654,Z654⟩,⟨Z1421,Z5435,Z1421,Z1421⟩,⟨(R (R Z2210 u35 35) u44 44),(R Z5848 u117 117),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z3319,Z6723,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R Z7297 u28 28),(R u1 Z41 1)⟩,⟨Z899,Z4980,Z899,Z899⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5553 u93 93),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2453 u127 127),Z6126,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u71 Z324 71),Z3783,(R Z7754 u28 28),(R u71 Z324 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5231 u93 93) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1857,(R (R Z5649 u117 117) u127 127),Z1857,Z1857⟩,⟨(R (R Z2689 u20 20) u56 56),Z6332,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),Z4279,(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨(R u57 Z1245 57),(R Z5348 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6528,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z695,(R (R Z4661 u56 56) u120 120),Z695,Z695⟩,⟨(R u76 Z1439 76),(R (R Z5461 u56 56) u120 120),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z5871 u117 117) u127 127),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3355,Z6784,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3618,(R Z7502 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z941 u20 20),(R Z5008 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1743,(R Z5575 u93 93),Z1743,Z1743⟩,⟨(R u108 Z2499 108),Z6178,(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R u71 Z370 71),Z3837,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1114,(R Z5273 u117 117),Z1114,Z1114⟩,⟨Z1894,Z5693,Z1894,Z1894⟩,⟨Z2731,Z6382,Z2731,Z2731⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4359 u56 56) u120 120),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1322,(R Z5381 u127 127),Z1322,Z1322⟩,⟨(R Z2077 u120 120),Z5802,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3058 121),Z6572,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4720 u117 117) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1555,Z5488,Z1555,Z1555⟩,⟨Z2308,Z5982,Z2308,Z2308⟩,⟨Z3413,Z6887,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3690,(R Z7589 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1003 84),Z5036,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1764,Z5601,Z1764,Z1764⟩,⟨(R u54 Z2567 54),Z6228,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨Z436,Z3883,Z436,Z436⟩,⟨(R u7 Z1146 7),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1931,(R (R Z5729 u56 56) u120 120),Z1931,Z1931⟩,⟨Z2840,Z6430,Z2840,Z2840⟩⟩,⟨⟨Z609,(R (R (R Z4411 u56 56) u93 93) u120 120),Z609,Z609⟩,⟨Z1369,(R (R Z5415 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u121 Z2125 121),(R (R Z5825 u56 56) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3202 126),Z6666,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z800,Z4939,Z800,Z800⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5508 u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2380 126),Z6026,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3456,(R Z6961 u28 28),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3475,Z6990,(R u1 Z5 1)⟩,⟨Z811,Z4945,Z811,Z811⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5515 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2390 126),Z6040,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z247,Z3708,(R Z7596 u28 28),Z247⟩,⟨(R u84 Z1008 84),(R Z5041 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u99 Z1803 99),Z5606,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R Z2584 u58 58),Z6248,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z458,(R Z4065 u93 93),Z458,Z458⟩,⟨(R u71 Z1163 71),(R Z5312 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1951,Z5736,Z1951,Z1951⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6446,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4459 u56 56) u120 120),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1376,(R Z5421 u93 93),Z1376,Z1376⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5833 u117 117),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6682,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3545,(R Z7134 u28 28),(R u65 Z30 65)⟩,⟨Z864,(R Z4965 u127 127),Z864,Z864⟩,⟨Z1657,(R Z5540 u93 93),Z1657,Z1657⟩,⟨(R Z2425 u15 15),Z6094,(R Z2425 u15 15),(R Z2425 u15 15)⟩⟩,⟨⟨Z297,Z3754,(R Z7696 u28 28),Z297⟩,⟨Z1025,Z5202,Z1025,Z1025⟩,⟨(R Z1844 u44 44),Z5633,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u99 Z2651 99),Z6300,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4237 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1210,(R Z5334 u93 93),Z1210,Z1210⟩,⟨(R u7 Z1987 7),Z5766,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),(R Z6494 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4595,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1427,(R (R Z5440 u56 56) u120 120),Z1427,Z1427⟩,⟨(R u108 (R u99 Z2217 99) 108),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,⟨Z3324,(R Z6754 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3593,(R Z7357 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z905 84),Z4986,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1712,(R (R Z5562 u93 93) u117 117),Z1712,Z1712⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6136,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z3800,(R Z7767 u28 28),(R u71 Z332 71)⟩,⟨Z1082,Z5240,Z1082,Z1082⟩,⟨Z1863,Z5656,Z1863,Z1863⟩,⟨(R u84 Z2701 84),Z6350,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u76 Z526 76),Z4291,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u121 Z1270 121),Z5356,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2041,(R Z5788 u127 127),Z2041,Z2041⟩,⟨(R u57 Z3021 57),(R Z6538 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z703,(R (R Z4684 u56 56) u120 120),Z703,Z703⟩,⟨(R (R Z1470 u30 30) u61 61),Z5473,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5960,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3375,(R Z6808 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3641,(R Z7523 u28 28),(R (R Z163 u8 8) u12 12)⟩,⟨(R u84 Z948 84),Z5014,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1752,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z1752,Z1752⟩,⟨(R u57 Z2512 57),Z6190,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u1 Z398 1),Z3860,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1126 u118 118),(R (R Z5289 u56 56) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1908,(R (R Z5704 u117 117) u127 127),Z1908,Z1908⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6398,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4377 u93 93),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1339,Z5397,Z1339,Z1339⟩,⟨(R Z2082 u120 120),(R Z5810 u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6596,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R Z4923 u93 93),(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨Z1566,(R (R Z5496 u56 56) u120 120),Z1566,Z1566⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5992 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3425,Z6892,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3493,(R Z6998 u28 28),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z4950,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1635,(R Z5519 u93 93),Z1635,Z1635⟩,⟨Z2401,Z6050,Z2401,Z2401⟩⟩,⟨⟨(R Z270 u8 8),Z3715,(R Z7633 u28 28),(R Z270 u8 8)⟩,⟨(R u84 Z1012 84),Z5045,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5613 u117 117),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R Z2608 u118 118),Z6260,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R Z462 u12 12),Z4092,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u71 Z1171 71),Z5318,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1961,(R Z5742 u127 127),Z1961,Z1961⟩,⟨(R u57 Z2940 57),(R Z6454 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4497 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1384,(R Z5426 u93 93),Z1384,Z1384⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5837 u127 127),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6704,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3550,Z7165,(R (R u65 Z34 65) u67 67)⟩,⟨(R Z885 u20 20),(R Z4971 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1668 1),(R Z5545 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2438,Z6104,Z2438,Z2438⟩⟩,⟨⟨(R u7 Z313 7),Z3759,(R Z7739 u28 28),(R u7 Z313 7)⟩,⟨Z1046,Z5215,Z1046,Z1046⟩,⟨(R u99 Z1848 99),(R (R Z5640 u56 56) u120 120),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u99 Z2659 99),(R Z6310 u28 28),(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z485,Z4248,Z485,Z485⟩,⟨Z1222,Z5341,Z1222,Z1222⟩,⟨(R u71 Z2007 71),Z5772,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2960 121),Z6502,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z681,(R Z4635 u117 117),Z681,Z681⟩,⟨(R u84 Z1431 84),Z5446,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 (R u99 Z2223 99) 108),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,⟨Z3333,Z6767,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3609,(R Z7413 u28 28),(R u65 Z66 65)⟩,⟨Z909,(R Z4990 u127 127),Z909,Z909⟩,⟨Z1726,(R (R Z5568 u93 93) u117 117),Z1726,Z1726⟩,⟨(R u108 Z2487 108),Z6152,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u71 Z363 71),Z3821,Z7817,(R u71 Z363 71)⟩,⟨(R u54 Z1092 54),(R Z5246 u127 127),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1874,(R (R Z5669 u56 56) u120 120),Z1874,Z1874⟩,⟨(R u84 Z2712 84),Z6360,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4304 u56 56) u120 120),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1282 u93 93),(R Z5369 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R Z5793 u56 56) u120 120),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u57 Z3031 57),(R Z6552 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4700 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1541 126),Z5479,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5968,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3382,(R Z6846 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3661,(R Z7529 u28 28),(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z969 u67 67),(R Z5020 u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1757,(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),Z1757,Z1757⟩,⟨(R u121 Z2535 121),Z6200,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3864,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1132 7),(R Z5294 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1922 u117 117),(R (R Z5714 u56 56) u120 120),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6408,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4389 u93 93),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1355,(R Z5404 u117 117),Z1355,Z1355⟩,⟨(R u57 Z2095 57),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u108 Z3117 108),Z6618,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z788,Z4931,Z788,Z788⟩,⟨(R Z1578 u15 15),(R (R Z5500 u56 56) u120 120),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2339,Z6006,Z2339,Z2339⟩,⟨Z3441,Z6898,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3501,(R Z7043 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),Z4955,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1641,(R Z5532 u93 93),Z1641,Z1641⟩,⟨Z2406,(R Z6064 u28 28),Z2406,Z2406⟩⟩,⟨⟨Z289,Z3722,Z7652,Z289⟩,⟨(R u84 Z1016 84),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1818,Z5618,Z1818,Z1818⟩,⟨Z2613,Z6276,Z2613,Z2613⟩⟩,⟨⟨(R u76 Z470 76),Z4212,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1177,(R (R Z5324 u56 56) u120 120),Z1177,Z1177⟩,⟨(R Z1971 u118 118),(R Z5748 u117 117),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6472,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4540 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1391,(R (R Z5430 u93 93) u127 127),Z1391,Z1391⟩,⟨Z2180,(R Z5842 u127 127),Z2180,Z2180⟩,⟨(R (R Z3315 u120 120) u127 127),Z6712,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3569,(R Z7252 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z892 84),(R Z4977 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1692 65),(R (R Z5550 u93 93) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2450 u127 127),Z6118,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z3776,(R Z7745 u28 28),(R u71 Z320 71)⟩,⟨(R Z1072 u117 117),(R Z5224 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u108 (R u99 Z1852 99) 108),(R Z5646 u127 127),(R u108 (R u99 Z1852 99) 108),(R u108 (R u99 Z1852 99) 108)⟩,⟨Z2669,Z6318,Z2669,Z2669⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z4267,(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R u57 Z1239 57),Z5345,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5777,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2964 121),Z6522,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z689,(R Z4648 u127 127),Z689,Z689⟩,⟨(R u76 Z1436 76),Z5456,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u108 Z2269 108),(R Z5868 u127 127),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3351,Z6780,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R Z7445 u28 28),(R u65 Z70 65)⟩,⟨Z935,(R Z5001 u127 127),Z935,Z935⟩,⟨Z1738,(R Z5572 u93 93),Z1738,Z1738⟩,⟨Z2495,Z6168,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z367 71),Z3830,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1105,Z5266,Z1105,Z1105⟩,⟨Z1885,(R (R Z5684 u56 56) u120 120),Z1885,Z1885⟩,⟨(R u54 Z2723 54),Z6368,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u76 Z577 76),Z4328,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5374,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2067,(R (R Z5799 u56 56) u120 120),Z2067,Z2067⟩,⟨(R u121 Z3046 121),(R Z6566 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4713 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1546 126),(R Z5484 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5976,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3388,Z6884,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3668,(R Z7568 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1000 84),(R Z5032 u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1761,Z5591,Z1761,Z1761⟩,⟨(R u121 Z2548 121),Z6216,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z428 65),Z3880,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1141 7),Z5301,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u54 Z1927 54),(R (R Z5722 u56 56) u120 120),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2836,Z6416,Z2836,Z2836⟩⟩,⟨⟨Z599,(R (R Z4405 u93 93) u117 117),Z599,Z599⟩,⟨(R Z1364 u28 28),(R (R Z5409 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2119 121),(R (R Z5820 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3198 126),Z6656,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z796 76),(R Z4936 u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1600 u93 93),(R (R Z5505 u117 117) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2346,Z6018,Z2346,Z2346⟩,⟨Z3449,(R Z6936 u28 28),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R Z7097 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z4960,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1653,(R Z5536 u93 93),Z1653,Z1653⟩,⟨Z2413,Z6082,Z2413,Z2413⟩⟩,⟨⟨Z293,Z3739,Z7686,Z293⟩,⟨(R u84 Z1020 84),(R Z5056 u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1837,(R (R Z5629 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u99 Z2642 99),Z6288,(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨(R u76 Z477 76),Z4227,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5329 u93 93),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R Z1976 u118 118),(R Z5752 u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2952 121),Z6484,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z657,Z4559,Z657,Z657⟩,⟨(R u84 Z1422 84),Z5436,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2212 u44 44),(R (R Z5850 u56 56) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3320,(R Z6738 u28 28),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R Z7310 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z901 84),Z4981,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5555 u93 93) u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2454,Z6128,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z325 71),Z3784,(R Z7757 u28 28),(R u71 Z325 71)⟩,⟨Z1076,(R (R (R Z5232 u56 56) u93 93) u120 120),Z1076,Z1076⟩,⟨(R u108 Z1858 108),(R (R Z5650 u56 56) u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6338,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R Z519 u15 15),Z4283,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u57 Z1248 57),(R (R Z5349 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5784 u117 117),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6530,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z699,(R (R Z4663 u56 56) u120 120),Z699,Z699⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5463 u127 127),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u108 Z2273 108),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3357,Z6793,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3619,Z7510,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),(R (R Z5009 u56 56) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1744,(R (R Z5576 u93 93) u127 127),Z1744,Z1744⟩,⟨Z2500,Z6180,Z2500,Z2500⟩⟩,⟨⟨Z386,Z3840,Z386,Z386⟩,⟨Z1116,(R (R Z5274 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1895,(R (R Z5695 u56 56) u120 120),Z1895,Z1895⟩,⟨Z2732,Z6384,Z2732,Z2732⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z4369 u93 93),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1328,(R (R Z5387 u56 56) u120 120),Z1328,Z1328⟩,⟨Z2078,(R (R Z5804 u56 56) u120 120),Z2078,Z2078⟩,⟨(R u121 Z3059 121),Z6580,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z754,(R (R Z4721 u56 56) u120 120),Z754,Z754⟩,⟨Z1557,(R (R Z5491 u56 56) u120 120),Z1557,Z1557⟩,⟨Z2310,Z5984,Z2310,Z2310⟩,⟨Z3415,Z6888,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3691,(R Z7591 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1004 84),Z5037,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u99 Z1794 99),Z5602,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u54 Z2572 54),Z6232,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨Z440,Z3885,Z440,Z440⟩,⟨(R u7 Z1148 7),(R Z5308 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u54 Z1934 54),(R Z5731 u127 127),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R Z2848 u56 56),Z6432,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z618,(R (R (R Z4412 u56 56) u93 93) u120 120),Z618,Z618⟩,⟨Z1372,(R (R (R Z5416 u56 56) u120 120) u127 127),Z1372,Z1372⟩,⟨(R u121 Z2126 121),Z5826,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3203 126),Z6668,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z801 76),Z4940,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1604 u127 127),(R Z5511 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2382 126),Z6028,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3469,Z6965,Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3488,(R Z6993 u28 28),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z4946,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5516 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2391 126),Z6044,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z267,Z3710,Z7597,Z267⟩,⟨(R u84 Z1009 84),Z5042,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u99 Z1805 99),Z5609,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2589,Z6252,Z2589,Z2589⟩⟩,⟨⟨Z459,(R Z4067 u93 93),Z459,Z459⟩,⟨(R u71 Z1165 71),(R Z5313 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1954,(R Z5737 u127 127),Z1954,Z1954⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6448,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z629,Z4461,Z629,Z629⟩,⟨Z1378,(R Z5423 u93 93),Z1378,Z1378⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5834 u117 117) u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3231,Z6686,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,(R Z7135 u28 28),(R u65 Z31 65)⟩,⟨Z873,(R Z4966 u93 93),Z873,Z873⟩,⟨Z1658,(R (R Z5541 u93 93) u127 127),Z1658,Z1658⟩,⟨(R Z2427 u15 15),Z6098,(R Z2427 u15 15),(R Z2427 u15 15)⟩⟩,⟨⟨Z298,Z3756,(R Z7733 u28 28),Z298⟩,⟨Z1032,(R Z5204 u117 117),Z1032,Z1032⟩,⟨(R u99 Z1845 99),(R (R Z5635 u56 56) u120 120),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u99 Z2655 99),Z6304,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4240 u117 117),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u84 Z1213 84),(R (R (R Z5337 u56 56) u93 93) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1992 7),(R Z5767 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R Z6496 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4607 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5441,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u108 (R u99 Z2220 99) 108),(R Z5858 u117 117),(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,⟨Z3325,Z6764,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3594,(R Z7359 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z906 84),(R Z4987 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1714,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1714,Z1714⟩,⟨(R u108 Z2481 108),Z6138,(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3806,(R Z7768 u28 28),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u54 Z1083 54),Z5241,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u108 Z1864 108),(R (R Z5660 u56 56) u120 120),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u84 Z2702 84),Z6352,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u76 Z529 76),Z4292,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u121 Z1271 121),(R (R Z5360 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2052 u8 8),Z5789,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u57 Z3022 57),(R Z6546 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z704,(R Z4689 u127 127),Z704,Z704⟩,⟨(R (R Z1471 u30 30) u61 61),Z5474,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5962,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3376,(R Z6840 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3652,(R Z7525 u28 28),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z950 84),Z5016,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1754,(R (R Z5582 u93 93) u117 117),Z1754,Z1754⟩,⟨(R u57 Z2518 57),Z6192,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u1 Z405 1),Z3861,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1127 u118 118),Z5290,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1919,(R (R Z5705 u56 56) u120 120),Z1919,Z1919⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6400,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4380 u93 93),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1340,(R (R Z5400 u56 56) u120 120),Z1340,Z1340⟩,⟨Z2083,(R (R (R Z5811 u56 56) u117 117) u120 120),Z2083,Z2083⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6600,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),Z4924,(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨Z1568,Z5497,Z1568,Z1568⟩,⟨Z2330,Z5994,Z2330,Z2330⟩,⟨Z3427,Z6893,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3495,(R Z6999 u28 28),(R u1 Z13 1)⟩,⟨(R u1 Z825 1),(R Z4951 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1637,(R (R Z5520 u93 93) u127 127),Z1637,Z1637⟩,⟨Z2402,Z6052,Z2402,Z2402⟩⟩,⟨⟨(R Z271 u8 8),Z3716,Z7641,(R Z271 u8 8)⟩,⟨(R u84 Z1013 84),(R Z5046 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5614 u56 56) u120 120),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2610,Z6262,Z2610,Z2610⟩⟩,⟨⟨(R Z463 u12 12),Z4100,(R Z463 u12 12),(R Z463 u12 12)⟩,⟨(R u71 Z1172 71),Z5319,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1963,(R (R Z5744 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u57 Z2941 57),(R Z6456 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z647,(R (R Z4504 u56 56) u120 120),Z647,Z647⟩,⟨Z1388,(R (R Z5427 u93 93) u117 117),Z1388,Z1388⟩,⟨(R u108 Z2164 108),(R Z5839 u117 117),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3302 126),Z6706,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨Z35,Z3563,(R Z7178 u28 28),Z35⟩,⟨(R Z887 u20 20),(R Z4973 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1669 1),(R (R Z5547 u93 93) u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2440,Z6108,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z316 7),Z3760,(R Z7740 u28 28),(R u7 Z316 7)⟩,⟨Z1047,(R Z5218 u117 117),Z1047,Z1047⟩,⟨(R u108 (R u99 Z1849 99) 108),Z5641,(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨Z2661,(R Z6312 u28 28),Z2661,Z2661⟩⟩,⟨⟨Z486,(R Z4249 u127 127),Z486,Z486⟩,⟨(R u84 Z1225 84),Z5342,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5773 u127 127),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2961 121),Z6512,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z683,(R Z4636 u117 117),Z683,Z683⟩,⟨(R u76 Z1432 76),(R (R Z5451 u56 56) u120 120),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u108 (R u99 Z2224 99) 108),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,⟨Z3337,(R Z6769 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3610,(R Z7424 u28 28),(R u65 Z67 65)⟩,⟨Z910,Z4991,Z910,Z910⟩,⟨Z1729,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1729,Z1729⟩,⟨Z2489,Z6160,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z364 71),Z3823,Z7834,(R u71 Z364 71)⟩,⟨(R u54 Z1095 54),(R (R Z5255 u56 56) u120 120),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1876,Z5670,Z1876,Z1876⟩,⟨(R Z2713 u120 120),(R Z6362 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4309 u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1288,(R (R Z5370 u56 56) u120 120),Z1288,Z1288⟩,⟨(R (R Z2056 u8 8) u56 56),Z5794,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u57 Z3032 57),(R Z6558 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4709 u56 56) u117 117) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1542 126),(R Z5480 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5970,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3384,(R Z6847 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3663,(R Z7530 u28 28),(R u84 Z186 84)⟩,⟨(R u84 Z997 84),(R (R Z5026 u56 56) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1758,(R (R Z5586 u93 93) u127 127),Z1758,Z1758⟩,⟨(R u121 Z2541 121),Z6202,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3866,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),(R (R Z5295 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1923 u117 117),Z5715,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6410 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4391 u93 93),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1358,(R (R Z5405 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u57 Z2097 57),(R Z5816 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3119,Z6622,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z790 76),Z4932,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1579 u15 15),(R Z5502 u127 127),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2342,Z6008,Z2342,Z2342⟩,⟨Z3443,Z6899,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,(R Z7058 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),Z4956,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1642,(R Z5533 u93 93),Z1642,Z1642⟩,⟨Z2407,Z6068,Z2407,Z2407⟩⟩,⟨⟨Z290,Z3733,Z7655,Z290⟩,⟨(R u84 Z1017 84),(R (R Z5053 u117 117) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1830,(R (R Z5622 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2620,Z6282,Z2620,Z2620⟩⟩,⟨⟨Z472,Z4213,Z472,Z472⟩,⟨Z1182,Z5325,Z1182,Z1182⟩,⟨(R Z1973 u118 118),(R (R Z5749 u117 117) u127 127),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2949 121),Z6474,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z652,(R (R Z4543 u56 56) u120 120),Z652,Z652⟩,⟨Z1392,Z5432,Z1392,Z1392⟩,⟨Z2187,(R (R Z5844 u56 56) u120 120),Z2187,Z2187⟩,⟨Z3317,Z6713,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3570,(R Z7255 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z894 84),(R (R Z4978 u93 93) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1694 65),(R Z5551 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2451 u127 127),Z6120,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u71 Z321 71),Z3780,(R Z7746 u28 28),(R u71 Z321 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5225 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u108 (R u99 Z1853 99) 108),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨Z2674,Z6328,Z2674,Z2674⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z4275,(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R u57 Z1242 57),Z5346,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2018 71),(R Z5778 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6524,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z692,Z4652,Z692,Z692⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5458,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u108 Z2270 108),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3352,Z6781,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,(R Z7448 u28 28),(R u65 Z71 65)⟩,⟨(R Z938 u20 20),Z5003,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1739,(R (R Z5573 u93 93) u117 117),Z1739,Z1739⟩,⟨(R u108 Z2497 108),Z6172,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u71 Z368 71),Z3833,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1108,(R Z5267 u127 127),Z1108,Z1108⟩,⟨Z1888,(R (R Z5690 u56 56) u120 120),Z1888,Z1888⟩,⟨(R u54 Z2726 54),Z6370,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u76 Z578 76),Z4340,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5375,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2069,Z5800,Z2069,Z2069⟩,⟨(R u121 Z3047 121),(R Z6568 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4715 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1553,(R (R Z5485 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u108 Z2289 108),Z5978,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3390,Z6885,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3670,(R Z7578 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z5033 u56 56) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1762,(R (R Z5595 u56 56) u120 120),Z1762,Z1762⟩,⟨Z2560,Z6224,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z430 65),Z3881,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1143 7),(R Z5302 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1928,Z5723,Z1928,Z1928⟩,⟨Z2837,Z6418,Z2837,Z2837⟩⟩,⟨⟨Z605,(R (R Z4408 u93 93) u117 117),Z605,Z605⟩,⟨(R Z1365 u28 28),(R (R (R Z5412 u56 56) u117 117) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2121 121),Z5821,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3199 126),Z6662,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z797 76),Z4937,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5506 u56 56) u120 120),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2347,Z6020,Z2347,Z2347⟩,⟨Z3452,(R Z6949 u28 28),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,(R Z7118 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z4962 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1654,(R Z5537 u93 93),Z1654,Z1654⟩,⟨Z2415,Z6084,Z2415,Z2415⟩⟩,⟨⟨Z294,Z3741,(R Z7691 u28 28),Z294⟩,⟨(R u84 Z1021 84),Z5197,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1839 u35 35) u44 44),Z5630,(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨(R u99 Z2645 99),Z6292,(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨(R u76 Z478 76),Z4228,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u56 56),(R Z5330 u93 93),(R (R (R Z1205 u8 8) u20 20) u56 56),(R (R (R Z1205 u8 8) u20 20) u56 56)⟩,⟨Z1977,(R (R Z5758 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u121 Z2953 121),Z6486,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z663,(R (R Z4579 u56 56) u120 120),Z663,Z663⟩,⟨(R u76 Z1423 76),Z5437,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2213 u35 35) u44 44),(R (R (R Z5851 u56 56) u120 120) u127 127),(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨Z3321,Z6743,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,(R Z7322 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z902 84),Z4983,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R (R Z5556 u56 56) u93 93) u120 120),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2463,(R Z6130 u28 28),Z2463,Z2463⟩⟩,⟨⟨(R u71 Z326 71),Z3789,(R Z7760 u28 28),(R u71 Z326 71)⟩,⟨Z1077,(R (R Z5234 u93 93) u127 127),Z1077,Z1077⟩,⟨(R u108 Z1859 108),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2694,Z6340,Z2694,Z2694⟩⟩,⟨⟨(R u76 Z522 76),Z4284,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u57 Z1253 57),Z5350,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u71 Z2023 71),(R (R Z5785 u117 117) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,Z6532,Z3018,Z3018⟩⟩,⟨⟨Z700,Z4667,Z700,Z700⟩,⟨Z1458,Z5466,Z1458,Z1458⟩,⟨(R u108 Z2274 108),Z5954,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3359,(R Z6796 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3620,(R Z7512 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,Z5010,Z943,Z943⟩,⟨Z1746,(R (R Z5577 u93 93) u117 117),Z1746,Z1746⟩,⟨Z2504,Z6182,Z2504,Z2504⟩⟩,⟨⟨Z387,Z3854,Z387,Z387⟩,⟨Z1119,(R Z5276 u127 127),Z1119,Z1119⟩,⟨Z1897,Z5696,Z1897,Z1897⟩,⟨Z2735,Z6390,Z2735,Z2735⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4371 u93 93),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1336,Z5391,Z1336,Z1336⟩,⟨(R Z2079 u120 120),Z5805,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3060 121),Z6584,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z758,(R (R Z4723 u56 56) u120 120),Z758,Z758⟩,⟨Z1558,Z5492,Z1558,Z1558⟩,⟨(R (R Z2316 u46 46) u61 61),Z5986,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3417,Z6889,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3692,(R Z7592 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1005 84),(R Z5038 u117 117),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u99 Z1797 99),Z5603,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u54 Z2573 54),Z6236,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨Z446,Z3886,Z446,Z446⟩,⟨(R u7 Z1149 7),(R (R Z5309 u117 117) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u54 Z1936 54),Z5732,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R Z2849 u56 56),Z6438,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4416 u93 93),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1373,(R Z5417 u127 127),Z1373,Z1373⟩,⟨(R u121 Z2128 121),(R Z5827 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),Z6670,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z803 76),Z4941,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5512 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2384 126),Z6030,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3470,(R Z6972 u28 28),Z3470,Z3470⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41843 ok41843)
