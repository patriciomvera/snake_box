import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s40599 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 7453376395475658784780) (lf 57349)) (node (lf 106113677910173) (lf 9060728908) (lf 106113677910173) (lf 106113677910173)) (node (lf 11953940561512800755716) (lf 7379517379178834346028) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 125909249589412) (lf 9150548940839411433544) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 9740205143286557491204) (lf 123154631229464) (lf 8191075027137100775446) (lf 9740205143286557491204)) (node (lf 11879637129) (lf 136348502573176) (lf 11879637129) (lf 11879637129)) (node (lf 50033081294923) (lf 900818886621462580) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194343) (lf 1080981566769725526) (lf 16175194343) (lf 16175194343))) (node (node (lf 5436219409) (lf 98965375254580) (lf 8191120068630932701216) (lf 5436219409)) (node (lf 1071953480082866342) (lf 1080973869248479256) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1761491) (lf 1080963973643862070) (lf 1761491) (lf 1761491)) (node (lf 8523735135) (lf 675614716802023432) (lf 8523735135) (lf 8523735135))) (node (node (lf 1269787) (lf 136348770959418) (lf 891809489148756016) (lf 1269787)) (node (lf 1107986125593821334) (lf 981870486714007580) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 794715) (lf 1117015860944044090) (lf 794715) (lf 794715)) (node (lf 3227941) (lf 6124985642184786214924) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204357) (lf 3228009) (lf 8191029990041315360788) (lf 1204357)) (node (lf 2886000675) (lf 117656200593419) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 864785694911365164) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720846534) (lf 1035937873914544200) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 24740957921293) (lf 819740903416971292) (lf 101165136805910) (lf 24740957921293)) (node (lf 10994520702000933650442) (lf 819749693805658136) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5167947789) (lf 8265123228703135580212) (lf 5167947789) (lf 5167947789)) (node (lf 141303419363505) (lf 8855464099248444571744) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10134659219) (lf 100064618299446) (lf 6272640672762163413028) (lf 10134659219)) (node (lf 106114751766673) (lf 1117010363385823256) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775721031) (lf 1008906380545622070) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326211) (lf 720650713075810312) (lf 3326211) (lf 3326211))) (node (node (lf 2214830107) (lf 1026926277485690944) (lf 114361558040656) (lf 2214830107)) (node (lf 12685058221) (lf 900805692481929244) (lf 12685058221) (lf 12685058221)) (node (lf 105785658223678075989245982) (lf 8855337980866691924032) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244337) (lf 828744804203675660) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3539321) (lf 6493992585651732906004) (lf 1409359877)) (node (lf 55528894341157) (lf 1035951068658057312) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489704943750) (lf 981879285223211052) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621357445350457416) (lf 1080987063388209228) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 253963) (lf 85770362912779) (lf 7674566195271317061658) (lf 253963)) (node (lf 103915460059301) (lf 1116991671687872536) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198023) (lf 1080962875072053300) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 1080990362862747750) (lf 1859795) (lf 1859795))) (node (node (lf 10537312389) (lf 1035927976698888203) (lf 828755801064947750) (lf 10537312389)) (node (lf 819754100241744018) (lf 1117019159478976536) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1108007568553951430) (lf 1026926274868150330) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3211535) (lf 828755799051681800) (lf 3211535) (lf 3211535))) (node (node (lf 846764701413228692) (lf 963880280748900424) (lf 8191291228506517274698) (lf 846764701413228692)) (node (lf 175926222913568) (lf 8043744272225569259548) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690018385) (lf 963875881829974080) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162431) (lf 7305631306099873546252) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221666949) (lf 100064618266648) (lf 7674755343157132083220) (lf 13221666949)) (node (lf 1368103) (lf 1117018059967332363) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 8855256909476329340980) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974509) (lf 8855419057754612645974) (lf 1974509) (lf 1974509))) (node (node (lf 1433735) (lf 1026915282369413164) (lf 936849887898239002) (lf 1433735)) (node (lf 3288719403) (lf 126450682773528) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573321) (lf 8412580088802280210486) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577781975) (lf 5903624711100845686792) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870385950048390) (lf 5100748811) (lf 7305703380186586021930) (lf 963870385950048390)) (node (lf 846777897163456660) (lf 8486313007608072929308) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12691792317210438467608) (lf 131948912148538) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3408153) (lf 882780299661443080) (lf 3408153) (lf 3408153))) (node (node (lf 10805829783) (lf 117657073008716) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 8486529180390187106332) (lf 5033746499) (lf 5033746499)) (node (lf 1876195) (lf 9150620994035402981440) (lf 1876195) (lf 1876195)) (node (lf 3227975) (lf 828755799320117260) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548869) (lf 3277145) (lf 8191291194421656813580) (lf 548869)) (node (lf 123705863938193) (lf 981902375839809622) (lf 123705863938193) (lf 123705863938193)) (node (lf 15369576645) (lf 8486322023603420708908) (lf 15369576645) (lf 15369576645)) (node (lf 6913024039) (lf 981894678385999944) (lf 6913024039) (lf 6913024039))) (node (node (lf 13490069641) (lf 126452897726488) (lf 738672808166719510) (lf 13490069641)) (node (lf 12416491657) (lf 810733698323546136) (lf 12416491657) (lf 12416491657)) (node (lf 12175256455500754599946) (lf 8855337974269622157364) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507192058031) (lf 8855446081551400173658) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14026940557) (lf 1008905281637974068) (lf 891813892027105312) (lf 14026940557)) (node (lf 62126769446957) (lf 119852807847960) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698602707) (lf 8486466144289054965814) (lf 14698602707) (lf 14698602707)) (node (lf 17249018049) (lf 6125012661583527231496) (lf 17249018049) (lf 17249018049))) (node (node (lf 85232590957989897477251082) (lf 900825487650652224) (lf 8781587024572645507120) (lf 85232590957989897477251082)) (node (lf 12953526455) (lf 1116978477548388380) (lf 12953526455) (lf 12953526455)) (node (lf 794653) (lf 1117018059967332410) (lf 794653) (lf 794653)) (node (lf 3260711) (lf 7231790286609372577804) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204359) (lf 3285391) (lf 828747003763834900) (lf 1204359)) (node (lf 11476967587) (lf 1026940571136852058) (lf 11476967587) (lf 11476967587)) (node (lf 127007083520195) (lf 9150485875051465343020) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108016365720617126) (lf 1026938369496236108) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81000834017446539126980612) (lf 900805696441352220) (lf 8191246163922941165590) (lf 81000834017446539126980612)) (node (lf 783720904639398026) (lf 1026915279751708696) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 8412724202890844700724) (lf 6376005711) (lf 6376005711)) (node (lf 1153054011731837136) (lf 9150621011627589025888) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10403111059) (lf 864791193341919286) (lf 7305676355290286866468) (lf 10403111059)) (node (lf 16174686353) (lf 1080983764853276696) (lf 16174686353) (lf 16174686353)) (node (lf 52232641372183) (lf 1026920779055136822) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 6493992579054663139336) (lf 3211529) (lf 3211529))) (node (node (lf 1946329101) (lf 1080969472745799744) (lf 130854232637528) (lf 1946329101)) (node (lf 4362559543) (lf 8486403079600620503068) (lf 4362559543) (lf 4362559543)) (node (lf 123710025162959) (lf 981890277923455040) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375413) (lf 6125012663782550487052) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483134469) (lf 3359103) (lf 6494019607249497178132) (lf 2483134469)) (node (lf 12148056227) (lf 1080987065200279648) (lf 12148056227) (lf 12148056227)) (node (lf 4899528773) (lf 9150611975841031946284) (lf 4899528773) (lf 4899528773)) (node (lf 16040960203) (lf 1080989262411497548) (lf 16040960203) (lf 16040960203))) (node (node (lf 647199) (lf 819749699509993516) (lf 6272640667264605274138) (lf 647199)) (node (lf 97318390243469) (lf 900819985864507416) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 963870381587251254) (lf 16040714439) (lf 16040714439)) (node (lf 2023543) (lf 5534653800828964536328) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1080963975456096310) (lf 891813892429758502) (lf 1237015)) (node (lf 1387137825643986964) (lf 136347898544152) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108007568553853078) (lf 109956263641146) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3326223) (lf 8191120055436793167880) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 1008916276754251848) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 9150548916650155622428) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345490641) (lf 8855419045659984740416) (lf 141302345490641) (lf 141302345490641)) (node (lf 3350935) (lf 8781370831999322030092) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 9328607256) (lf 6051225692985136201750) (lf 188423)) (node (lf 88859811120685952352403462) (lf 125353654730852) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436416009) (lf 1008905279020417076) (lf 5436416009) (lf 5436416009)) (node (lf 16175177901) (lf 8486511197877514797142) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695919) (lf 1116987273641295883) (lf 7674755346455666966554) (lf 1695919)) (node (lf 3154468903) (lf 900825483422728216) (lf 3154468903) (lf 3154468903)) (node (lf 132505178546321) (lf 900819986133090358) (lf 132505178546321) (lf 132505178546321)) (node (lf 2039929) (lf 7674512142180183867400) (lf 2039929) (lf 2039929))) (node (node (lf 13745439023113) (lf 117657073008698) (lf 891813892698193962) (lf 13745439023113)) (node (lf 11437512780695877238806) (lf 7379517370382741323804) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 1026938369496236090) (lf 1794139) (lf 1794139)) (node (lf 3195163) (lf 891787498916200456) (lf 3195163) (lf 3195163))) (node (node (lf 14966579351) (lf 123154631229516) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 8855473069064303984668) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 1116998269160849472) (lf 15504007363) (lf 15504007363)) (node (lf 3162443) (lf 8191120057635816423436) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286731) (lf 3244383) (lf 8781650055176219508748) (lf 286731)) (node (lf 1008894837821505680) (lf 1026938372113596502) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1026930679425286276) (lf 94563100737580) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61029808136231) (lf 9150593976835685220424) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 221195) (lf 131950724382744) (lf 8191102048734865047574) (lf 221195)) (node (lf 96768164659336) (lf 963856087935844376) (lf 96768164659336) (lf 96768164659336)) (node (lf 981897982089117834) (lf 1008905279020564532) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974385) (lf 8855464095949909688410) (lf 1974385) (lf 1974385))) (node (node (lf 11879587985) (lf 1035926877187244043) (lf 999900283084193824) (lf 11879587985)) (node (lf 11216124835161333661712) (lf 131948912148504) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14698569875) (lf 8486484158687564480566) (lf 14698569875) (lf 14698569875)) (node (lf 1157561459784024256) (lf 7453178234893030866952) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 120407194820755) (lf 105562445021248) (lf 107764488273988) (lf 120407194820755)) (node (lf 16711622837) (lf 7896071240443822080028) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 126452293746746) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195179) (lf 666609716570521612) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335435) (lf 3359091) (lf 8191048004439824875540) (lf 1335435)) (node (lf 12013854883) (lf 1080983766665396314) (lf 12013854883) (lf 12013854883)) (node (lf 118211393151171) (lf 1026915279751970860) (lf 118211393151171) (lf 118211393151171)) (node (lf 6913040457) (lf 117656200593484) (lf 6913040457) (lf 6913040457))) (node (node (lf 6346382602072256233604) (lf 1008892087498440732) (lf 999881586957287446) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 819754091852234776) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 8486529193584326639668) (lf 7449731147) (lf 7449731147)) (node (lf 1153054011731607728) (lf 1117015861346893920) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14161240211) (lf 963870384875814966) (lf 828759099465662500) (lf 14161240211)) (node (lf 3691421747) (lf 1080987063388209176) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215052822) (lf 9150666024534118629430) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3326217) (lf 6272640657369000624136) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 1116998268757737483) (lf 999906875724726340) (lf 86322065875085)) (node (lf 3959873583) (lf 963856087936237596) (lf 3959873583) (lf 3959873583)) (node (lf 1008928926708973774) (lf 1080969471202000960) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3522869) (lf 7305604284502109274124) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9463472261) (lf 9059893259) (lf 828759098391920660) (lf 9463472261)) (node (lf 12148121765) (lf 123154363039840) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453641) (lf 1080958477025542188) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040878251) (lf 1117019159478976588) (lf 16040878251) (lf 16040878251))) (node (node (lf 1187975) (lf 94563100622855) (lf 828755800259641370) (lf 1187975)) (node (lf 130303739076749) (lf 1116992771199516696) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 1035927976698921014) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147447) (lf 6272523563778688778248) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517438318590189256710) (lf 100064618856502) (lf 999900283486847014) (lf 84023517438318590189256710)) (node (lf 99517816152213) (lf 7379472334386467536924) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348761) (lf 1035937872303685690) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277077) (lf 882806691161735176) (lf 3277077) (lf 3277077))) (node (node (lf 6375612447) (lf 1035937874518523976) (lf 6375612447) (lf 6375612447)) (node (lf 1153027620096901296) (lf 8855419025868775440412) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140752589668560) (lf 8855446067257749012544) (lf 140752589668560) (lf 140752589668560)) (node (lf 3547567) (lf 7453223273088327909388) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 109960223064088) (lf 8191048005539336503318) (lf 1237127)) (node (lf 15503581351) (lf 126452897923174) (lf 15503581351) (lf 15503581351)) (node (lf 114912455614601) (lf 864790089602433076) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856897071) (lf 8486529212276024311894) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2214731789) (lf 819754091852234763) (lf 8781587012478017601562) (lf 2214731789)) (node (lf 7449468967) (lf 1035933474257109016) (lf 7449468967) (lf 7449468967)) (node (lf 1080978823360086160) (lf 8486403093894271664182) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 140754200477880) (lf 5903633718300100444168) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 48929945346057) (lf 125351036928011) (lf 999900283755282474) (lf 48929945346057)) (node (lf 135802102669479) (lf 8412535038512355262492) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066907) (lf 1008926169741606970) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326235) (lf 8191264170624869285896) (lf 3326235) (lf 3326235))) (node (node (lf 53328528777241) (lf 126452897726540) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161633475) (lf 1080949680932519964) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 1080973869248512072) (lf 1876069) (lf 1876069)) (node (lf 3293515) (lf 7305703363693911605260) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548899) (lf 3424613) (lf 828744804740546580) (lf 548899)) (node (lf 1008911880453062800) (lf 1080981565829988363) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 56630687899719) (lf 7896071249239915102252) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941383) (lf 9150611991234194735176) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1269899) (lf 9329164312) (lf 7305703369191469744150) (lf 1269899)) (node (lf 1400875) (lf 1035913683047514136) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 1116991671688069172) (lf 42336231399437) (lf 42336231399437)) (node (lf 7583965233) (lf 9150666044325327929434) (lf 7583965233) (lf 7583965233))) (node (node (lf 1204243) (lf 1116991672695062580) (lf 936836689329520672) (lf 1204243)) (node (lf 16174686383) (lf 1008923970718318616) (lf 16174686383) (lf 16174686383)) (node (lf 14094467220) (lf 8412724203990356328502) (lf 14094467220) (lf 14094467220)) (node (lf 3227907) (lf 6493974564656153624584) (lf 3227907) (lf 3227907))) (node (node (lf 981871590588432522) (lf 981890281211904064) (lf 108863999901766) (lf 981871590588432522)) (node (lf 1414162721943142426) (lf 8486367050803601473564) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364451415) (lf 900825483691229248) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440941) (lf 5903633720499123699724) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597603) (lf 3408249) (lf 7305631310497920057364) (lf 1597603)) (node (lf 8338730055520019054755) (lf 119855223881739) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7896134315035445444742) (lf 94566456328236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121098341) (lf 1117012562409111628) (lf 8121098341) (lf 8121098341))) (node (node (lf 774704907278172292) (lf 1080949681804935196) (lf 6493974574551758274586) (lf 774704907278172292)) (node (lf 1351104630041640972) (lf 98961147199512) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027448523) (lf 8855473082258443518004) (lf 14027448523) (lf 14027448523)) (node (lf 1666396739890462770) (lf 9150666049822886068324) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10182728842672787832836) (lf 1026920779659116598) (lf 936849888569327652) (lf 10182728842672787832836)) (node (lf 12148170915) (lf 1080989262411497496) (lf 12148170915) (lf 12148170915)) (node (lf 135804653068487) (lf 105558217064506) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260685) (lf 747672310840082440) (lf 3260685) (lf 3260685))) (node (node (lf 103914654638229) (lf 105562445430848) (lf 936857580050448454) (lf 103914654638229)) (node (lf 11732696719620319854622) (lf 1035913683047907356) (lf 11732696719620319854622) (lf 11732696719620319854622)) (node (lf 1008928926440472734) (lf 8412679173491640680512) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3359035) (lf 8191048000041778364428) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 94560952975371) (lf 999900282278887444) (lf 10000375941)) (node (lf 15369412773) (lf 1035953267949748324) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852101) (lf 7379517383576880857140) (lf 48933703852101) (lf 48933703852101)) (node (lf 130857723248810) (lf 136347898544204) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1302667) (lf 963864887317676076) (lf 7305703371390492999706) (lf 1302667)) (node (lf 8707709976289488486540) (lf 5100748824) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553310987325458780586000) (lf 864791189114060854) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986667575) (lf 630578720528236552) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145171) (lf 105557411708939) (lf 999890383050309670) (lf 118209782145171)) (node (lf 846777897163571364) (lf 810733699934355484) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 66526963769417) (lf 119852807847994) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227927) (lf 101164197281800) (lf 3227927) (lf 3227927))) (node (node (lf 253975) (lf 1117002667811340360) (lf 253975) (lf 253975)) (node (lf 9445602263833815416992) (lf 8486511165991677591580) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 140752589553824) (lf 8855464081656258527296) (lf 140752589553824) (lf 140752589553824)) (node (lf 3260741) (lf 7305658327697637818380) (lf 3260741) (lf 3260741)))) (node (node (node (lf 40133852209157) (lf 117656804573208) (lf 6493974572352735019030) (lf 40133852209157)) (node (lf 11879637157) (lf 1117024658312331376) (lf 11879637157) (lf 11879637157)) (node (lf 110514207752328) (lf 8486367063997741006900) (lf 110514207752328) (lf 110514207752328)) (node (lf 13503521126143398363182) (lf 8855473100950141190230) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 3288473609) (lf 864790093561856052) (lf 747685504979615776) (lf 3288473609)) (node (lf 16040468655) (lf 963880277192015896) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 981884780365316150) (lf 1728595) (lf 1728595)) (node (lf 2105581) (lf 6493929528659879837704) (lf 2105581) (lf 2105581))) (node (node (lf 48930482233353) (lf 131948912001035) (lf 891813893100847152) (lf 48930482233353)) (node (lf 1107986675685277862) (lf 819740902544556060) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 122060489244826) (lf 119855223881786) (lf 122060489244826) (lf 122060489244826)) (node (lf 3277089) (lf 5534689831825006821388) (lf 3277089) (lf 3277089))) (node (node (lf 87046200935750735069642768) (lf 131950724382796) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55530505183301) (lf 9150395803058917769260) (lf 55530505183301) (lf 55530505183301)) (node (lf 125909316706469) (lf 8265105225299742343240) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244369) (lf 891813890684928012) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 90117) (lf 3408215) (lf 891789697939456012) (lf 90117)) (node (lf 123705863954589) (lf 8456339467) (lf 123705863954589) (lf 123705863954589)) (node (lf 13490495683) (lf 819749695282135084) (lf 13490495683) (lf 13490495683)) (node (lf 1062975421309026468) (lf 963880279876485192) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 9740205143287027277830) (lf 125353386082328) (lf 8781370837496880168982) (lf 9740205143287027277830)) (node (lf 12416508041) (lf 136347898544139) (lf 12416508041) (lf 12416508041)) (node (lf 50032947060803) (lf 8265042163909842763828) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175194319) (lf 1117010363788755030) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731940489) (lf 963869285364187188) (lf 7674638256163890004000) (lf 9731940489)) (node (lf 1450033) (lf 1117002666804314136) (lf 1450033) (lf 1450033)) (node (lf 1794259) (lf 1116992771199696950) (lf 1794259) (lf 1794259)) (node (lf 1720444884563640414) (lf 8191029983444245594120) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 50031738724379) (lf 9060728890) (lf 909823887658270768) (lf 50031738724379)) (node (lf 106115288719541) (lf 1008892084880883740) (lf 106115288719541) (lf 106115288719541)) (node (lf 745549) (lf 123153758814266) (lf 745549) (lf 745549)) (node (lf 3162407) (lf 6272559594774731063308) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335429) (lf 3309929) (lf 6051225691885624573972) (lf 1335429)) (node (lf 3422871587) (lf 117657073336406) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821735768159698950) (lf 900814488574951468) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846502) (lf 9150666034429723279432) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 42334217805837) (lf 85765799510027) (lf 999900282413105174) (lf 42334217805837)) (node (lf 11745468587) (lf 94561892663320) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 8412697181293080428596) (lf 1695823) (lf 1695823)) (node (lf 132507191877809) (lf 9150612004428334268512) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403094675) (lf 100059450884107) (lf 828753601907441700) (lf 10403094675)) (node (lf 132504104607917) (lf 117656200593432) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232775720983) (lf 8486529194683838267446) (lf 52232775720983) (lf 52232775720983)) (node (lf 3514795) (lf 8191075019440519381000) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 1035933476472012864) (lf 999913478834339920) (lf 15944730714125)) (node (lf 12685058205) (lf 8043681221830785957916) (lf 12685058205) (lf 12685058205)) (node (lf 123710025195735) (lf 9150485886046581620800) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260721) (lf 675616915825278988) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 6272640663966070390804) (lf 2483101701)) (node (lf 55528894275589) (lf 1035951066443415563) (lf 55528894275589) (lf 55528894275589)) (node (lf 1646665) (lf 8855446056262632734764) (lf 1646665) (lf 1646665)) (node (lf 1621361844068073544) (lf 1117015860944044108) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 385035) (lf 85771236130844) (lf 720660608680460314) (lf 385035)) (node (lf 95119232770189) (lf 98964502642712) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 1116991672091082804) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 1117019159881777254) (lf 1859763) (lf 1859763))) (node (node (lf 12147990677) (lf 1035927979182309430) (lf 828759099599880230) (lf 12147990677)) (node (lf 1482805) (lf 126452293746712) (lf 1482805) (lf 1482805)) (node (lf 999917328870719638) (lf 1035933474257109050) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244303) (lf 7305676339897124077576) (lf 3244303) (lf 3244303))) (node (node (lf 846764701413228684) (lf 981894678989979720) (lf 999913472794493008) (lf 846764701413228684)) (node (lf 106115557171377) (lf 8265105201110486532124) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690018337) (lf 8265123235300205346880) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244351) (lf 7453205258689818394636) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221798021) (lf 100064886702104) (lf 909808494495481876) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 1117018061242564708) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4899512329) (lf 819754096684089396) (lf 4899512329) (lf 4899512329)) (node (lf 1941733) (lf 9150566962934502342742) (lf 1941733) (lf 1941733))) (node (node (lf 1695879) (lf 1035922481355735084) (lf 101165405241370) (lf 1695879)) (node (lf 3288719399) (lf 131948912001048) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353743) (lf 8486367065097252634678) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577781943) (lf 828743704423596040) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870386419851398) (lf 9328754746) (lf 7453277332776530870314) (lf 963870386419851398)) (node (lf 1499191) (lf 8855247889082935050268) (lf 1499191) (lf 1499191)) (node (lf 12691900407449987498008) (lf 136347495530554) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3490073) (lf 8191237149027105013768) (lf 3490073) (lf 3490073))) (node (node (lf 14966595743) (lf 119852807847947) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 8855464061865049227292) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 1035933475868033088) (lf 15369789635) (lf 15369789635)) (node (lf 3260743) (lf 7305676342096147333132) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155655) (lf 3342681) (lf 8781587004781436207116) (lf 155655)) (node (lf 123708011454621) (lf 1008923973335646294) (lf 123708011454621) (lf 123708011454621)) (node (lf 13490495621) (lf 819749698637578284) (lf 13490495621) (lf 13490495621)) (node (lf 7449927751) (lf 8412724213885960978504) (lf 7449927751) (lf 7449927751))) (node (node (lf 900799099506311300) (lf 131948911722503) (lf 828753600967917590) (lf 900799099506311300)) (node (lf 12416589961) (lf 85765799510040) (lf 12416589961) (lf 12416589961)) (node (lf 13893198019) (lf 9150485879449511854132) (lf 13893198019) (lf 13893198019)) (node (lf 16040911055) (lf 9150593986731289870426) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715081) (lf 1008905281906409524) (lf 909828290536620064) (lf 10805715081)) (node (lf 11215908654132681342992) (lf 123151745384472) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134467) (lf 963870384271835190) (lf 14430134467) (lf 14430134467)) (node (lf 17248952545) (lf 6493947543058389352456) (lf 17248952545) (lf 17248952545))) (node (node (lf 85232590957989897410068490) (lf 900825487919087680) (lf 1071953475720118320) (lf 85232590957989897410068490)) (node (lf 136902151184567) (lf 85770363158556) (lf 136902151184567) (lf 136902151184567)) (node (lf 630813) (lf 125352782102586) (lf 630813) (lf 630813)) (node (lf 3309863) (lf 7305577262904345001996) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335431) (lf 3309935) (lf 7305604288900155785236) (lf 1335431)) (node (lf 12013838499) (lf 1035947767908483083) (lf 12013838499) (lf 12013838499)) (node (lf 118211393167559) (lf 963864884029259820) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870067985174806694) (lf 1035945568885194828) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017453136398098442) (lf 85771235721244) (lf 8781541974282720559126) (lf 81000834017453136398098442)) (node (lf 1417261) (lf 1080958476085461016) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 8855446060660679245876) (lf 7449747535) (lf 7449747535)) (node (lf 1153054011731837104) (lf 1035951068054077536) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12013723795) (lf 900819990092513334) (lf 7453250307880231714852) (lf 12013723795)) (node (lf 132504104607889) (lf 119855223881752) (lf 132504104607889) (lf 132504104607889)) (node (lf 103367511432038939215151174) (lf 8855473083357955145782) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227913) (lf 7305649318299359805448) (lf 3227913) (lf 3227913))) (node (node (lf 88521223397525) (lf 1080969471201902603) (lf 7674737355146901635140) (lf 88521223397525)) (node (lf 8523358267) (lf 8855337961075482624028) (lf 8523358267) (lf 8523358267)) (node (lf 123710025162911) (lf 1008911876090331200) (lf 123710025162911) (lf 123710025162911)) (node (lf 3391797) (lf 6272586616372495335436) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 7305676346494193844244) (lf 4630618117)) (node (lf 15369281699) (lf 1117015861950873696) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 9150620983040286703660) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960171) (lf 1117018059967332428) (lf 16040960171) (lf 16040960171))) (node (node (lf 647215) (lf 94561892663307) (lf 828753601236353050) (lf 647215)) (node (lf 130304007577765) (lf 1008906378532012056) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845519) (lf 981884780365168694) (lf 16040845519) (lf 16040845519)) (node (lf 8523817079) (lf 5682227753418909384712) (lf 8523817079) (lf 8523817079))) (node (node (lf 30238650343447) (lf 1116992772206690358) (lf 909828290939273254) (lf 30238650343447)) (node (lf 169328347742228) (lf 6715389547731715719196) (lf 169328347742228) (lf 169328347742228)) (node (lf 9076798001593970114710) (lf 963880277192015930) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178773) (lf 7305703361494888349704) (lf 3178773) (lf 3178773))) (node (node (lf 2214846491) (lf 1026930675263766600) (lf 2214846491) (lf 2214846491)) (node (lf 141300197695665) (lf 8265123215508996046876) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025113761) (lf 9150566950839874437184) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408193) (lf 6272631652368769122316) (lf 3408193) (lf 3408193)))) (node (node (node (lf 319495) (lf 105557411430407) (lf 6272586621870053474326) (lf 319495)) (node (lf 12282290339) (lf 1080990363466727526) (lf 12282290339) (lf 12282290339)) (node (lf 5973286921) (lf 1080962874132086836) (lf 5973286921) (lf 5973286921)) (node (lf 15906676909) (lf 8855446079352376918102) (lf 15906676909) (lf 15906676909))) (node (node (lf 7600842271574581133446) (lf 1116987274916986924) (lf 909811793030365210) (lf 7600842271574581133446)) (node (lf 385067) (lf 963875879145439256) (lf 385067) (lf 385067)) (node (lf 132506252353681) (lf 7896107283534492270646) (lf 132506252353681) (lf 132506252353681)) (node (lf 206716307161176) (lf 666607517547266056) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48929945346069) (lf 119856096297018) (lf 909828291207708714) (lf 48929945346069)) (node (lf 101717107957927) (lf 819740899189112860) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107521051) (lf 1035945568885194810) (lf 6107521051) (lf 6107521051)) (node (lf 3244315) (lf 8191246156226359771144) (lf 3244315) (lf 3244315))) (node (node (lf 999887088878043286) (lf 125353386082380) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 13624729795) (lf 9150620974244193681436) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 981894675969966152) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 8781415867995595816972) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548875) (lf 3277151) (lf 5682272796012252938260) (lf 548875)) (node (lf 1008911880453079196) (lf 1035945571099918422) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1630279) (lf 94566456180780) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 1008916276150272072) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 352267) (lf 136348502523928) (lf 6494019608349008805910) (lf 352267)) (node (lf 101166211170440) (lf 981870486713761816) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535388921925) (lf 1026919677798481972) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211025) (lf 9150612001129799385178) (lf 7584211025) (lf 7584211025))) (node (node (lf 14027071633) (lf 1080962875676033076) (lf 1071957877122252832) (lf 14027071633)) (node (lf 11879702701) (lf 136347495530520) (lf 11879702701) (lf 11879702701)) (node (lf 14161584277) (lf 8855419040162426601526) (lf 14161584277) (lf 14161584277)) (node (lf 3162371) (lf 693629115311538184) (lf 3162371) (lf 3162371))) (node (node (lf 711654513434574986) (lf 963875882433953856) (lf 999906881764573252) (lf 711654513434574986)) (node (lf 16711688377) (lf 8043645193033766928412) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701911) (lf 1117024657037197370) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244331) (lf 8191020978444014092300) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597579) (lf 3391859) (lf 6051252713483388846100) (lf 1597579)) (node (lf 15235080355) (lf 1117012563415990362) (lf 15235080355) (lf 15235080355)) (node (lf 127007486173379) (lf 1035922479140929580) (lf 127007486173379) (lf 127007486173379)) (node (lf 8121098343) (lf 1008926169741606988) (lf 8121098343) (lf 8121098343))) (node (node (lf 702640716170477700) (lf 1026906486276390940) (lf 1071939182068957206) (lf 702640716170477700)) (node (lf 26941055082509) (lf 98959939239960) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 8855464075059188760628) (lf 6375989319) (lf 6375989319)) (node (lf 1153054011597390000) (lf 8855473108646722584676) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 7748434236364146507923) (lf 981884783653765174) (lf 7305703376888051138596) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 1117015860944044056) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631495) (lf 1080963974583681078) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178765) (lf 6494001586253917896712) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186389) (lf 1116998270033264704) (lf 7674755370644922777670) (lf 103914386186389)) (node (lf 8523309111) (lf 981870486714155036) (lf 8523309111) (lf 8523309111)) (node (lf 8265145767599913156766) (lf 1116998268757835840) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3359031) (lf 7453178237092054122508) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 123154362793995) (lf 909828289731313684) (lf 10000343173)) (node (lf 11611185285) (lf 123153758814219) (lf 11611185285) (lf 11611185285)) (node (lf 5973286983) (lf 1116987274044571692) (lf 5973286983) (lf 5973286983)) (node (lf 16040681643) (lf 126452293746764) (lf 16040681643) (lf 16040681643))) (node (node (lf 1302673) (lf 94567060308012) (lf 7674611231267590848538) (lf 1302673)) (node (lf 6936768500368374268044) (lf 100064014286872) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843418185) (lf 1080963973643714614) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800679) (lf 6493884492663606050824) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546408279848181766) (lf 100064014286859) (lf 1071957877524906022) (lf 84023517546408279848181766)) (node (lf 103916265447573) (lf 9150359765465805717532) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426882121) (lf 1080973869248479290) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326229) (lf 891813890416492552) (lf 3326229) (lf 3326229))) (node (node (lf 2080595991) (lf 1035937874786959432) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620096901280) (lf 9150566931048665137180) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 123709957996704) (lf 9150593972437638709312) (lf 123709957996704) (lf 123709957996704)) (node (lf 3178821) (lf 738667310608580620) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1368199) (lf 109960491499544) (lf 6051252714582900473878) (lf 1368199)) (node (lf 15503646887) (lf 126452293746699) (lf 15503646887) (lf 15503646887)) (node (lf 114912455598217) (lf 7896071253637961613364) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826572574767) (lf 8855464093750886432854) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3288473613) (lf 819754097556504628) (lf 999883785980543002) (lf 3288473613)) (node (lf 909359) (lf 1080969471201902616) (lf 909359) (lf 909359)) (node (lf 1080987069898670224) (lf 8855337975369133785142) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140754200477880) (lf 6051207670890045292552) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 18143619751945) (lf 125353654517818) (lf 891806190613872682) (lf 18143619751945)) (node (lf 135802102669463) (lf 8486322014807327686684) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245001371) (lf 1026940568519524410) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178785) (lf 936823495189987336) (lf 3178785) (lf 3178785))) (node (node (lf 53330676293661) (lf 126450682920971) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 1116978477951549468) (lf 15235375299) (lf 15235375299)) (node (lf 6778806309) (lf 1117002666804346952) (lf 6778806309) (lf 6778806309)) (node (lf 3342667) (lf 7674638245168773726220) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 7305586274501646270484) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 1117010364392734806) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 8043645201829859950636) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941351) (lf 1026930674659786824) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1400971) (lf 774704907143184412) (lf 792716003695263766) (lf 1400971)) (node (lf 25841543503907) (lf 1080949679992307736) (lf 25841543503907) (lf 25841543503907)) (node (lf 5167996941) (lf 8412679166894570913844) (lf 5167996941) (lf 5167996941)) (node (lf 132507192107217) (lf 1080983765792981082) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1543675923) (lf 1116991671687872523) (lf 8781587015776552484896) (lf 1543675923)) (node (lf 12953460909) (lf 1026938369496236056) (lf 12953460909) (lf 12953460909)) (node (lf 1605780) (lf 8486511180285328752694) (lf 1605780) (lf 1605780)) (node (lf 3252619) (lf 828750301493461000) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 1008911878707740736) (lf 999907981276201030) (lf 1286173)) (node (lf 12953559221) (lf 8855301932278463594524) (lf 12953559221) (lf 12953559221)) (node (lf 105784551419033653416149022) (lf 8265042170506912530496) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3457325) (lf 6051207673089068548108) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7674566191972782178324) (lf 7158066364012550996100)) (node (lf 1351717) (lf 119856096591962) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 8265105209906579554348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584129097) (lf 119855223881804) (lf 7584129097) (lf 7584129097))) (node (node (lf 253969) (lf 1116978478555529244) (lf 828750302701420570) (lf 253969)) (node (lf 97318390292645) (lf 1008905279020367896) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 9150620987438333214772) (lf 14027448519) (lf 14027448519)) (node (lf 2023651) (lf 1080989263351119972) (lf 2023651) (lf 2023651))) (node (node (lf 99516339626131) (lf 1026920777309929483) (lf 101166076330020) (lf 99516339626131)) (node (lf 12148170899) (lf 1117018059967332376) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 963875879145439290) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293453) (lf 8191102041038283653128) (lf 3293453) (lf 3293453))) (node (node (lf 103914654638221) (lf 109960223096904) (lf 999907975236354118) (lf 103914654638221)) (node (lf 11732696716321784971294) (lf 1080949679992700956) (lf 11732696716321784971294) (lf 11732696716321784971294)) (node (lf 1004422578034032798) (lf 8486466149786613104704) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3391803) (lf 8781343810401557757964) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 94567328481304) (lf 7453376399873705295892) (lf 11074117765)) (node (lf 15369281669) (lf 1080989263955099748) (lf 15369281669) (lf 15369281669)) (node (lf 5436416069) (lf 819754093328646196) (lf 5436416069) (lf 5436416069)) (node (lf 130857723052202) (lf 8265123247394833252438) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1433739) (lf 963864887586111532) (lf 7674638252865355120666) (lf 1433739)) (node (lf 8707709974640019669132) (lf 117653516009496) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553901283135817486237712) (lf 7896071254737473241142) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130791) (lf 8190984947447971807240) (lf 16712130791) (lf 16712130791))) (node (node (lf 118209782210711) (lf 105562444922938) (lf 1071947978161979430) (lf 118209782210711)) (node (lf 846777897163571348) (lf 8043591149838238384156) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 53332287234073) (lf 123151745384506) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277079) (lf 999900281473581064) (lf 3277079) (lf 3277079))) (node (node (lf 6375596055) (lf 1117002668079775816) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 8855446047466539712540) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 9150611986836148224064) (lf 1859683) (lf 1859683)) (node (lf 3342661) (lf 7453232280287582666764) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9739988966106397196292) (lf 119855827861528) (lf 828750302432985110) (lf 9739988966106397196292)) (node (lf 12416508069) (lf 131950456062064) (lf 12416508069) (lf 12416508069)) (node (lf 114362699792520) (lf 8855301945472603127860) (lf 114362699792520) (lf 114362699792520)) (node (lf 13503584177088541343790) (lf 9150621006130030886998) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 5435957257) (lf 864790088797028363) (lf 8191102054232423186464) (lf 5435957257)) (node (lf 11745452199) (lf 1008916274136809496) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 1008906378532192310) (lf 6107619411) (lf 6107619411)) (node (lf 2105533) (lf 828744803935240200) (lf 2105533) (lf 2105533))) (node (node (lf 10330573015638421454868) (lf 131950724382778) (lf 909828291610361904) (lf 10330573015638421454868)) (node (lf 1107986675685277846) (lf 864776894657544220) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 122060489179290) (lf 1026943867054456890) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293473) (lf 5682263784414951669772) (lf 3293473) (lf 3293473))) (node (node (lf 87046201075363972919820304) (lf 136348502523980) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11953832472922519257092) (lf 810742499382820908) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 130307497435301) (lf 8412679177889687191624) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260753) (lf 909828289194442764) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 155653) (lf 3178841) (lf 8781541968785162420236) (lf 155653)) (node (lf 123708011454623) (lf 9329164364) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907571876035) (lf 8043600165833586163756) (lf 125907571876035) (lf 125907571876035)) (node (lf 129757741613220) (lf 8265123239698251857992) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 9731907717) (lf 125351036649483) (lf 6272631657866327261206) (lf 9731907717)) (node (lf 12416589989) (lf 136348771008632) (lf 12416589989) (lf 12416589989)) (node (lf 99739700883462732043010058) (lf 8412616116499787612212) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194287) (lf 8412724223781565628506) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715085) (lf 981883683873701940) (lf 792721501253402656) (lf 10805715085)) (node (lf 35737416622125) (lf 109959619084312) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728707) (lf 100064014467126) (lf 1728707) (lf 1728707)) (node (lf 17249018097) (lf 8781325793804024987656) (lf 17249018097) (lf 17249018097))) (node (node (lf 85231410240267290920763402) (lf 8456192011) (lf 936845485422542896) (lf 85231410240267290920763402)) (node (lf 12416639157) (lf 1026906483658801180) (lf 12416639157) (lf 12416639157)) (node (lf 745501) (lf 1035953265466703930) (lf 745501) (lf 745501)) (node (lf 3211559) (lf 6493920523659648335884) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597573) (lf 3342697) (lf 6272586620770541846548) (lf 1597573)) (node (lf 6644097059) (lf 1008926169741606923) (lf 6644097059) (lf 6644097059)) (node (lf 113812943986883) (lf 8265042159511796252716) (lf 113812943986883) (lf 113812943986883)) (node (lf 1071983720075411622) (lf 1080973870188331080) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 80999653353768227677749252) (lf 85771235573788) (lf 882787996242837526) (lf 80999653353768227677749252)) (node (lf 11611234467) (lf 94563100622872) (lf 11611234467) (lf 11611234467)) (node (lf 5436465227) (lf 8855419039062914973748) (lf 5436465227) (lf 5436465227)) (node (lf 132507057660081) (lf 1026943868799320160) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013707411) (lf 100064886734902) (lf 6494019616045590200356) (lf 12013707411)) (node (lf 12953460881) (lf 1008926169741606936) (lf 12953460881) (lf 12953460881)) (node (lf 48934106488855) (lf 8855464076158700388406) (lf 48934106488855) (lf 48934106488855)) (node (lf 3383707) (lf 8781370829800298774536) (lf 3383707) (lf 3383707))) (node (node (lf 18143888187405) (lf 1035933474257109003) (lf 1071971072872398928) (lf 18143888187405)) (node (lf 12684992669) (lf 8265042150715703230492) (lf 12684992669) (lf 12684992669)) (node (lf 123710025195727) (lf 900825487046672448) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309873) (lf 5903651734897633214476) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 828753600833699860) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 1035951068926492768) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453701) (lf 9150593961442522431532) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621361844068057160) (lf 123153758814284) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 647179) (lf 810742500255236140) (lf 6272631660065350516762) (lf 647179)) (node (lf 130303739125901) (lf 100059450884120) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 900819985864540214) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 1117024657439916144) (lf 1728691) (lf 1728691))) (node (node (lf 12147925125) (lf 1080963975187660854) (lf 792724799788285990) (lf 12147925125)) (node (lf 169328347856932) (lf 1117024657037197336) (lf 169328347856932) (lf 169328347856932)) (node (lf 1108007568553951382) (lf 1080969471201902650) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260687) (lf 7674611221371986198536) (lf 3260687) (lf 3260687))) (node (node (lf 846763051944411276) (lf 981894679258415176) (lf 1071971067906162768) (lf 846763051944411276)) (node (lf 106115557171361) (lf 8412679153700431380508) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332689952801) (lf 8412697187890150195264) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277119) (lf 720652912099065868) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1105927) (lf 9060171800) (lf 999880487445659668) (lf 1105927)) (node (lf 10847144907794593103878) (lf 125353386295396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5973352521) (lf 864790088797077556) (lf 5973352521) (lf 5973352521)) (node (lf 1941677) (lf 981902374967394390) (lf 1941677) (lf 1941677))) (node (node (lf 1433759) (lf 1080958477897957420) (lf 999900282681540634) (lf 1433759)) (node (lf 401455) (lf 136347495383064) (lf 401455) (lf 401455)) (node (lf 132506252353737) (lf 8855301946572114755638) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577650871) (lf 7305577260705321746440) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026205551422750854) (lf 117656804573242) (lf 792726998811541546) (lf 7896026205551422750854)) (node (lf 3691405351) (lf 819740897981153308) (lf 3691405351) (lf 3691405351)) (node (lf 12691900403601495359512) (lf 8456339514) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3522841) (lf 7453376393276635529224) (lf 3522841) (lf 3522841))) (node (node (lf 10671579287) (lf 119856096297036) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 9150611967044938924060) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 9150666030031676768320) (lf 15369789603) (lf 15369789603)) (node (lf 3293511) (lf 7453250294686092181516) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548871) (lf 3162463) (lf 999876089399148556) (lf 548871)) (node (lf 123708011454609) (lf 1008923973604081750) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907571875973) (lf 864785690750566444) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927719) (lf 8486511190180933402696) (lf 7449927719) (lf 7449927719))) (node (node (lf 1138699) (lf 131950455947288) (lf 7305658333195195957270) (lf 1138699)) (node (lf 828759099600830600) (lf 900805692213133336) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14698537163) (lf 900818889976905780) (lf 14698537163) (lf 14698537163)) (node (lf 16040911023) (lf 1008926171754922074) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456905) (lf 1026919677798285323) (lf 936849888300892192) (lf 11879456905)) (node (lf 11216124826914795126800) (lf 125351037075480) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134419) (lf 8265123229802647207990) (lf 14430134419) (lf 14430134419)) (node (lf 17248952513) (lf 828747002958528520) (lf 17248952513) (lf 17248952513))) (node (node (lf 120407194837147) (lf 105562176585792) (lf 891820490707484740) (lf 120407194837147)) (node (lf 16711622839) (lf 7379562406379015110684) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 1080990361923141690) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 7453151215494289850380) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597575) (lf 3342703) (lf 7453178241490100633620) (lf 1597575)) (node (lf 15235063971) (lf 1035947770391609434) (lf 15235063971) (lf 15235063971)) (node (lf 127007486189767) (lf 981879282807177260) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584145509) (lf 1080981565829988428) (lf 7584145509) (lf 7584145509))) (node (node (lf 95118293082253) (lf 963856091224653852) (lf 936831191771381782) (lf 95118293082253)) (node (lf 26941055131685) (lf 1116987273641295896) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 9150593965840568942644) (lf 5302214727) (lf 5302214727)) (node (lf 1085498367919390896) (lf 9150666047623862812768) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14161207443) (lf 100064618446902) (lf 765702102512386084) (lf 14161207443)) (node (lf 8855301943827497320592) (lf 1026943867054456856) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 103367511432038939215151126) (lf 9150620988537844842550) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260681) (lf 738665111585325064) (lf 3260681) (lf 3260681))) (node (node (lf 88521223397517) (lf 1080969473014235200) (lf 891820484265033796) (lf 88521223397517)) (node (lf 4362526767) (lf 9150485866255372320796) (lf 4362526767) (lf 4362526767)) (node (lf 122610245099727) (lf 1026926274868248640) (lf 122610245099727) (lf 122610245099727)) (node (lf 3424565) (lf 6493947545257412608012) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 7674611227969055965204) (lf 4630683653)) (node (lf 125905692565667) (lf 1117015860944044043) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852103) (lf 1035922480751755308) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906463915) (lf 125352782102604) (lf 15906463915) (lf 15906463915))) (node (node (lf 81605370723245044590002182) (lf 94567328596012) (lf 7305658335394219212826) (lf 81605370723245044590002182)) (node (lf 130304007577741) (lf 1026920777309929496) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 1008906378532044854) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 5903588682303826657288) (lf 8121147495) (lf 8121147495))) (node (node (lf 47832447000599) (lf 1116992771199516683) (lf 936849888703545382) (lf 47832447000599)) (node (lf 101716973740181) (lf 774704901707366428) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348809) (lf 1008916274136809530) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195157) (lf 7453277314084833198088) (lf 3195157) (lf 3195157))) (node (node (lf 2214846487) (lf 1026930672914726923) (lf 2214846487) (lf 2214846487)) (node (lf 141300197630113) (lf 8412697168098940895260) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345490593) (lf 8412724209487914467392) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440961) (lf 828752500785184780) (lf 3440961) (lf 3440961)))) (node (node (node (lf 581639) (lf 105562176487448) (lf 7305604289999667413014) (lf 581639)) (node (lf 15503515811) (lf 1117019160485757030) (lf 15503515811) (lf 15503515811)) (node (lf 114912455614661) (lf 98964502691892) (lf 114912455614661) (lf 114912455614661)) (node (lf 1957999) (lf 9150593984532266614870) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 94566456066059) (lf 936833390794637338) (lf 1187857)) (node (lf 7449468971) (lf 1008911876090232856) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898670280) (lf 8265042165009354391606) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303956299961) (lf 8191020976244990836744) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 18143619768329) (lf 123154631229498) (lf 936849888971980842) (lf 18143619768329)) (node (lf 101717107957911) (lf 8043600157037493141532) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 1080981565829988410) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 8781541966586139164680) (lf 3277083) (lf 3277083))) (node (node (lf 1318945) (lf 125351037075467) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 1035913684658733084) (lf 14161600707) (lf 14161600707)) (node (lf 1859779) (lf 1008916274136842312) (lf 1859779) (lf 1859779)) (node (lf 3244363) (lf 828759097855049740) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 5903633724897170210836) (lf 286739)) (node (lf 8265006124671624773776) (lf 1035945571368353878) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 47834058006599) (lf 7379562415175108132908) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143526567) (lf 8486529204579442917448) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 614411) (lf 9060728856) (lf 765694405930991638) (lf 614411)) (node (lf 101166882275464) (lf 1008892084880637976) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535388921869) (lf 1035926877187440692) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210993) (lf 1026940570264436826) (lf 7584210993) (lf 7584210993))) (node (node (lf 14027202705) (lf 1080962874132037643) (lf 891800693055733792) (lf 14027202705)) (node (lf 106114751783085) (lf 8456339480) (lf 106114751783085) (lf 106114751783085)) (node (lf 1720516) (lf 9150566945342316298294) (lf 1720516) (lf 1720516)) (node (lf 3187075) (lf 8191047997842755108872) (lf 3187075) (lf 3187075))) (node (node (lf 8043492070650799079562) (lf 963875879145439243) (lf 1071964475802632260) (lf 8043492070650799079562)) (node (lf 1116998273120780468) (lf 8265006121918684200988) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 69825498701855) (lf 131949851967546) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309867) (lf 8781316788803793485836) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3252619) (lf 6272613642368306118676) (lf 1335443)) (node (lf 12013887651) (lf 1117012563684425818) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 1080958476085723180) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584145481) (lf 1026940568519524428) (lf 7584145481) (lf 7584145481))) (node (node (lf 774698310208405636) (lf 1035913683047514123) (lf 6051252716781923729434) (lf 774698310208405636)) (node (lf 1351106279510458404) (lf 864790088797028376) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731143) (lf 9150611980239078457396) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 9150621013826612281444) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 1008906381149601846) (lf 7453277329477995986980) (lf 1220629)) (node (lf 3959873587) (lf 123153758814232) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631447) (lf 1116992771602710582) (lf 122609976631447) (lf 122609976631447)) (node (lf 3195149) (lf 828753600028393480) (lf 3195149) (lf 3195149))) (node (node (lf 103914386186381) (lf 105562176995392) (lf 909835982286176326) (lf 103914386186381)) (node (lf 8523309103) (lf 1008892084881031196) (lf 8523309103) (lf 8523309103)) (node (lf 1008928926708973726) (lf 105561572606016) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3408183) (lf 7674539165976971395084) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074084997) (lf 85770966892568) (lf 936849887495585812) (lf 11074084997)) (node (lf 15369347237) (lf 123154631475296) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964745) (lf 819754092120686644) (lf 48933166964745) (lf 48933166964745)) (node (lf 15235375275) (lf 1117024657037197388) (lf 15235375275) (lf 15235375275))) (node (node (lf 1433745) (lf 94563100622859) (lf 765696604954247194) (lf 1433745)) (node (lf 8707709976289488486564) (lf 105557411708952) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192781) (lf 1116992771199549494) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800663) (lf 7305541231908302716936) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546408279781031942) (lf 100064887291958) (lf 891803991590617126) (lf 84023517546408279781031942)) (node (lf 101716973625493) (lf 7084360458003596869660) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106505241) (lf 1117002666804314170) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162391) (lf 909828288926007304) (lf 3162391) (lf 3162391))) (node (node (lf 253979) (lf 1080973870792310856) (lf 253979) (lf 253979)) (node (lf 1153027620096835744) (lf 981870489130188828) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 140752589668512) (lf 1008911878103760960) (lf 140752589668512) (lf 140752589668512)) (node (lf 3195205) (lf 6272640659568023879692) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 9060319256) (lf 6125039690877872898070) (lf 1630343)) (node (lf 127005875298467) (lf 126453166358630) (lf 127005875298467) (lf 127005875298467)) (node (lf 114362699792580) (lf 8265006135112823734324) (lf 114362699792580) (lf 114362699792580)) (node (lf 69826438291503) (lf 9150611998930776129622) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5435957261) (lf 98959939239947) (lf 8781650062872800903194) (lf 5435957261)) (node (lf 11879702699) (lf 1116998268757737496) (lf 11879702699) (lf 11879702699)) (node (lf 8855446076609906933904) (lf 9150485880549023481910) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16712122552) (lf 6124994647185017716744) (lf 16712122552) (lf 16712122552))) (node (node (lf 48930482233365) (lf 126450682773515) (lf 7674755355251759988778) (lf 48930482233365)) (node (lf 100617327796375) (lf 8855256896282189807644) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 1080983764853276730) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211553) (lf 999873890375893000) (lf 3211553) (lf 3211553))) (node (node (lf 53330676293657) (lf 126453166161996) (lf 53330676293657) (lf 53330676293657)) (node (lf 8338874188302428700867) (lf 810742496027377708) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778560549) (lf 109959619117128) (lf 6778560549) (lf 6778560549)) (node (lf 3178833) (lf 792710506137124876) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1106053) (lf 3539301) (lf 7453160227091591118868) (lf 1106053)) (node (lf 2617548835) (lf 1117010364661170262) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 8486367059599694495788) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 8855473093253559795784) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1663115) (lf 810733704162213916) (lf 891813891356016662) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 1116978477548142616) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 8486466143189543338036) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192107185) (lf 1117012562812010586) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1812111379) (lf 98965107228724) (lf 999887084515426336) (lf 1812111379)) (node (lf 11879686289) (lf 1035945568885194776) (lf 11879686289) (lf 11879686289)) (node (lf 1761367) (lf 8855446061760190873654) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 7305631303900850290696) (lf 3260675) (lf 3260675))) (node (node (lf 18143888236565) (lf 1008911876090232843) (lf 1071965575314260038) (lf 18143888236565)) (node (lf 12953559213) (lf 9150449837458353291292) (lf 12953559213) (lf 12953559213)) (node (lf 105785658228184424664121374) (lf 8412616123096857378880) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178801) (lf 6272568601973985820684) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3449251) (lf 720657310145576980) (lf 1089541)) (node (lf 29140078338083) (lf 1026943869403299936) (lf 29140078338083) (lf 29140078338083)) (node (lf 8486466154191170060422) (lf 963864886713696300) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121000009) (lf 1026943867054456908) (lf 8121000009) (lf 8121000009))) (node (node (lf 385041) (lf 1116978477548142603) (lf 7305631313796454940698) (lf 385041)) (node (lf 103915728511147) (lf 1026919677798285336) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966989007) (lf 1035926878798266420) (lf 14966989007) (lf 14966989007)) (node (lf 2023635) (lf 1117018060370149476) (lf 2023635) (lf 2023635))) (node (node (lf 10537312403) (lf 1026920779927552054) (lf 891802892078989348) (lf 10537312403)) (node (lf 12282388643) (lf 125352782102552) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068439) (lf 981890277923356730) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326221) (lf 8781397851398063046664) (lf 3326221) (lf 3326221))) (node (node (lf 103914386137229) (lf 109960491532360) (lf 1071965570348023878) (lf 103914386137229)) (node (lf 1581121) (lf 1116978477548535836) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 8855401031261475225664) (lf 1843297) (lf 1843297)) (node (lf 3440955) (lf 6272613637970259607564) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221601413) (lf 98965106622488) (lf 891794095985967124) (lf 13221601413)) (node (lf 125905692565637) (lf 1080989262411497483) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 8043600170231632674868) (lf 44535120437257) (lf 44535120437257)) (node (lf 129757540335786) (lf 8412697199984778100822) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1695883) (lf 981879286095626284) (lf 8191147086930162090010) (lf 1695883)) (node (lf 8707709976289488437388) (lf 123151745237016) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553901350691461298454544) (lf 8043645207327418089526) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712130775) (lf 5534689829625983565832) (lf 16712130775) (lf 16712130775))) (node (node (lf 819742003734659206) (lf 109960223064122) (lf 8781650069469870669862) (lf 819742003734659206)) (node (lf 828761849185206420) (lf 8264952078723155656732) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526963769369) (lf 125351037075514) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293463) (lf 7305793433487435923464) (lf 3293463) (lf 3293463))) (node (node (lf 778271) (lf 109960223506504) (lf 778271) (lf 778271)) (node (lf 4765294659) (lf 9150593952646429409308) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 1026926276613275712) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 8781397853597086302220) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760533807327459983364) (lf 119856096296984) (lf 7305631311597431685142) (lf 79791760533807327459983364)) (node (lf 11208532105) (lf 131949851967499) (lf 11208532105) (lf 11208532105)) (node (lf 114362699776136) (lf 9150449850652492824628) (lf 114362699776136) (lf 114362699776136)) (node (lf 110621361578709332299202606) (lf 1035945570495938646) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3288604689) (lf 900818890580885556) (lf 7674611234566125731872) (lf 3288604689)) (node (lf 16040452267) (lf 1026930672914726936) (lf 16040452267) (lf 16040452267)) (node (lf 5839151171) (lf 1026920777310109750) (lf 5839151171) (lf 5839151171)) (node (lf 1941693) (lf 7305586267904576503816) (lf 1941693) (lf 1941693))) (node (node (lf 10330573015638421454856) (lf 136348502523962) (lf 936849889374634032) (lf 10330573015638421454856)) (node (lf 9076626847213796245654) (lf 900805692213379100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120410617757850) (lf 1035951066443415610) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326241) (lf 5903624713299868942348) (lf 3326241) (lf 3326241))) (node (node (lf 87046201075363972919787536) (lf 136347495530507) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97926681079912863791333380) (lf 819749694074175532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 129757741859012) (lf 8486466154184659615816) (lf 129757741859012) (lf 129757741859012)) (node (lf 3293521) (lf 936849886958714892) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 286725) (lf 3227993) (lf 909804096448970764) (lf 286725)) (node (lf 106113677893777) (lf 981902375571374166) (lf 106113677893777) (lf 106113677893777)) (node (lf 15369543875) (lf 8264961094718503436332) (lf 15369543875) (lf 15369543875)) (node (lf 1892455) (lf 8412697192288196706376) (lf 1892455) (lf 1892455))) (node (node (lf 13490004101) (lf 125353654517784) (lf 6493992586751244533782) (lf 13490004101)) (node (lf 11879620745) (lf 774704900767711256) (lf 11879620745) (lf 11879620745)) (node (lf 12175202411205714526218) (lf 8486403092794760036404) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 132507192058063) (lf 8486511200076538052698) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879456909) (lf 981883684142137396) (lf 8781442900588476366880) (lf 11879456909)) (node (lf 62126769446959) (lf 117653516156952) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728659) (lf 8412679167994082541622) (lf 1728659) (lf 1728659)) (node (lf 17249018081) (lf 5903651732698609958920) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590831888008332066826) (lf 9329164346) (lf 8191291214212866113584) (lf 85232590831888008332066826)) (node (lf 136901614297269) (lf 1080949679992553500) (lf 136901614297269) (lf 136901614297269)) (node (lf 794701) (lf 1080989262411497530) (lf 794701) (lf 794701)) (node (lf 3227943) (lf 828743704692031500) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1138823) (lf 3162479) (lf 6493947549655459119124) (lf 1138823)) (node (lf 11208532131) (lf 1008926172627337306) (lf 11208532131) (lf 11208532131)) (node (lf 118210990497987) (lf 8412616112101741101100) (lf 118210990497987) (lf 118210990497987)) (node (lf 1108012517094375590) (lf 1117002667207360584) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 81000833945388945089052676) (lf 864776894657298443) (lf 891795195497594902) (lf 81000833945388945089052676)) (node (lf 11745452195) (lf 1008900880973791256) (lf 11745452195) (lf 11745452195)) (node (lf 5436465223) (lf 981883683269722164) (lf 5436465223) (lf 5436465223)) (node (lf 141303419117745) (lf 8855473106447699329120) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14161191059) (lf 864791188308672523) (lf 828755800930730020) (lf 14161191059)) (node (lf 16174817457) (lf 1026940568519524376) (lf 16174817457) (lf 16174817457)) (node (lf 47834326425623) (lf 9150611981338590085174) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178761) (lf 6272631650169745866760) (lf 3178761) (lf 3178761))) (node (node (lf 2214830093) (lf 1035933476740448320) (lf 122058139484248) (lf 2214830093)) (node (lf 864795044384964764) (lf 8412616103305648078876) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123710025195679) (lf 963875879145537600) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326257) (lf 6051225687487578062860) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 8191102047635353419796) (lf 1409392645)) (node (lf 11611185315) (lf 1080987064931844192) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964805) (lf 1008900882987483180) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040960227) (lf 1035953265466703948) (lf 16040960227) (lf 16040960227))) (node (node (lf 385055) (lf 819749693805658123) (lf 6493992588950267789338) (lf 385055)) (node (lf 103915728511141) (lf 864791188308672536) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972615) (lf 100060658876470) (lf 14966972615) (lf 14966972615)) (node (lf 135255098540210) (lf 5460866824533992112136) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 810733704834072708) (lf 1080963973643681803) (lf 882806693175001126) (lf 810733704834072708)) (node (lf 169328347856916) (lf 131949851967512) (lf 169328347856916) (lf 169328347856916)) (node (lf 1108003719927611542) (lf 1116998268757737530) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293455) (lf 765686709349597192) (lf 3293455) (lf 3293455))) (node (node (lf 846764701413179532) (lf 1008916274136809479) (lf 8781650092559614853200) (lf 846764701413179532)) (node (lf 106115557105825) (lf 8855401011470265925660) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332287299617) (lf 8486484164185122619456) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309887) (lf 8191075021639542636556) (lf 3309887) (lf 3309887)))) (node (node (node (lf 73735) (lf 3892510731) (lf 5903651740395191353366) (lf 73735)) (node (lf 10847144912193109417990) (lf 125352782102539) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933703852041) (lf 900818886352912436) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177957) (lf 8412724221582542372950) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695903) (lf 1116987274648551468) (lf 891797394520850458) (lf 1695903)) (node (lf 7449485359) (lf 8456192024) (lf 7449485359) (lf 7449485359)) (node (lf 123709085524113) (lf 9150449851752004452406) (lf 123709085524113) (lf 123709085524113)) (node (lf 1117028512710705334) (lf 7453151213295266594824) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 18143619768341) (lf 117653516009483) (lf 8781442906086034505770) (lf 18143619768341)) (node (lf 3691307031) (lf 7084369465202851627036) (lf 3691307031) (lf 3691307031)) (node (lf 12691900407449987383320) (lf 1008923970718318650) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3162395) (lf 7674737322161552801800) (lf 3162395) (lf 3162395))) (node (node (lf 14966579355) (lf 123151745384459) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 1026906485403975708) (lf 14161584323) (lf 14161584323)) (node (lf 1892579) (lf 1080969472141819968) (lf 1892579) (lf 1892579)) (node (lf 3342663) (lf 765688908372852748) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3211615) (lf 1071933684510818316) (lf 155659)) (node (lf 864779649745649808) (lf 1026938371845161046) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15369543813) (lf 900814488306401324) (lf 15369543813) (lf 15369543813)) (node (lf 6912794663) (lf 8855446071655795523656) (lf 6912794663) (lf 6912794663))) (node (node (lf 106507) (lf 131948911722507) (lf 747680007421476886) (lf 106507)) (node (lf 101166882275492) (lf 85767007469592) (lf 101166882275492) (lf 101166882275492)) (node (lf 14698504387) (lf 981883680853688372) (lf 14698504387) (lf 14698504387)) (node (lf 1080995317645164718) (lf 8486529214475047567450) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14026940553) (lf 1035926879402246196) (lf 101165807894560) (lf 14026940553)) (node (lf 11216124835161333678096) (lf 126450682920984) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14698569923) (lf 8412697182392592056374) (lf 14698569923) (lf 14698569923)) (node (lf 17248821441) (lf 7305604282303086018568) (lf 17248821441) (lf 17248821441))) (node (node (lf 120407060603027) (lf 105558217064459) (lf 936856486981271620) (lf 120407060603027)) (node (lf 12953526453) (lf 864776895462899740) (lf 12953526453) (lf 12953526453)) (node (lf 53332690034775) (lf 1117019159478976570) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162411) (lf 7674512144379207122956) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 3482023) (lf 693635712381304852) (lf 1204363)) (node (lf 11476983971) (lf 1080983764853276683) (lf 11476983971) (lf 11476983971)) (node (lf 127008023060679) (lf 1008900880974053420) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121016421) (lf 1117010363385823308) (lf 8121016421) (lf 8121016421))) (node (node (lf 95118293049477) (lf 981870490002604060) (lf 8191291199919214952470) (lf 95118293049477)) (node (lf 26941055131661) (lf 94566456066072) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 1008905281033994292) (lf 6375989323) (lf 6375989323)) (node (lf 9445818464107209818288) (lf 1080987064327864416) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12013756563) (lf 100064886882358) (lf 8781415881189735350308) (lf 12013756563)) (node (lf 1466419) (lf 1035951066443415576) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 1035927978309894198) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293449) (lf 8191093033839028895752) (lf 3293449) (lf 3293449))) (node (node (lf 103914654638235) (lf 1116998269764829248) (lf 936856480538820676) (lf 103914654638235)) (node (lf 8523358263) (lf 900805695837372444) (lf 8523358263) (lf 8523358263)) (node (lf 122610245099679) (lf 1035933474257207360) (lf 122610245099679) (lf 122610245099679)) (node (lf 3473717) (lf 828747003226963980) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 765693306419363860) (lf 4630814725)) (node (lf 125906229436579) (lf 1117015862219309152) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416071) (lf 9150666019036560490540) (lf 5436416071) (lf 5436416071)) (node (lf 16040878283) (lf 1080990361923141708) (lf 16040878283) (lf 16040878283))) (node (node (lf 1187979) (lf 900814492802809900) (lf 6494019610548032061466) (lf 1187979)) (node (lf 103915460010125) (lf 1035927976698888216) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192783) (lf 1026920777309962294) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147479) (lf 6051162634893771505672) (lf 8121147479) (lf 8121147479))) (node (node (lf 84022336846697872777953286) (lf 1116992772475125814) (lf 101166210547750) (lf 84022336846697872777953286)) (node (lf 103915996995733) (lf 7084324429206577840156) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526963769431) (lf 1026930672914726970) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227925) (lf 792708307113869320) (lf 3227925) (lf 3227925))) (node (node (lf 270367) (lf 1026930675532202056) (lf 270367) (lf 270367)) (node (lf 869298094524989600) (lf 8486484144393913319452) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 141302345375905) (lf 8486511185782886891584) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522881) (lf 7305649320498383061004) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122439) (lf 105557411430411) (lf 693636811892932630) (lf 1122439)) (node (lf 12282355879) (lf 1117019160754192486) (lf 12282355879) (lf 12282355879)) (node (lf 110514274869385) (lf 7379562419573154644020) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826572574823) (lf 1008923972731666518) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1140957193) (lf 94567329153068) (lf 8191291202118238208026) (lf 1140957193)) (node (lf 385063) (lf 1026926274868150296) (lf 385063) (lf 385063)) (node (lf 1008921229322158224) (lf 8412616117599299239990) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17181909238) (lf 5682272789415183171592) (lf 17181909238) (lf 17181909238))) (node (node (lf 48930482233367) (lf 125353386082362) (lf 101166478983210) (lf 48930482233367)) (node (lf 101717107859607) (lf 8264961085922410414108) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 117656200593466) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 909801897425715208) (lf 3293467) (lf 3293467))) (node (node (lf 35736342732825) (lf 125353654517836) (lf 35736342732825) (lf 35736342732825)) (node (lf 15235342531) (lf 9150666010240467468316) (lf 15235342531) (lf 15235342531)) (node (lf 1859747) (lf 1035937872303718472) (lf 1859747) (lf 1859747)) (node (lf 3260747) (lf 7231916387398939181068) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548883) (lf 3342687) (lf 6272568606372032331796) (lf 548883)) (node (lf 1008911880453079184) (lf 1080981567373705302) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 56630151028807) (lf 864785691555921964) (lf 56630151028807) (lf 56630151028807)) (node (lf 127008828350631) (lf 8855464086054305038408) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1155211) (lf 8455913483) (lf 8191120063133374562326) (lf 1155211)) (node (lf 101166882259080) (lf 1026906483658555416) (lf 101166882259080) (lf 101166882259080)) (node (lf 5167996997) (lf 1080962874132234292) (lf 5167996997) (lf 5167996997)) (node (lf 62129856716849) (lf 1035947769519194202) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7674638256168252833928) (lf 1080962875944468532) (lf 8191246169420499304480) (lf 7674638256168252833928)) (node (lf 12953460911) (lf 981902372551442456) (lf 12953460911) (lf 12953460911)) (node (lf 1720468) (lf 981884782781349942) (lf 1720468) (lf 1720468)) (node (lf 3195139) (lf 6125039683181291503624) (lf 3195139) (lf 3195139))) (node (node (lf 981870491076804746) (lf 981890280943468608) (lf 936857586492899398) (lf 981870491076804746)) (node (lf 3959775259) (lf 8412580074508629049372) (lf 3959775259) (lf 3959775259)) (node (lf 52232909938767) (lf 136347898544186) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391789) (lf 5682272791614206427148) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3375481) (lf 828750302298767380) (lf 1597587)) (node (lf 15235113123) (lf 119855828156506) (lf 15235113123) (lf 15235113123)) (node (lf 127008023109831) (lf 1116987273641558060) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121016393) (lf 1080983764853276748) (lf 8121016393) (lf 8121016393))) (node (node (lf 774704907479523466) (lf 1035913685531148316) (lf 6272613645666841002010) (lf 774704907479523466)) (node (lf 1351106279510458380) (lf 900818886352863256) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449862223) (lf 1026919679543509044) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 1035953267077333092) (lf 679987) (lf 679987))) (node (node (lf 29139004497941) (lf 1008906381418037302) (lf 792723700276658212) (lf 29139004497941)) (node (lf 12282405043) (lf 1035953265466703896) (lf 12282405043) (lf 12282405043)) (node (lf 118211661586583) (lf 900825483422728250) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244301) (lf 7305658325498614562824) (lf 3244301) (lf 3244301))) (node (node (lf 88521223348365) (lf 105561572507659) (lf 8191264204709729747014) (lf 88521223348365)) (node (lf 11732417493144888000542) (lf 1026906483658948636) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 1008928926708908190) (lf 8265105220901695832128) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424567) (lf 693631314334793740) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 85771235328024) (lf 101165002588180) (lf 13221568645)) (node (lf 12148056197) (lf 1035953267681312868) (lf 12148056197) (lf 12148056197)) (node (lf 4899528713) (lf 7084369478396991160372) (lf 4899528713) (lf 4899528713)) (node (lf 130857723248842) (lf 131949851967564) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1695889) (lf 94567328743468) (lf 8191120065332397817882) (lf 1695889)) (node (lf 8707655931444491223180) (lf 109955995090968) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192777) (lf 7379562420672666271798) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798647) (lf 7453115184498247565320) (lf 7986798647) (lf 7986798647))) (node (node (lf 100615985488019) (lf 105562176487482) (lf 8191246172719034187814) (lf 100615985488019)) (node (lf 103915996881045) (lf 7379508363183486566428) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426882073) (lf 109959619084346) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211543) (lf 936849886690279432) (lf 3211543) (lf 3211543))) (node (node (lf 6375596059) (lf 1080973871060746312) (lf 6375596059) (lf 6375596059)) (node (lf 1153027619828400288) (lf 8412724189696705167388) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1153045214564843680) (lf 8486529200181396406336) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3227973) (lf 828753600296828940) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 9328754712) (lf 6272613643467817746454) (lf 1122313)) (node (lf 8486322024707295297670) (lf 1117024658043895920) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 936859236700815496) (lf 8412580087702768582708) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13503584177088541540398) (lf 1026938371241181270) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 2214731785) (lf 98965375107124) (lf 828753601639006240) (lf 2214731785)) (node (lf 11879702695) (lf 105561572507672) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898621072) (lf 900819989488533558) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17181909176) (lf 6272568599774962565128) (lf 17181909176) (lf 17181909176))) (node (node (lf 48929945329673) (lf 131950455947322) (lf 8191291210914331230250) (lf 48929945329673)) (node (lf 828762948696850582) (lf 9150404801462079504412) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122060489244874) (lf 1117012562409111610) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244321) (lf 1071931485487562760) (lf 3244321) (lf 3244321))) (node (node (lf 87045020344130017658339344) (lf 131948912148491) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1613893) (lf 8264952087519248678956) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 8043744296414825070664) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211601) (lf 8191147079233580695564) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 675621313871790100) (lf 1138821)) (node (lf 2885984291) (lf 117656804900950) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821732469624815622) (lf 9150449846254446313516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805189808295) (lf 9150620998433449492552) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1155085) (lf 819740903148535836) (lf 936849887629803542) (lf 1155085)) (node (lf 10994466657705893576714) (lf 85770362912792) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436448781) (lf 8855401024664405458996) (lf 5436448781) (lf 5436448781)) (node (lf 141303419363537) (lf 8486529217773582450784) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1812127763) (lf 98964502642699) (lf 1071944679627096096) (lf 1812127763)) (node (lf 16174686381) (lf 1080981565829988376) (lf 16174686381) (lf 16174686381)) (node (lf 48934106587207) (lf 9150593966940080570422) (lf 48934106587207) (lf 48934106587207)) (node (lf 3318163) (lf 7674566185375712411656) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236557) (lf 1026926277217255488) (lf 111063023157322) (lf 18143888236557)) (node (lf 12953559197) (lf 864776898818342940) (lf 12953559197) (lf 12953559197)) (node (lf 105785658228184424395685918) (lf 8486403099391829803072) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211569) (lf 6493929530858903093260) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3506553) (lf 6272631656766815633428) (lf 872488965)) (node (lf 55528894275619) (lf 1026943867054456843) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486466157489772093574) (lf 8412697176895033917484) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8121098313) (lf 1035951066443415628) (lf 8121098313) (lf 8121098313))) (node (node (lf 647185) (lf 1116978478823964700) (lf 7453205266386399789082) (lf 647185)) (node (lf 97318390292621) (lf 1080962874132037656) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 9150666023434607001652) (lf 16040730831) (lf 16040730831)) (node (lf 2023603) (lf 9150666050922397696102) (lf 2023603) (lf 2023603))) (node (node (lf 12147925139) (lf 1035927978913873974) (lf 6494019617145101828134) (lf 12147925139)) (node (lf 12282388627) (lf 1080990361923141656) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 1008911876090232890) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162383) (lf 6494019600652427411464) (lf 3162383) (lf 3162383))) (node (node (lf 720662262378037388) (lf 963880280480464968) (lf 8781650087062056714310) (lf 720662262378037388)) (node (lf 4362477601) (lf 85770363306012) (lf 4362477601) (lf 4362477601)) (node (lf 6510338081) (lf 9150548936441364922432) (lf 6510338081) (lf 6510338081)) (node (lf 3473723) (lf 828750301761896460) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074183301) (lf 98965375057944) (lf 8191246162823429537812) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 1117018060974129252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286981) (lf 8264961099116549947444) (lf 5973286981) (lf 5973286981)) (node (lf 130857051963562) (lf 8486484176279750525014) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1302663) (lf 1008900883859898412) (lf 909828290133966874) (lf 1302663)) (node (lf 1433647) (lf 125351036928024) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461164236816) (lf 8265006136212335362102) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16712130743) (lf 5682263782215928414216) (lf 16712130743) (lf 16712130743))) (node (node (lf 963857191810515078) (lf 109955995090955) (lf 828759099868315690) (lf 963857191810515078)) (node (lf 846776247694688404) (lf 8412526031313100505116) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 66526426767385) (lf 126450682921018) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326231) (lf 7674728314962298044424) (lf 3326231) (lf 3326231))) (node (node (lf 10805829787) (lf 117656804573260) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 1008892086894460956) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 8855473088855513284672) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 6494019602851450667020) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205138888510980100) (lf 123154362794008) (lf 720658409657204758) (lf 9740205138888510980100)) (node (lf 12416589991) (lf 131950724497520) (lf 12416589991) (lf 12416589991)) (node (lf 1663051) (lf 864790092957876276) (lf 1663051) (lf 1663051)) (node (lf 13503584176538181550126) (lf 9150666042126304673878) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5436088337) (lf 900818886352863243) (lf 765699903489130528) (lf 5436088337)) (node (lf 16040452263) (lf 1035937872303685656) (lf 16040452263) (lf 16040452263)) (node (lf 5839151123) (lf 1035927976699068470) (lf 5839151123) (lf 5839151123)) (node (lf 17181802684) (lf 7453160220494521352200) (lf 17181802684) (lf 17181802684))) (node (node (lf 10330573015638421438472) (lf 136347495383051) (lf 101166881636400) (lf 10330573015638421438472)) (node (lf 1107986675685179542) (lf 85767007715356) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 999919527894007962) (lf 1080987063388209210) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195173) (lf 6051198665889813790732) (lf 3195173) (lf 3195173))) (node (node (lf 87046201075363972785569808) (lf 136348770959436) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 11953940559313576148996) (lf 7084369473998944649260) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 129757741858980) (lf 8855401035659521736776) (lf 129757741858980) (lf 129757741858980)) (node (lf 3342673) (lf 101164465717260) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p40599 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3aa9a0c115267f12f40754b7b96ca0ebc5bd533d862e03aa99dc31901d51d464148750a6731a5c26d5337877e07da99ac4e50d654cce04992bca6631f74393532f8a3a16ea96bd2d703f94cb61f08488a5274a4c066532b85d2499a994c11525294c9e3ef87eb908a1faa94ac09b05ea03aa39fc067019a1cfc421872700fe001c93445a18e0216823f0c0cd252a05423a1c0cd0e7e1d0c42188350e4e1f8403e800908354c7e066873f0e86210c41a87270fc24c7c20d532580e60bdc075532388ba1362041c08326434b040fe531b83aa024498d531f801201fa98ec3670f154c6e08f931986ce4af298bc03f01514c5607c84ad26054c46252806707c24c42989c0672623114420e530f8fea136a97fc06725fd1d263a480cca61b1c041dd530b819a1cfc421872700fd4c26033816d02a14c1e2e291faa60b1cac3fc530388ae1c6e033871aa5b305b496c53018e7e033297fc00700fd4986930830ea4d349a41324833908e20cc35c52fd876634f2979c06725e54bee1cb83b6a5f31cac3d052f781ee4bd60338082a5e7010c03d52f180ce4a2a977c067008a118c03e52ed877e0c3a93ac5c509b91e2e03392a1102a1e2c1318015000e49d2950c0670e5e1d749505293a526099a1dcc70107711f1641487c4a4f3033493c81fca5d71d643b54795902a1e52973c1d501224b9a3ebc8350fad4ba611482d88fcf1f243f352e7876e06143e388150edd1e0e3c180cc8e831d04066527f872e033493f8184a3f7033426e91fb0e7d4b9617c86a8a5a74b4c1e052e3a58207da970c06701de029403e92df8e561cda96ec11f029d0a761cb829ca5b7024c14e47bb908e1eea96cc06701ee07340fb814f25af1d643bb52d58ffe1f2439e473b8f2a205439d52b3812e041c16492b2a5a71f3441dc83d10751d1e3a380cca4430ccc1a3478f8f1e488418552d1826a145a928d25106894b3e10583d4a59b0ccc1a252cb88de1452964c4bf01d54b1e26585b68e3f040c38f527d819a49f43c852c590861e3a961c8350f0d4b063bb872b906a1caa95bc06b256d4afe0b681f6a57b01a4066929502a94aee3ce830e8f73212c3dc52b98f224a6c186521780a6485a95bc04100f51cd64228734a4c7498c18640b5812e02d295ac3f70a294ace02d80b0a56321143c85293a5261e1a957c20b07b14a9604b805b016b042405a528f80d64a923c1c73f10861cca38fc09700a202c238ac7830f161c5438f87270fca4a3a956c74301991c6e066873f0e861c5438d87270fc24a3e947807ea55720d43f052a988e61452953c78b102a1f92952c22104c94a8e1f0852908454a8603d8005029d4a7e052830b253b1cd494dc8450f3d4a6604e9297897203aa948d29101991d6641a8758a52b1d64949c8350e854a463a29211029d1e9638f87a4a51f002420e528d812e02d23aac8430ea94a2e03d925f819a497c393476d90521db2944c46d08214a1e04b80b2a4e349c43c1528583a6053a941c8430f051da642287688fbb210c3ee5281819a49fe3b4927d908a1d0293dc77303f149e692f8772a4ef04840ae475b8eb620a43c45275829e01ec939c75524e3210c393526f8eea49b6422874ca4d71c7c3c552698f16033438f8746833302640cc52678442098a0ccc129033149961859263819a49863ce925f90861cfa92ec3e50bf9496e1c686f0a4b3102428a522f84b248ba92bc099033148fe26385ba9093131c2e84233a47e1ee2118c23104661b1a392c7251091495619992538dd60d1c928c8390f57211c3d547258e4a20dc375524f866e0d6a926c0e90b71492e36f870907161bca924c7050de1491e38286eea48b1b2c3755243845a00ea920c5010286145a3d9c84b0f6548fe42587a8a47b0cc41a347638e120e4c37947238e461d8a91dc20b0bb1200642588008f5b20f43d65239829a14b291bc6bb09ef1c1c37744ed89da035c27b523584520b0415452338a7614cc099523186a204940a351f787d647da917c38f245b0e6c1ac522b8242051a914d2291c9f393c31686391ca1393e72a862f1c9d48a67258e490c66391a913cd5d1ac618e46b05223a4463dcc2278f68a44b1c1c37b522388ca114c7b3522190861e7290fc4c703d214ec2d947c190861f0290ec39d0dfd486e06b80e70421486603a843b0dc210e290bc06f0216022a90ac009000a0004253844d0a4a106c0a892138fc64846414875aa41f0374071803a845b08ac11686c68a871b842a18075098210ea906c075098210e2905c6dd0b61482603a86ef0db61b742205207897a481282fd0652042149482f520583c616ca901c7090ded480636d86f4901b042c0f082108433210c40642138432034c10951ff82220cb28fec4d90fba47ee42187f4a3f30be434751f7813a130424845498a921af42a151f58b9e1bfa8f9c5c90dfd47c612c8604a3df078c107821123db1c3c37f51eb8a8a150c37085b4a3c702741f291e28b6b12ec03a846d07c610ea2d8c5b501ce16c28f4c1e30b9612f42db51e780de12ec238843aa3cb01bc08784730115478e25c8490a3c312ec2388438a3bf1b442ae86eaa3bb0e9437f51db873e1bfa8ecc22f0551475e30e91c8a3ab138427380eaa3a7212c42451d18d9e155c37551cf826206528e6c6d10dd5472e28285070075472611782fb04ed135e26984d71c85) (ReplayFast.packedGroup 6 0x53aa12c5090b4615daa11c12303be06ac0c9542187c614ec9da541f81ea012c24e80a8a77b198c9de541d855a087c95c541b80ba4a329b1c52302a94706021807ea36f17bc9b151b3a36e12a425991b2a36f470425391b6a83300dc09281270882184e30986190d8d505e11082e9072e0a843c992c306ce4caaa0ac53b02bd4a8e951928ea82750243c2541186364a32a07c3ef07da1b1aa06c7e7083549fe04982eb24fd502e1d18358a4c3024c175839724c1502695882a0a4e349c413252dd86ce4b743ad8262879b047409c43c7879a0f1c37f54078a021452a02c2cd25194dc63e29370a8071aec3785401866e0d629ffc4c708814ff62548824a7f7016494653f98b96085a9fbc3c30dfd4fd61d98af6a7e700fc22e849d00fa4fc696f80a6a7df07a40ae53ed803a4a1a93dc75524f54fae2f085fca7d30c6c38f534d80e24d329f3c75925b94f96072820ea7c71a9c35286fea7c317742fb53df85da4ab29eec0e909dd08562e58214a7b712ac41253d7872e0bac3b392c527ae005415053d9820e016c164928ca7af0e5c0ea8184a7ab0e9433482daa7a71a3c9e8c5e70cb94f3e2e384d8a79b0f7420d53cb8d0603aa9e4c7c90f194f1e39a8774a78b099400c841ca7870d8c13353c185c618349dfc6950cf14ef62f0865ca777179c31353b98cc219729dbd2c103f14ed62638438a6ef0ac49bb53b3893a029a800c60f20014ec60d18138a75f12ec21c53ad8b8e07e29d5c75b04d11c760a892110e394ea625d84ee859f0b4416786fea74f00e420853a5a3ca146a9d1c52902a94e86412927aa61f2094987539f8bea09129cec03504bd4bae0a892eb030d4e6e32e85e10bde097a9ccc3e308814e5e0db820ea72b14749c9c60708814e46116825ea71f1cac03f538d89924e2e1f1843aa62f03e42339316a7130f7420e53878976110216bc4c901d50b4e16b86fd05a54e1633282d4a5730b8495c829ea7071fd426c5381820a4a329bfc03502560d6c12f537d8e5601ea9bdc3e308214a4e02c80b88f1f0abc17080932526001c3c753798cca0b629bbc049043e029439d829ea6eb1d3c09c537381260ab410f878ea68b044c108532d87d20f9c363532383ae209298dc07b24e64a1298bc6970956136a98ac7050ded4c4e079804905664a4a984c11309dd4c06953815ea5db04849b752e182da4a12059c05901654a9e3728378a5471e14958837f872e0a821bbc3770d7e0dfa94fc267254e1072041c06701051e3e170878ea527023c94f526980d649a293ac06b2525212e04a93148e2b01b438a45438a8615121ddc06b07750a76049829c908f03ec9914845895249d2421c2e525d920f604a932c8b4312dc2d0483585de4c6a418c4af254520be04792e0905b01d49a2482b839a4c22414c4a72625209e047931680ff019c03f407b80ce01ea040c067010101f6033807c830b02440c2426380d6098a054c08f01510a7e049829e830f02440c3418b8122062a20fc06d083d1076036841c814b023c0524487812a121a20dc06d0835108e0368422884301b4210418981220622134c06b04d1099e035826682ab01a40aa415180d205420a9c06902a5053e034814e890b025424240a7811e029a055c08f01550a8604982a08913025424447b7907a1eda40cc83d10311e5e42387968e3320d438c4821906a2082403c835100d1e0641a87808e9f20d43a7482590864c02389c8430e251fa642188268fa3210c3f447cf8fa21f3a3d8c7d10f611d963e88764903720bc40d46b990961ae23e4c7c91059208e3e48824902f1f2440b480b8f92202a3ffc7c90ffd1f6e3e487da902b20544154813902a208a404c82910251f5641488088ef320a43bc4717908a1c5a3bfc8450fa91c86422877e8d7320c435c401b8e42006a38ec71d00351c6638c801a8e2f1c5c00d47138e26006a971c0f700ce4b8a9b8c39703aa0bac1db532b80d64caa942c11f00d24a129b7c35500be051a9b6c6db0ddd4dae36e86f2a463017c9185235813648d28f0c07523c1124604e84908173025c05c51d780e6475a13bc07304ed0aa604d82a8a3b3026c8ec443b80ea10ea0aec07102b9058e038816282cb01c40b2408b80de022a058c097016102de04b80b682c301c40b0415f80e2057a8e7c099239d065604c8194832702640c941978132065a21ec075087910fe03a843e887301d421c53698db6491a906c3eb2419472603991c8816706dc059478f8f1e0a7a9b3c17903f14b8e971807aa6cb078493bc07124ed020e2e3846701054d8e2f6803a8e9b1ca4422874d02714d8615c87af0f3720bc3cd535f80b24a1a95bc0f9256d4d7603881e102b94d6e38393598dba1bba94dc2e501fa0efc1854791a5361e4296ec1d500d60d9c96e52078b96481a9abc05102064a1a059c097020a02ca220c07508814bee0f185baa4cf16dc2dc87c78a1215f23c3c8150f8d0f5e177806b03aa4bec1eb926687770bbc0ea839724ce0eec1ebc787106a1f0a1e7c3d70df60f3a3f9c7c90fe51d9e4218766a6ab023c07982b3009202929a9c09903ce4d029a8c12300754d3e03981e106de05729a6c1e101d549f62178546a4c349f415051e580ae4792066c0cd0d2e49829a5cd111a2618b4687426580d609923a2c74501994d26028810325194d1e035836725254d1608a93438976)) (q (ReplayFast.packedGroup 6 0x22740a388a5026e0d1c3d488012a3a25ac4d289690aae053427d852d202e40742b69026913b23dc1988869012e02641cf950b041625b48ef88390f5654841a348638726545ca848097013602641c78863073e542c1e4820b113a24dc4799022926f24dc7d3d51d0b0224ca479c38f073e542c1e4889d01b6027404b808d013600c44798fa71f7a0acc7ce83671fa93ef68498367227d3e9e13b82830c0e07541d883b31f4e3f947ce8fdf1da201a442580f91fc618747f586951f493e9e30382b30092424c79f916300d203bca1e91610c3a459ca238fa50e4e18fc03f4fa589623e5e33e88150e8d23ce1c7839f2a160f2444e83bd01b6027404b809b006223cc89090851f9644ac89281d5076209dc141806901e6181c793884b225218748978695288e4aea479c09d01360aac00f80311f4922761cb8fbc90c70e3c1559509013a007c04d8031113a0f247cb8863072e3e9a431c3c9005e007c0a38097013640cc4798863026e3e0c81ac0a3125d40ce017801f028e025c04d80992046060ca9490351f060acc8195035aa3a21f409b8906a067547c81f836704f6410a811cfab20d6433c1b382b3219209ec8624f979f2e22827dec2ab013a007c04d80311f4f40948638fa5a77a097a7cbc3b311852276017801f071e051ca848f9710ae22741cb8857005e007c0a3809b1f4a40d480b816f209d3e9642b809b1f4a41dc0b590fe9f4b059c0ba9094913b027404d93bd113a0aac00f80310132097c4598241204642d40b390689f2f00bc00f838f028e0aaca84809d012e026c01880991f7a40cc81390b91f2e3e940b3885f277a097c44382411f4d40ce1c781832a3a241c0c1802f003e051c155809d012e026c018887d277a04dc12f8a29048240cc0cf8f7ea1730abc15881a521720a1485a5027812e02647bd82af0562409c1429022aa53025c04d8fdf03464122a93c8390f564b32812c09701320ac41568fac9f7b026c8128fbd033e068c81a4fbda04a025c04d8f83033a3ef2a92c097013602640c180a3218e3eb41568faaaa47082c0e15121a10a0d9c8905521826a0712a8fd017072e404aa8bd5171301547604e80992a39431e04b809b01323e9c86282af218d545ea8b894eaa3b140c2be551b8df21c14a8955198cd20b62a8bc3b31509409604b809b01323eac85b81a520495456a8a8955075624a2a8ac3a913730ecc4dc543d895a50f2a89d3d30cb5544604e80990f8d543e01f807d25be209aa86c9990b062642a85c0970132070aa84c02f01b20572a83c409280d54162c2896aaa071b74a80c7090de553fe0d18fc4a9fb16444b554fb875e261aa7cd273029d53de11a82370d8d53d604982e10e8d53ce05a83a5250d53c62dc80d309e553be9938488a9db0454279471380d6087438954eb89620f843088422a9d3184421054e7823e1f82a72c095095e2092a71c2ef03ba4ab2a70c0f301fa3b32a6fc17102a553762e0859ea9b70444a6cc1e301d5535e264843ea9ab0bd415d94d384520aa2a68d1cb2945533e02a808aa99b18f431c8e1ca99718cc31b862f1c2d5326285853907de1b1aa63c427007552f603894bca98b12542498f88a98714042a3542fa85e106aa60cf9102e23de2a5fc4910cbd52f603a8548a977044c0828f8ea15742ac306908ca873129c2289439084152e601f8495014d4b6e2b684848e770abc39d50a588ce1174852473b814a1cec96d54b78c3a09daa5ac1d3023e0612a59d3750e6d52c698284daa95f172c27754ad809a04e23a6c4610e9a01f2a55c11b023e3deaa54c12f24ad1f8603487e0a94f018c01d54a5843e0ac496d54a38bd21b8c363479185c20c2c3c892daa9430b8410f82ad053d527e25a860b08394a7694e830ca93b07940948164a937131c21f547d898251f2a4cc33707460d6aa4bc2cd020e4a32a4ac7ad0f99524e26591f8a9230e4c901548f84a20d62a46c5090af1522e0918192a9131b042fe54878a061452a42c2fd2469520e33086fea903132c347547f821213caa3ec3eb087551ee35e8514a8f31c1437f54778cce1acaa3ac6ef0d7617fa4f9c7b106890e661cc89f29457140c28c43998732160c51594738a06145aa38c6e506f551be38683270d5551b62808518a8d7102428d5469873609641b04a738e161bfa521c70b09ca17624d2c5010a2d25d61cd86fe92230cdc1ae48b587360d6a1ccc8b5026a050c48889f30b0e290c4ba83990f7b1ef43d692209283178432b439994e60244049839907660ccc4a083ab122226941c183a30e1e519e10583d2a8cb1dfc3fb546390721baaa30c70d0dfd517e0a08518a8bb17942f1803aa8b7140c2bb54598412080c07548b5916a162c4f9545782860d7aa2ac309056d514e12c8358a8a317842ff544f86660e62a26c31b07a1512e25e84eb01d5512603587e5255649ac956801104c9511e04a84b11049511604b810501d5510e084944180ba4a1a838c1d903aa0774838421582260852a1fc7350fbd50f61f0845728771074a1cd33100fd46261729188a67f078c089933e906301a4294883124260552a1bc1a5014950d617283bf076d50ce02280f908c601faa18c5e70cad50be998807ca85b16b42848576a39f079409481928ae315c48e7542b8d26182c33c53c7814a4f1c0fc5429825e064a971c3bf039e4b8aa13c1d906ce) (q (ReplayFast.packedGroup 6 0x55ce47389190482297a765cecb1dc23b1c0cf8ede9d973b2c76681a31e0d3b2e0d2819d1d95555e06f80d1042e555aa59d4b3014d55c6ab18f52aadf0e34aa2543b8032001ca1d556d8cce17f2ab5c04500fa0ff43bf8728aaaf01c40379556aac7114422e918caabf1c9c3ee841aa87f50fc05355558cd61bfa840c14d21610e2eab1838b2102557c03a806f1eea11448dd508187161334ab4956301be034403888712aaa0e4c1c682172a8624ac83f911d029a420485789beaac70e2c26695692ac61b748ab556980ea01bc23d556780ea01bc7bb86111ed1559697c830c8717557c1c55563a15e455aaaec0e301be01d403885b92aba16daab0c07300e201bc79c908f02da43e28abd1572ac2282c2ad89beaac315442aa89c8a2af21fc438854d10f142be03a80712985420607180df0dba16e21c5d561072601cc840915900e242c41c591bf2ac2037c0688217223a05b41c69562a1030e2c0389157215e559484050a98efe0fea840d1bf00e201d4854845501be034410b908101ee05e40388075215201cc84886e901c6034497a872f0c1e204c27986910c8555961c99560a2af0e2c29291bf02e255841c6807500e6455cab1c36710c146fe03a807100de3dd478185251ed50e2e03880750a92558450595632aca0e2c4c9887901be034403781f5042e3c8a1c5c38b237e24c2ab2d561072601c403a85491416264cab2887901be034403881f5042e4202ab2c07100ea15244c98a0b01be034410b887903ea05c488e556380e201d42a4807300de456479d909102e221e2ab0d55f00e201d42a48073234e466c85191510a4a1bd436d860f1425557e07180df00ea01c42dc85b70dba55762848546aaab038c06f80d100e25554aaf817102f2428caae907aaabf555407180df01a201c48d390a102da443caaec2170e124dac2dc555581c6037c068806f2aaa085c384936b0b723d6aaaad55500e201bcaadcf5902de3beaaabd5532aae3b8c038806f2ab3059c77d555780e2554caaac06f1e35554eaa9816d02e64062aa9d03702d241eaaa8c2690eb60552aa7c16d2221553606f80d12a97085c1cf8210aa93038c06884eea37f01c403783671e0545768df91570c1645728dfc60f0c1a46faaa3c58110f55516039807106ed550e4e4887103ea2622aa0c60f20f954fe03a807100de42747a9816d221154f603a80732a77177c31355398e5a1f8c228841b001201f2a9bc6530caa1882a1ac1cf286954d617192688e2b1c541325533825e04940e0553187ba111c20d552f843a54b61788264aa571364a94d38f0ff1548e028810301155486012802d006600e4a8fd1cb0a315406907843aa90b132421d53fb8bce197a9e8c68b0bce18829c3c3e509211cee1cb82af270e061400280150e754e1e3b7876d0f2a1ce414e800701494c362b6818aa59f0774179930c8e770b8439d52bb83a6047c0aa527d80d2076c3a35271824a008c19c8146a4b715cc8fb521d85d209a2358c06108f61042356c6ad0df21ac28b3c12d0a6e05928b1c1d902a944fe207805f0c0544be1d281c3038e44960919256a24301c40af802f01d543fe28090e58dca1b1a864c70f2439431623c938708f942e636f925aa16b1b942a250978dfa1be496750778dfa070c9fd81c0a0d717849de94850cad41a62ef85fca09f1b942a0440d867604fc1af4405880a103401d504380ba02e281ac09d01364f42819cf35228e112c8a450278db654024f9c9f310390d263d58348a047060c04b809b063609441694fa784a20d82524c40908f1060e0c18fa712da23cc452858514913fae938807e9f4f1604524d51d12d52266400852c8307218c44c870f030623ae379889b81ba036c04e809b0d761b6c4664183913223cc44d886311d622fc04b809913fe028ca8e81831469226644d88991445060e0c18fae9447293ca8e8581146928361598fe09133218c44c870901ba036404d80992a3a4dac2d990e5072e45c244cc09d013216342bd88630e12226437986dd1267282450685911445226644c858d1266227604e80990af5226644e851d10c6542406e80d90b72226249bc6db0de1226604d809921ca0ecc1cb8899029a425a499c933144e164c51d49338b1e166452a489d926e226c4a78863126623cc4508183113a2322499c70910c6027404c89330afa1af4379489d812e026481a8fae9137542444d889d115e25a6a8e9016915f5474455c8af0b0622aa485c6670dfd2276479839f013a025c04d8099038a04d40a1890b24421ec442093bd113a292446fc70d2905226e2c48fa72a3a226c2c088ae9137547404b8099073e071409a81430b0221f4483889b23bd233632e865f0cc21a3a462c6810d55226e41c87ab2441218ea848863119a3fac464951d11ba226c479858111bd226ea8e88dd071e231442d8099113625a409b8183202605344d288daa03b21043754feb86363faa80bc58b0b0a27927f5c39d1fcb025c04d93789fbf206c3d7489d8c7218cc31f888714b2273c8e8889d1421233643183932a2e025c04d88cd1f9625ec31c831b12e609541694fcb873a025c04d83232a313ef61988137068d25a6017801f11ef0e3c0a34869812e02640e248638726545ca84886310d22492479c39f012e0264a91489d8a021b8493e48698da20274017801f01360e3c43488f70662) (ReplayFast.packedGroup 6 0x3c6cac78f58a7db56bc07180d1003a13bc95bc4f129e629ca8abc1db0a520542509d5c100ea5634ae0823d00ea566c50995d127da08f4ae09157026a110c03a95992baa11ac0b480f901c6034403a807300ca45548da82e3256e1c9ca5795d323755756a3991e2aba7076ca72515780ea01c48ab55d1ab8201d4a9e55cf8b0a21eaae6c3090781566eae6844300ea566cacc55cd80ea04d4221802d003a54f420885170d820a142ff55cb83761bfa9f6d5c127da01d42359114ab8f0764ac953eda7da0af29dbc0f7276d4fb60e7844301c6034427795c1047a05cc07b804127da4df69be8776a7db16f4ae0823d02e603dc06f8075005207e40cd93ed0326560a9f6c19b27d9570603a806f047a5704ae38f68ab93069407880a6ab8f01bc03a80711dfa05acae1c135134a21e2ae0c06f00ea570491153b1808e4ec2ae0d5c100de01d40388efd047a04d4ae18f1d02ce01bc03a80711dfa3da429185531ed6224c2e486ef2b8b1af428b5585808e03c4ac255c380de01d40388efd0b963dac2918f68ab8301bc03a80711dfa3da4291854d0aa60e2c52555bf8c1e0b8c07e94490846004c00c9534ab7b01d403986e10c4d4ede0b693b700f556e6393807aab670acc05453f786c649d21e5c3cb27ed568610e8262ab1306b494351818af615b450348d98d9e1baa11ec2bd11b2115c46c807500e608f42359154847b236403a8071047a455e23590a6847b455c46c8075047a284e2359180847b08f446c8a132b12163422180752b4205c40b6905d222a56e4acd91f4ab430b8c46c80f9047a076c98e559bab5e54f2509d5b711b301d403788d92b1208f403a806f2b363da40388f010a5201cc79c858d2b6656e4a5e84430892183c7b08a132b5e189437f869f0e0e5682acdc23d0b1a56ccadc94bd088656f4ad7845300ea01c40378efd0dfe148c383870b2b3556f603a806f2b77114c22f8f5cab731bec9f385d4ab6701d403795b2aacf1c3c37f83c50ba9455e03a806f2ace455cad9cee508a63baa8abd56708ae01d48ab5567847a56cc15e80752ace563437d858d0886038c06893e70baa13baab3c6fb0b1a52f422180e301a201d4038806f2b724f9c2ea84f50d46559c7b48efd1e3a148c2e18a0aaacf01cc03a86250b1a52f4038806f08a63c0479c95670a52284aadcc07500de2362adbc0752b193ba603a8ee92b6e115422891a0ab6f46642339196ab6756cc15e55b580ea01bc22b9222ab67110c07180d127c613c2ad0c23d0b1a52f4038806f08a63c04294959b942e18fc50d553d88c611ac8d642bd857a115ca9e42bd80ea01bc911423d847a115c15e557b844249a289ec0f702da073489e42bd847a01d4acc959b047a55ecad0844300ea01cc03885cb2b6646648539155222a03dc0b681cd08c646b4ad786ff057a460489ec2e326390af603a83c3050a44f4021807500e6455407080d100f61c9c39492830e420af419686a3237a1834a9742bd843a0aac15e824522e618c4947c2e9251d56ce235823cab5f038c068957709e156ae53b8309135d55ee03a957aab4301d422b953d0b9255ee23591baaa7b01d4acc423d80ea01bc11e9222a7cf00a400e83530372051a774c07500de3d4c7ac844d1ead08f603a806f047a23667a984531eb108f6acd8ee92b42172c2e4957b0886038c068807500e201bc278823d08a6117c77e8f1d1eba56bc0b795771daa01bc03a91f30b963c7406f802911b23c3c0d9819291b303c4037807500e23bf40e680731e6e067c0fc93e70eed1e7e390879e847b01d40378f692b6201bc2e480d10886038c27895af1db200b400e84110b9256cc1a98029003a08f41d28146847b01cc0378f3900ea3da430785cb1e4203c404780711e02073446c95ab0d4618947bb828511c6243c17884b51e5a08f493448d980e601bc79c80751ed2183c078808f00e23c040e680e100560b8c46c82af05523d1a46cc69100ca238c931953d11b156ce03780751ed2110c37f95772b6311247b055af81a20074a7980b52b5b19a437f55ab80ea01bc7a584531e9d56a61ce82dcab4f05bc0e681fcab4b0abc1598f26ab470ac479f55a180de01d47b584531ee9236620a88d8ab3f4954432559bab36115cabd838b1496567c31b8a40ab3f038c06f9591141616e48df559d90721eac91e559b8886038c068807500de13bcacd84652b323d9aacdc44301c60344277807500de3da4accc46908d646e2774cee900de01d4772915788d64172774cee908aa269483280e301be51cc2dd4ee9934a01bc77684431dd2455c7754ee980de01c476e8ee91dc2563c77542258ae64e1a111c22504461ae2ac7c16f0a4a21e2774c5cb1dd61134774557d8fc64aac90892ad001e0542abdc5bd2b1e0e2cabd957d088601bcaa48f72ab2f177c2ff55958d821aec2a3559385de4c72ac8c6e1215d563eabd844300ea115c235954923715536aa69461042d18a63d5834a8c4b18a435d8624ab1b11ac22b9198ab17112c8c75589888655228bcc013084545a68b482af22f1561e1789446a7db03449f65585834a52caac1d583217a068c7e05583834a06747d8557b88d255eaac0c16d203d54f6370953caaff1b2c381557b871655ecabec5590ab6224aabdc44f00de01d47b45579843a54d2abbc02d003a199c208557587c21212a73c1d329cd)))) (q (q (ReplayFast.packedGroup 6 0x55fab63c6270c465b162648438ad8734342c18cfa90071eac401562b8a0258aab23c5912c8d5b062c385811c695afeb5f85830b02390ab5fce8b0b0e38e2b5ec2810c495aee37185eb0d8d5ae62cc85911cd932866508e8b0b0a2f72650c5810b122f4a5aed6b916ba161465056b98b0216245ad56b5ad6a160471dc5871c755ade1989252ad6b39142c18e8cad675acc6d585831b855ace2c085871b515ac61f283f10a295abe8e58514ad5b2e4c2c08b94ad57119422f845323555aa62cc8e66ad4f0f94b52c06108215a8e281851507ca10440308516ad43179412585fead3f161c5ec569d8cce41a2b4dcbe50b16392ab4cc6e10d8d5a5eb4b8bbd0b0e2f72b4bc58b0b12390ab4ad693247938f671e85870b122edab49c13528e55a46b46968f9b56162c5ca568d8b0e16245c74e3d9c7a162c5eb568b8dc6576a5efd68b1c8a162c5ef568b8b0e5a262c48bbead0f3a94b42c5871c995a0eb418c919922162c5ae56838b0e16245ac56819926162c5af567f8a0659f6031967b80be1462b3cc66707e559de40a87e4a8c70cc44199462987b302c61e814d155d204e40987e4aceb164c38146d786621b5c35c5673864e0f42b38cfdf06954b9697286b2acdf1b8c1be566d8dba491ab35c509209d59663719658aca309048e6d6512399494619892510dd559a638290b8a6770ca499d56678dc210bc2a049f38482177419889f30bed5996120966386620d12b30c7050d51597e120834aacbb1394354565b80b64a1ab2cc2730c4d595e2729636acab0c7c35956538dc21882b28c33124a157e6afc8548ac330e74b0c46298c521baab27c09d2396145428b83e5027a00eab26c6390c7a3222b25c6390c7a2eaab02c09d0076051cb0256498ab2157457e5351813a145428b83e526a1591e2c98e5cac8b0e241bb5643a8461752b20c23d13b958fe11e89d8ac7b08f44c4563b8e0e1bfab1cc50b00754b4e96986eaac6f1c2c2e85635863e0b7292ec2730c490fce1f9925cac6708dc11485feac631b0435d8540ac5f07940948194ac5b1b4c3378702ac571b742a0562998de0ebc62c46298c5220e2b13c50d0d8d58962cc8e68a92b52541e0530f82024c3ab11c70b0bad588619082dcac3f039410b4233a89e08cc966561d875635b2b0dc3ab1b11586618d82dcab3b56748e6561783be03aa47ec23d11f9585612a85feac270c7416e552b81f654aa39dc2e50e754f1e07893c6a4ff075493f526183aa4982041c0fb01054dfe090937eab8703dcae1553981f654e2a71c06b29c54d9e07b9366a9e312f4a7854dd89525372a1cc0fb287120c60ed8830a85712d4a1552dd85de4b72a0cc4c928311e3e079878ea76304749d855b3809256caa9ec4572a7941ae37e906aa61b075c986536383b64d8aa74c4b529d1533631794cca76703d49d95437808e50da99ac70b26694fce07a93f2853b0bac14e484581fe2112421c0fd108558462588488ac1f12b441e45a183ba1682417c03f105d574e25295d2ab83079cae0560d83ce3edaae4c0472b91582e0f0815ea9c303e4a7054b785fe52daa79c10929e508560f18214ac13199ca285469871e51a2a02c1092809209e07788269283198c4a056078e0e4daa2b8c1e70ae1476617d91d893c716042c389e2ac0b0f9428c56038c221c52b00c0910126513aaffc4cb2bfb0bf407555fb84820ae2afcd04f26c957de28a95f58d7a1bba3a1c7430006004ca1755f38d86189aaf8c5e10cc617faaf7c16d2b2557b607c8714abd71b141be55e9a4e601f2af3c3dd083d579608480b6a8770ab494d4715a8761c5290ec221243953fe31c86331b09214642894ff2185566608a81110ba5532e31d86350c7e3ad2911d22308ae566270fc62d0c7618e470f4e159c32532c70a523f8a6648faaf1c75b02a5578610e82ef04c5577e2818578abbb079ca4555db8d8e4cb4aecc5eb0075575e1f193ae8d5f1c3435755d387be124c24255d1826215d492b55c383a605b493d92e0a72f07840829396ab83130c2b985b6ab6f0e94adac70b2b5956c6090836d02b9566e1138276ab1f0b9408091fb8d3247ea854c459093a012c25383dd2b1e54c485487deab1f116424e804b01ea1544a32c3fb28ca1362ac6c2112192083aa96c0df01a206ac1084a138c2254b211ec23d1426115c038806f08a63c02aa6c7370f020912392c7250e054fb62b485b2a3031a043124fb78ae60652774c1cd01fa1f82444c51d105508f611e8457142521460d2819d1f6d105ea3985b2857b51cc2db423d94260af411e816b0a4a570a15eca1323020af420b84151112564443c42bda30201bc11e954d1e4201cc79c8ee914260d9c42881cd00de046c221806510c20af494880ff01e23dcc76c93ed2b610af6039806f1e720b8c1788f4f1eee0af4351888d071a18fc449554d942656d422180e301a2284c8c084ef00de172ca5e8f750a5221e28c0c23d026a460428d54af826a146a8c0ca13088608f409a8ee900de059c79095b500de037c06895d52b5e3dbca5785cb23ea52f47ba95670a52083c0d791811e2552bead780e301be0344a574ee9847a01bc774954d02d205ac7ac554d942601c40378efb08aa4282a57d54d09e93ba677495b7142608f409a844301c6034403784ef134a52bc2e58f591eb6148443c54af80de01c4adb8efb1426) (q (ReplayFast.packedGroup 6 0x1512c0bc6fb0d6560560ac837cb02746ec22b8f74b0230dec13d8380afff5ed4bdd567984fa0df2a28c6bd0d7e04ca18cc3190d0a1ab28afc66722be0954a2856418bbe552637182732d8d51862f184070bf91cee079873aa2bf199c9f58407302255248af86670e161acc27186ab28c25a842f097b92ffe59e2aa4d81122be199cb5096410df61aac35985e12f725524b2756418cce5184b719640b023199cc07c40f2df9590633385e10bfa17fc203840f04965904bd3580d8d861aec1bd580b84d608e2c04c6c10a29601e2c18a34b00b600c4e0c5570abe2702c01c8770b0621f28afc3270cce17842fe85ff080e103c125915f2fff5ffcb20d63d047a5904c00c3ab12b95ffea8e97a6affb1da439457fb8c361b1abfcc39f0416071abfbc3ab158951861cf9460afeb15dc2be942d03ce03aabf0c6e30c4d5f7e06a961eafa7077c92b4e63ad72398c7455719afa637a2301c5e10c0544ae372971882770e8c0e381c3027644aa1b9c3730d8d5f662d19559035e1752aacc5a32919554eaa98f1b2ab23b8ab13d26f027146562039520a2cb1a0432c515fafa25f64b3c82292fbd44d63709626a257026401d5127a3b25dfa7e8cfd1226a0abc8954a0da2be28348935137a3261c048ca512d813a5f827f3c6fb0d553f4e7e991651fea0ac489b4fd39fa60ab41598fe69fa73f4c157912c97fb0ebc1d58bfca1cb5ed4872457b8f8e15ecbf9c4bd0b71318e1d48c62ae1f1af4b87577f8c4a5dfc906578d831e5e32872c50921c95bd6bbf96f4afe30bd417c8658afdf535432c57ed85ea0aa2bf5c1f522395c8e0699722afd344ec7ff82b322fd5f9e0f2815eafcb018c2fe56dfadbe44129d9c04b27655f8e0f2812902b95f861f2803aafbf03a41545581afae40f4ac08eeaafbb05440078824afb7046c0a857d98bc2199c32c865d0d0659e6b3c8490afaf3c84780817320fd3c860b381691e4146ce25791b287e30fc4248575581a65d52973c2eb25cd5be6b7c857ca5cf0e5c97357d5898e10eabe9cd97075234d2be8c5e10cce250432e82292f715f3e19b90e4a6034c041bb57cd88923da2be5c50d02655f268d3870123515f1e0c68578af5f1b8cbda86c6af375e6cbd757c587563312be1c3e32f6d5b8633397b912812be657c96e0af830df4bdfc12d0d8d5ef622784691ea55eee3729626af73197434282a8af6f0ce419d803aaf6b0cf419f803aaf6712f42774de187563782392c6cb0e495ec617f8276af5f351c1d98ce69cc7164c73157ad8e024692bd5ca51146e163c50f57a98dca143419f86c6af4f472c01d813d0a2d5e9682786e52f471b141bc4cc987560ebc66457a1a2fe0efc8874b2587522b9a58bcb17164a166458c579f9656163c591474380da1d0abcec6e70d8d5e6e1d783ab19a9213e0c6857c8f6f1edc4275799824a049c363579781ae039c10b5795867e0de2bc9c1e30b715e462f096158cca5852bc7c12b0a8d49861109260a25f516407580ad225d5e362888578af174b143b95789815a0b62bc3c66521915e1664f855319115e0e263847aaf031b1428a577f8dc2188a35ac6f90ba90ad612086b50f320ad2bbec54727de1502bbdc6cb0d9e3a02bbcc6cb0da234cabbbc62f0c7232e2bbacca52ee7160c64b57718212506abb7c70721715db6625824119755dae2c18e98aed3506c28c576784760a32bb2c08b05195d8e1f1843caec332fc31d8c8aaebf0a54a67828e9d7f18c475f56738daa59cabaec4e508f548e62cc9238aeb705348505759ae8e0d6291cc4fb24715d5e36d84f6aeab035c2dd5753965a155c73357518a9e157458d4c938b0e324aba7c5871c954b9e08e92e6ae9b4a340e1574b8d821414b6357378dc21b1caecc5e92bb15c2e2f5970aace7200427d85990a5a05241c048998e1a59ca40cc899106d1ad640c87ad06960d1409a86b52e6e1462ba4c3f70a354d861989360ae8f092412b803aae8b1b8c13985e90852189aba1c7970f955d0696a84d8a8c71b44a31573f865213a43564803868e200c29645db8bb617dab9ec7451012166ab9dcd0d075e3a32813c393204d5ce61c886f4ae6f0fdc2fb57358b22164c73057338b023a6a9b0c24126c12c5e2c88593162d5cc63d58760ae5f0cb41484425884a0fd2b96c143038d5cae26185b285af01d416b4fdf9fbe17dab94d40f08815c9e2a28547098e16dab92c0d70b715c8e07384eeae4304b40b0571f8226085cb8ec0e709e55c6e1c89452ae33142c3635717a4da1f7ab8ad38100ba0712b89c6f90ddd5c461c686f4ae1f1424b63570d885e11eab85c26d0c4d5c2613e8478aca710bcb2957038dc65c0ab83c6672b2d5c163338604ae0710bc313570183ea0f029c0c1c127020712b7fc05705215bf612d8604a6c34d841a256fba6ca47aab7cc4c30b715bde11e8870adeb10e431256f38d961b443668d2eade308f4b77c9bb0b0e2722b76c13d0a315bae2c38c96add3050c28d54898a2a1be4a4456e787a60a141ea56e58c7e321a57cc55d0a9e156457c56e3819e036410b950aadc35b842ab855f1bf15b8657d855316315b7e2e29184adbb1bac36886cf19b556aead588e6adb7161c2c08cf8adb3161c72c56d78b0e3952b6ac6cb24a55b4e13d86f0ada307b41e756cf8dc609cc2ef8622ad9b199ca3c56cb8bca177ca8056c98b32) (ReplayFast.packedGroup 6 0x74c08f8581030e1dbc3c3925505de0eda430c3490b02241242ec34901c6037c2dc8029003a140c2bc8861071621948df887b1232153c0a38071216206ac484885c90f746fc1c585030af20d24038887b112a22ec45881ab2162224c484c16d223922562c4834890f746fc36a854f0a0615e403890b1026a00a400e8147035644740b6959e90cb0e2c09a89031436259444a83332da921861a4859313bd0d961a4836510ca21841c586df0dba25f42a88997143d21861a4886510f615741b2889510c221b244acf3b069121861a4886510f615743728895075e218243dc36510f6219454088b114361b941d7894a91630d242a8889290cb0d9443288b11212038c28e80df0b720e2c1a4887b01a2224c10b97ea92130d94432887b11620e2c50d86e511f3252c1d78a8091630d94432887b0692163447c89090dbe1b7445883af143d2426a5e8a1a91f321941a4851d12120d94432887b0dbe0d242c989510a3a037c0688071042e25f40fa814d20fd21ee1a489af07161b7447c486586ca21ec432858d069252f447cc9930b2626d243dc8f910ca0d2448e887b0b22225248ec86511f226343648349123a1bac42087cf0dd20d94039806f03ea0f0418183952aae04d4bb38628931b1b944e448f98692161c4c689f1125a1b9447c904693e30d2443285931401263648e86c914792476432891d0b1a0d2403a80710b26152448149358b0e2632490c3ab124123e61d5896490cb0d241b286c901c6037c068807500e601bc10b893510ca08f447c89f10dca264c2dc8a4693e323e41a4893506ca219406880df042e1ba403983952a7e265c370910f03ea268c307914e932f264c1d7893091f30d9443280d101be085c37480e300e201bc28e85b911f20e544abd0a32a9e3d6a47cc51d01c624d406f85b90dc621941b280d1042e0d2436486bb0d7a01d44ab88f9141607d44f8911692af0d2437588390f761c94336823d01c6037c28e85b900ea01cc0378a471346160433789970af226a4330818112ae196414c944e948f1c9417981f521f6445c79192d3096a183caf64865926a0d9443683ab10c924d63748365148e411c1ca89352aae225249ac1350d921bac41c87ab126a2472823c6e5143d291e1b280d101be085c1a480e300ea01cc28e8a470dc629c44da85b9112a07d487d860f222d291e28e836501a2037c10b86e90692038c1ca89b50b7222540fa9110946f160451b4935a442260a1b2c349126a0d945238f3b8a9e157443c4a478692291c5204a5180e601c48ac83672161291e49a8a51148e1c943368073126a1ba41b286e700ea1892528c07300e25912503c581140d291e1a48365148e277e2c389de94971574c104a478692164c520c587140128f637588390f565a52505c349120624742c9807300e2038c06f85b9212201bc79d885d02d205b482390fb2a5a16042bc890493e301d4039860f121e1894336872490330d9c40c88d893d703dc0fb92c100f9266e4cd8a7693930d24bd585930b22281a4bec8950b2621e249ad491126a0e244be499b89aa27ea4bec94b15020ecc4be493586ca286c1a480e301be01d403885b91212466c8518525234d24265408593143522c6498859312a10d961b286dd10ff0d242c389fa86cb1b841a4836510a7161c4f84365847a5bbc1a480e301be52f42db94870812161c31789ea869301d4037823d139211e411e89c914a2292c1a48a41081218bc51e434986925644505434986ca29041a4983f12690d26c2183488d6f178433184090bf90d961a4836514a2292c0398071047a272435b862f147a610436186bb07011ade5288a4b0c66291a296c3330d710d9643f814d12690d265288a4b00ea01c41a490a70aae21fa1a4d847308a2944525851d00e201bc43f8557069241fcac08365071e266c0f7814311610d96038806f14a2292c43f85571e021474c229847069241fc07b97d7047a1b3c429890923a2494c31488370d6e010c400807f0a5a1cacc24434980e201bc780887f047a214c07180df01a2085c10883bd071e0e241e48909126a426c1b282ef01f20d2480f804100fe51cc39585b32162612625994e28693066c0f68135036e05ec7d1876126260d22c23c0710a3a038c06f90a10a4216e4851584580e201cc5288a4b10fe155c8474a5180ea01cc038838b0b1a2944a5e8a0b308a4234290908eb08b0e2c2c694bd1416294403a80730a52148c8aa4a5194a255bc49a4a5194a20e2c2c694bd1416610e0a6887e94a355bc49a98430726266c49a83af14a1610e03a8071213a29443078a41075e409c4cd5841881255b2c1fc07500e601c437197e10d860e02c1ec409290d60ee3339839881241a2a9cc4a72a7160ce0b39832a36716348d951658cc24592ad9c0f32b6550de0789436b06f0484b0554d180725342c1ac16b26e93e9604a8fa4a52301a4948557d80d255f2c19c1cd2fb560c622e804500f960be3c4872d00f6001c132542f82da54e422892111056005c002942ea9cf0244a73582d80aa490aa4ad49524410c8618f8251052d0c56190831501d560ae029808aa91f0e84a4758298bfa5a84202582787421bfac12c1132591608e1999821826e494ac0fc2f929b5415e82b8f5902d24282b10c0ad2c41607632c91d90c55606e04c809d0af95f36a9e97cd1ec160660ac85472faa))) (q (ReplayFast.packedGroup 6 0x341458a814d1c61559608d9564aaff00dc20854179ef23dec7c094171f05551e01c80372a8d55960e68167034a011cb1381fcaa8f0d049964b6d96da160c5b552d7839a4b5c0a7553f82ce3e1a932c09305c20ab4932546383da1c3c9bf540385c20c3a9e7c32709e14eb61b39148a6ff47942ec52518fb61cf2924c6df2e2130e61d286652c7530de5ec8a9903ea2e6261ac10b03c2085a619c7070bb130c607f93ac985b04a4bf34c2b80a648aa608c10b042d2fd626083eb08812bae306952f0f1a208c3204aa5a892107446bc01311a7006493448d191a207d40f98a9091a32bac0f88b9090f711349e74679acee19e23dbc66728dd1c5e331887a8cff12dc33f46018242058227ed53f047f30dc11f8c350c7218cc6188c330bbe1c5c300823b09f91c5ea9f8c37047e30d431c937f18611a1e1c48378847f1edca9f8c370d0e30ac367924917ea08fc611863d0c6e30c461986670bbe5c1c11d925118065184aa4423f847e305c61c83ab182113fe07c956500fd13f6a9f8c370d0e30ac9248bf50f6e1b3ca578628847f49245fa953f186e234c3db8687185608fc61886670c0a08ec46c88390f56235a11fc32724922fd4a9f8c37154a1a1c615862f1866474441c87ab047e300c1c48273185a0a3a11fd53f186e18bc9248bf52806090c11f85f30d0e30ac0a6924917ea0cc4a9f8c370f6e1b3c46a88d123a220dc3d9836905de09943c2946309fa13fc38b5403a4922fd43db953f239a30da617c2ff2b3530b611d88d7a59a3042469d53f186e234c619862f2805234e3db953f186e49245fa88d3180630e492288390f56235cb4a8c2c91af54fc61b87b7248a20dc400868718561b3c91c8aa491a7100c20588d311ae1b8c13997b5185e30b461c87b70d0e30aca9f8c372ce620dc46c4c2f8806102c46b88d32f6a1b8c28193388f6f1a1c615953f2a8e30da343d53f186e1a1c35d86e1186618bc31b86331862308cc208c348d0f54fc61b868718461edc2af8aa48f6f1a1c9248bf52a7e30dc611863f186a18f46188637186630e436597070476567c3144687aa7e30dc3438c350c6630cc21786391862177c31387b72e1218023dbd53f186e1a1c61a8633186610bc31c8c310bbe5c2c46988d7080a1434bc786c68d13129426d4687aa7e30dc3438c330c5e541c618468791a6235c21787b70d8230bc34386890a82151c0f480eb09d2022423d4c2f885e1edc360862504e21504b9f88d311ae55fc07585ab0b5e30baabfc5a90b5a30be6178c2c8f6f10bca9f8c3724922fd431086270cda09841398c3918060cc436585010a82151c2c681492afe1edc1b455ed80c6097aacfc135134954fea9f8c392b3e300c1c983af182d567e1c6953f8dee1c1461a959f184618d4a9f559f8e0a30d490086f518661af431685152807102461852978dba1bd2924d249186e0e4494b8c3128061c1461a862d2a7f48046195403a49230dc1c886f6a52f0e4412c929706b21bf437d94030bfd4a5e35f86c30de21be42ff5249a52e4924601953f186218e461a954f182e555e1d78c38aa9f0e6c1c78898aa8f155c552553f84b2177c3009707186a4dfe31f840918454926a9f8c37070e1b7c37886fb2802493c02f9249186a0cdc46988d72e3630c431d862d184630ccba282732e8e4dfc1be553faa5a4a5e94b8c32aa5b0e149d5c33727471b8c1398378a673179c3635249870e4922985c5e9086a189a94bc62f0c6e18cc6188c23186a096433384090c0930be2c08c2ea37f130c24851bb828651ca407c59b030e1da440750479af60ecc68c4b95972a411ca488bdca08f411c331904717ae198431c8bdaa337179c31151598d061962523c39b148d43ee1cd8259148d411e8238b94a163123c2bb5091866e42263718378a0ff09cc1475065871e417e1cd83d0a08f411c5ec949117ba18bc31b8bd7174a2ed42c1983d1795411e8138bdd15022f6c31f8639174a60e45eb4f3b8a1a151a540c70d064e2312528c383249d291e1c19400948304042549264947b018c8964a37a67e12ec2a04a3383be02640899296943f0f1c1074a0b83be064a503c1012671006e3f3801a9403019c98549f1808204740ce80f7030e5ff403e49df83b6148cbed49c9896654c24cbc4a70a4a54c24c6c09b05f603aa4bec4ad07c2106a4b2c46d2841247608e81cb030d08de15482370cad24262e181d126cd1d36020874c920b076c9d148b1821212e49438025092121ee2f0865890cb05b4844486186ce453a42ec25f0521206607c807e8edf1b3c92a45278e5a01f21c5c7d707f9088e3b780e301be16e41a4807500e601c440c838b0d962174922883710c2164c8df91bb22b242c482f8a5105de149c307811b03b205a40a78223275521861c5881910ba1dbc07180df0b72218411e807500e601c403791bb22b242c47ba90650e4a183c25a8421023607640b487e32422054242ec38b06921dbc2a79473140d0e2e40c876f10ba286c1c58861a8e6272242ec3490b260e2ca398581146520663b7834928e628da3b7c34914820d2442e8a0710ba27241c580e301be16e43b78a330b020d223b7c029003a1dbc0cd81468edf2184014801d028e0d242a78071216246fc3b7816d2a8d1dbe36a83490a9e01cc8ac8071216201d48dd8527103204d406f80d1223a085c0d583bd21e6) (q (ReplayFast.packedGroup 6 0x69ca3183bd0b7a2a2443281ed079e1c6614d80610e1e0d540a380352bda10242fd888b20d61bfa0c2c1ed01e2518c14d89eb03fe1c3c2ec85d5097a144c0d383bd0b7a110c44581850e320f8c90c95d715121dec0e681fb2da21dd4545873526aa1c4a3bdc5bd08860f8c90c877b1e02157c77d8a8b0e260acc9ad8b528ef705e40b690a10ef62a2c3894a89951205e40b6909a95132a2477c4a8b86aa48c411693730d8d061622184bd00c203c41de97eb07860e6c0a395dd006a046483781cb03f61dd43b481850ac65fb41cb8f40911707b40789463053627ac0ff870f0baa176403081a7077a16f48f185690ae65a8c8378663039625d40fd81470eea04643b481868e332a2c221870f03da17541de85bd0e321bf41ec902110cb1dec389c71302f221923bdc0f126aa4c4c39c80c70ef207ea38cc44300c203c41de89752bba051c8378035006e072c0fd877b0f4a222cc228718951740c40b68a8982de3d3a445c2a905fa250420847198bb600fc0bc93b721291c4e796816f1de5158e01f8179276e42820ffc1ed28c6069c14d8a9f11163bac2b18a9d203e1c3c38c806112ea43240ff8a8727363c4a2edcf4708a63d0a0ffd01f21921c3c4ba81ed01e2518c0d3829b13d60ef42de81ff0eee1dd439a8a9f11163bac2b18a9d0bb2175425e87730e565774389806107ee051c5458a89006a4b3415487af05fa250432b881b0bb62a5a5e0c035028d1c6638785d9022a175425e93ce8e271c4c08a93ce8e27012405282ab26aa023c8188bc10e323c2c7a68f4b23b2047c1f087131e65407e44581ed203d40c684d8ef908aa4262810c06106aa17ecc1e501f8e1e175437e85d9097a5fac1ea4f13813e3c4c7e94a9d911607b438785d90baa12f454e4f1388a611acad28f4a8ac7158c07881a7077a16f40ff803f26f9158e0d3856311e6215a2b1c70f03da0a6c2ea85d91116575c2d185ab0a3a16d41f184bd24323bac1de85bd034e03c40ff8777100e1d644f5851328c6027c89284831e26158c80f81250d8e177c31e8a96a03f07b404f848307c601d4030803b0b6a12f490c92712bb53c4e7808f13039a406e08f81509dd7069c44581ed0e1e17642ea84bd151a2a761cf86ff2fd6425a445ca9f077a16f40d380f103fe1ddc39589eb03da1c3c14d85d900c2518c04f808f0886100c204846d2e7e16f41de81ff0eee201c22181ed14861dec3d292c325561dcc38785d50bb22a74479848303ce3bac446888b16725e9c8ea821b05be404c2b3862f04ca2cfc1878271062e3cca775c8f3073e16f422181ed0e1e1764775888323aa0c5c1ea50139e023da47b781cd095a2092775c6390c5a159c7b497671edd2a7654b8a9b0c72524454e4a9f834e1c3c0f6829b0baa1764030809f013a478c1f285a70ae6120c42a8a9f20262a5c2088a43244a3bac54d5013879e3b7e2f086631dbd2a7e38781ed053617542ec91e30b46069c04f857309062a7c2b483e5077a16f407881ff0eea1da43bb875913d60184a319013151a575c208866312ea2a2c0a38119039e0ecc0c3814f20d9404e38781ed0baa17648f181a7013e15cc241840914862a5c54d83931dd718e454e4ee7af32051a772c11f030d2f06024807a93d71c3c0f6829b0baa027c5e089ea9dbf5fc49a04bc183d2048403093ef02be0e0c2d181470332120a4f5c70f024201841e9839f0736051a38cc04926aa568c0524483873e070a1dad4f705510a6ea3181ed0e1e0a6c1da81750baa6124ac042258986089220acf6b0ada3d921dac0f128c6069c04f97f9053616f41de9565076a07b438781ff0eee1d3c9d885d53086612477743b58b7a0ef4078829b008e069c0b9937d03fd0a6e0f6870f053617621d8c4c3270d0a6ea31809f2ff226940d3870f05360ec401f83b5082a072c0e89021185a40c220ac70f01e2518c0d3809f2ff20a6c1d8803f077a16f40fd938f0eed0ed61de83b503da1c3cc249843203e404c0bc81cb13d50ed60e6816d13d50ec64d281ed0baa612477584151dba05bc772846d15190a6e0f6809f2ff21c3cc2189a50886575c0789463013e5fe40d3808f077a16f476f81cb03f61ddc3ba87730e6a0ec4772803f014e029414d95df23c6126c82d429b8556019c0e584bd3092145ca39905d20360fc40bc811f20b62a4c24184810e32209410d829b05be0aa482543b180da0ef407881a70b7a518c4d28edf039607ec3ba87690ee6027cbfc808f076a51cc8f1841508aa418c80f84ad296a570c1d88824882b3bac76e816f0a4a2a421dac06d077a03c40d385bd28c6269476f81cb03f61dd43b48773013e5fe404798492bbe478c7738bc10312105441283b517a93b9e22b8eed0ada3b9ac24c9a503d2611e28b850702bd3b7e22195d71dbe40ac22a902ea04307440e69020b08b0abc170830aae370fa420852f9a5f20c2a837d71b1e2605b483758438baa15c428b583d882200dc0a3583988a6115c789506d9dde41bc22a906c87870f0cbf5d3e3022a13c2bf3c60f0e295eae2928560af1f11b4aeb576787c212b420e573f807e01f2b8dc17902de3bbab88c0d301ce13c2abfc0212afd5c260f38192addf07a40b156958f4a210ab3bc0630076101caf65627812602447d553738bf257b2066c2e701991e4610f82ad0f2130f67c28f7f26e63e0a58acc3d0146) (ReplayFast.packedGroup 6 0x4eea45fc0a114c62a1404e809b0cc20a6c32e8a6f0d8218c44ed88bf13660eac4c048bf864e1c3495486b28fe322fc2c589fe882b431c2b58fd08143105405080dd01b6027404d87f114de2336b34868f21721be432d47f1882a1fc4318862d119a276c53c975d14452336925966914fe26b41d5897a8fe3298c534897324960eac4d04415814210543f888cd0c1e250c307809d0136197c360981b13ea160c516494394ea250c06d80dd0d1e55941d789a6919b036c018827701ba026c04c8f311e1223343479565072e24ce4ad94fb1249233606d803104ee027404d8f3d0c1629bcb89865a8fe31aec3f7c0dd01b6027404d88cc853b067c0fc41898066007c20840a1882a01b404e8097011a026c04c893d1292542450e907112663bbc7648ef71e063bfc2b684b307c21224175856d072e1fc43f787f30f2a1db43a4930d0312028400a829c93d71f9c4f5493390ee181c04b802f013602644998edb1e2a3d241cb82eb146a1f7c9588769294a52d4797819b03464dbc7764a35813a3dc41f084ad0066007c20e8443089210447b149338db614a4a8e84f72c5624ca50ec6db09ee027406e80d90132499a43bc6db10ed252636d838d119124f6542893d1302218c1d589b2927b2a1449e86e3119124f64a783af136624be04b809b03060e7418d88db0df20b6246dc39d2899232613986270d860de2431c38910c515fe7688f2705663cfa20ac4150afe0264787809b1e860e5c4c0457f8db615fc43bc6f110b71be481a457f81363d0c04b9027072221dc13f827b0afe3d2c1698f2b055a216a43bc60701323c3c04d8f43003e00c479b8221251e1e1495888771e56097c155829c90ef026c7a1822101323c3c04b8ed505620a722bfc0d9005e0e340ae8efd01363d0c067809704fe09ec7a582d31e560ab4464814d11b64d6c49e82171e39105606d80d9019e00cc017801f0062291420a951b0afe21dc1c9838d02ba09dc77e8f37125e24f478e82172eba104249ec16f1ed124be04d8f4304420364017815d1dfa026496e8f0e90ef546c06d80d9005e00c4497838d02ba09dc43b893c925f546c06d80d9005e00c4316838d02ba09dc4a488779dfa0d9c79b457f812e3b5404e8f651eba126406c802f13de18b44fc838d2cda057443b892f13c2053477e441594c618c431689db14f25d7454280dd01b2027404c8a4f24ce0264787809d1ed610542c98a35143a14242bf551b8136027406e80db1136546c3784a4581ba03645378a752caa1bd491286dd148a16e450a85931ed5595653a8393071a269c1d78942ac3b1bec37e9654ac0719a4a3c55db873610326b8c57d2e1215da5c1cb831ae216245c04b838b0a16045c155c397aa16247464dc3ad5a16242c28dc2ab53161c2c58b82ab4b026c04e93bcab470b6c0839286ab0f042ca6755659f96060aaadc62f167d32c6bbb8cb10c6632caaa6c19b26f9518e3ee88048cf319e42105331a66225f2084c109287f12e427853cf841617529dbc5bd09e54ec63ee87d2a74f47f44be539b8a762fd29c7c5dd0dad4df607a897d092a50fa9bbc27705194dce0ec97daa627044416e529f81f660c2938c4952a5545963198b38a24b2b041208b3aa177411c752509997d618b45f75097a0421aa284ac4e90d6541be084810308f52c5e58b979f1669033608080cca0c7140c28b905d8afa57742bb505b8b162c2a825c023274d40f602c803b027a02e281cc2550cd656a2818c66b0bfd40be0858210a0575ffc01d50218996607a80fc5c503f5404e07d80f722053efe03380f905c21d127d7c6fd03853dbe97c92f29e9b14044d2851500c248aa7a3c9a51e17018428a429b8bce45920ffcf0b03fe0a6a7a0c123024e15e2799c38528013cb634094309e27026c17e98249e17069414d4ef985de099a77ac5151de71af4bd14eeb8c1e2a926a1c60f05de4a7a5a9c6e12e164c2c01d4a9f9bc6350c1d98ce2953b12d4b014a8b81de01fa4f5c1cf01fe1d22445c4bb087d21962e881130ba91c666de961d1d010b2e1658f8a8c974eec34743c39f2240bc0cf903c859740e40cf902a85373efc0ce8fae83ff068c85d41a780920accaa695b2830b010c03e406581e2518c14d89eb03fe069c0c281ed0e1e0e7c37f85d5013e120c11282cb0e2601242ec88f30ac612f403083bd0b7a0f541e18443080611b443281e7097a045499280f10e324d4c0328a9d0c962a2c0b7888b1e8d2a7654e8efd1dea3bfc782860b039e0bbc2568aa4953b07340b781fb1ede3ddc79c95870ee52a2e77b888b85d64dda38cc0e105f20bd4bd385ef0cbd0b2e0f6870f073e5b9a0c2d463053627ac0ff81ed0e1e069c1de85bd030a0aac1ce90c90e321c4c16583d48ef707ec3bc87a28e3303c402480a50e721de40fd81c90396522c8374185a8c627ac0ff8563030a1c643894563aab605e40b690a0830b1dec0ff89eb0e1e07b414d85d50bb2069ca3185bd030a0ef4024888b056212f403097eb07860e6c0a395dd006a41bcbf681cb0ac63d020c2c5bd077a03c4a3181a7053607b438785d913d607fc3bd804911160ac40c28061011e11b45458069039a05b40b781fb1e8e3d643b983cb04fe193479c82ef20252a2e4328ef71df60e3c0a380352fd921961de807f10ca1cb2445c0f1014a1ce4432c779039e07ea3bdc1ff13d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1aaa448c6dd097a5c8c2dc48878786198438286b30d524b9434186ef0dee1af436e889b29b630cc90585b903ce15f4b5182852be1215e70985871be92146674858b16d11f3622d91b8892f092caf843c3847a27741e1980113110f0e4ee924b12560ecc4ae43c18a025a62169c273052904ee04e809b2771028616980a1004f009c04b8033003e00c4a8e9017120204ec45540a185a60f04050951d14861f32050c0a1078654744e243c38b0626f2050c3c106860b4c0508033005e007c31b863d078604d4a8e8147092e6014428858312d61dbc504485192c61dbc4f044978a0214548af84108787025c0198099037e25a445b88b310ae177cb83855f0476473445095492a2222aa1e0c34305a602841e0863f092e221c04b8099112222bc42883c29123025c04c8faf2a3a22444de85831389224620493ea8787025c017801f0132051c1e188ae910f547445c449781420f04319863f0c720d0c169802f092e221c4e78a590aae284428086e1085e250cbbe449781ba033c04b802f003e0264a8e8497028e3ebca8586fb0f9a600c2ec855709e2102483494071429125ea3589a5138221ca1e0d51d11850b4e466951d12020b4ca8e81ed014203640678891041e125c09a8869074a230c31c863f119e0f044d0946b1315233e09a88e128d6233a1e0c3090781230e518858313f1125e169951d092e22e645c8583014228c431c8a28917302844fc863913dd125e05082d3112254740f680db019e026c04c88b9092e160c4c889f90c6627d42ef9615065a13f418495cd0f9615ac3d590cf204a0d2a24bc0a101b6033c04b89991462279431f8633138a28b42ef9615065a2374184849b092e10247f748b99172033c44882d32a3a028406d809d11d62664518863f0c66271451685df08125854a03832d11de282418488c291d722e4067889105a6028406d809d0b0626444fc863f0c6626f44fa85df2c2a102419684fd280e0c244f088c38aae460a45cd51d30052246ad2801f005e233441d820b028e0b4ca8e809d012e02644618891146227e445c813710c640a48298f870ada125482c91e920a9230e41d820b2a3a23ac050483baa3a1f32169d51d05a61f363e689e90b0227923e6c5830b0e289a169d51d03da028406c80cf12b6083c1698303118606e4a8683c187821f3441d894e9187026406c80cf12b6083c00f88cd2b4a0b4c20a88c3270204d4181951d03da24044ba8583132252544b14901920e160c48048c3812e026c9ea4415803e00c446142d381b2033c4ad820f2b4a233400f803105a6097c1d28a6885a7256cad288cd2a3a026c04b82d3013a23bc4ba858313de2404120841492eb26644b583ab147525ce362851692b73f2c0c18661064e007c46695a500623f2c12f80cf266a022c1c48296929f600c4d2894f0b0647444f0494fa3a22822466c0d9019e233410788e58746050c43448cda0460e6c52880d9019e23340a18210919b408c46690fb0416547433080a111ca23ae31c8a290b0a22ca472ca310b0a22e2470c0a111ca18e447048cd8e1e25d2050c8cd0142288a461c31f04bd028605080dd01b60274019809b11861104b3688eb26b1230e46680a11186409c06e80332412249637d96e29187037401980a1118610e436d88cd01b200bca8e85012e4e3d34492815c927b025c04d86f90df60b6a492c3872401230e81388c30db65ce2461c6db119a00bc00f951d26da1be437d86f5127a5b8c0a3851728d6146c360862304fe025c04d803105b257b4461838d2a2a24944ad493d8db6037406d809d01361bbc9b486f927a524ce15882af2081233605080dd006623349ad9757088123364ff8877aa3a601a42ec6652069028642e8877119a288c43b885d119a569443b8a6f014201dc531862d0c62291453c48cd81ba036c04e809b119923ae37c868f0cb5217642e9023126621748118877014201dc49e88eb136524f643b885d014201dc1de88eb0752253a475c0db006209dc067839105260a54128832d0e0a23aa43bc85d127a0e4443b4955813a026c9fd49298d7e1b0c310485d814201dc06e80db125225cc4aa89b314fe26e4371827310ba1894193864a937302844948a7f12e625544d9838900ee007c0188a75064e26e414b4a75925229bc53a8a7894ff25cc050892912aa26cc1c48077012e0c6c7e59039052a29e453182730c5a29ba4aac92912a9191601f86451516208c3984a758c5a5694531485d803e00c437182732a762172534c09701365462522d75d13b525ce494951692ab26041d58a84925325cc4aa8973148a24a24dcd5a504bd255649289550752261a492c3ab075e2492494c9291372256a36bc4fb0dad291692588be946b05dcbeb4a1d8db64eea502c60f1ed90286ad280a0925f183c8b48ff88597560c16548ef89fa160c46e457f8afe23bc76782ad1da523be15782b11e5122fe431892e8143028445f88ef129e2814145892f13660ea44c04a0591de253c04b809b143a0b4c4c08289125e281250ec94f1302060c502c3a9136526b635f95f291df23bc44d9246934f0ab47c2497b9efe17d47c448ef913625ea461c987147628144779525118525ee06d80dd013a026c37a86ef05061be4325865a917f22fc4b9d66901ba036c04e809b2172252637c9512917f298c45f8a790c5a29bc371894384e6) (q (ReplayFast.packedGroup 6 0x3e2c7c48f8f0c0e16d26a1cec705e641c47be81df03c63dec7c984b7219e010c7bf82791a8603e47c250cf83c63e4c25b82f300d2072494580f9218f421c7c25071a10e431c7ca8ec701ee072407380e51f0a0b941df8f6f06c64a843c387a5286a4a6c18782ab0d2247643478f830c3a0e5c7c58c3d1ef641c40f38f929edf3b1c1df82e501ee2ff47bf80431ede0ab47c191d723923e2c3038653287a3e32863cec701ee421c7c2869510861e845fe872b25e63dfa843c27f1f0d41c607b81c908ae14a4259874305ca09e47c250618d2a0c3a6a1c0910392350c9784c0d8a463e422cac2f10946131c25d84c10cfa3e4c7c78f8d08d203ec606859509b9414e07d8a009def187476dc4c90881350e0218fea95d704449a649a7894a0f7c24348139f120f74409479f85022c947c24721848a1a261418f86848b09147c843d78d321a22122caeb1f020284085806f20c23e2422f82451f1e12fc3908f8b07ba0f5c7c182fd267e4d347c98f7909660d9c6a143d79f021c847c5860f15d609147c790611f12117c050810b00de1e7c07289a7251e3de43c687e72bce14742908163185a3e4c1b18f7b27f20ef41eb49a786ce4cac3c687e70a4a579a390c2451f1e11c4390479f853212fc3cf9824848b41845758f810142042c0378ef71f1613248298f83048a03ac3cfd34d03be505a122caeb1f020be47c281010d32334411082e91f123dfc4bd804f055a3b6c3cf82448e433e0457590531f060884830810b299e022c7bf897b004a00f4a428607251e1e143908f87048a0a2c4d34aeb95d641867c880570216022c8f2846f1f1e3bdc7c54aeb9f023e547c490611f22117c6688aeaa0c31a547844aeb9efe25ec57550598886118c21d83e31f11414e264810b00de026c17e80eb269a0bbc0f181df1ef23e4c1b394ab20a61d7493595a11fa1414e9b18f9084d30764034836720a64ab495e92c3002a09a2829c00f00225542828c2df05ee3e04110836704d21d6c95d50418d2e4c3a81cc12b2f7d40de25284a709523e347c58f9313de2fd2814c16d204b05747bc4f298a3a14a479450178a763e4a80ac4a9260d3fe622180ed1f1e52ec0878f7d1d8e3e447f7c17925e93fae7c3827b1efd3f466688f7e9f5f005c00c81510eb609927cfc7e30fca484493581511f3700541324f718ff21fd43ac97dc9edb01bc08680ea9ed7066c0c94f65839e0b944124f6381260bac9564f4b85c60ba47c293291f053d26a0791e09e870fac8f04f3fa65a529a798cf8706de3de2797c1e902bd3cae021943c9e5305947bc4f2789563e5278dc5251f213c5607d807e9def02840858eed00de129c0368f15002600641f08f8d1e363bdc2628f270c1e3e0417f80eb0392078c7c985c12b1e3c22793c10b1dda01bc25384210a3a14942908f791f260784616912120423dec17f8f8503aa3e0408095349e2b3c5478dcf95164a3c2278ac10b1dda129c77b841d0836183c28e85250a423e047bc8f9305fe078426591209def02840858eed00de129c3f292ab24d61fe478a8f031f0a3bdc77f4f15a5561fe477684a709963e4c2e08eff1e133e14781c28b1f0d3bfe080869909b93bde2e08f9303c603ac16f82fd05fe3e0c7c082211ddf183c1324eed889a3e4276dc2ad06193b561b78f869027182c7c4897b0892527c40986409da714847c84ed1ae523e2a767c1df1ef93b26035874924d21fcc00c84889b83024cabd4d6f8c2212d495592c3083a00645094d4182020bc42288a9c919f183460988ce99a30a247c34ccf839e3df2609c00300223faa606c095094a1cfa605cf7929824c725ffd3c904c92c9634b82e70202113c253942b0fd21fd45924b699f0a0b9c0808451153a3e045b48bfd84f63e1a5b4cf8508a21a5c25381011efe010c03f87310ffe2c96503858709b92b4e2298f90953f3b1c53fc4551f2129d653a8f7d26ba29e609481d51ef529d60e597e31ef529be5098f8a94d34a6c3bdc3bf039e1dea52cc2c92ee129161d280ad038d28ee51d8f6108a246ba51dc44508963dca518c5851c6928b6b0d8dda9447288c5138a290c5e5c62514ca9f1b220ea46974a279a5237741d48d8a94475e6c504862f142b285467083b31a8128561d78a118756333a504ca9f075e0eac66849f593ea2ffc60683b3184127d65fe8c0b0752304a4f7c5330a7208c24f4c101257127964578b2515ed2786acd8296938b0ebc56a48af915e2b4a4e0d10f1e3605c483d49bd965a2ccc3178b2e93735e6cb8c49a199be0ecc69f499982e205dc0bc9014932303dc95f498b93160ac41568f9e93173e6c1579086931314fc3634975874e1bfa4b5d7b528e125a60ad90b483ff25a40ff903692d30efc0ff905092c7258c83084991f1d258e24e84931f19256e2209399129f0fb428a494381f654a43444907964e160c5864901839a14940a948ef894e171c22684dc91d703bca8748e18fee23763f584868d13124c34448cf85e21cfa20ac41505b5233607d846709ba4c1403e48c3a5aa136a45cc681233522de3f0957d1167005c20d48afafee2b1a455c3ab075e333244dc10f305522461d797c4910f35bc68583a91b810f0e33087050dde1bfc443889111360f0c38286bb1142512c2d386db0dbe1af4330851523c6195c32e86a3239214548f292350521228633097f10d0a) (ReplayFast.packedGroup 6 0xbd411484c11efe3db40758ec702223df4132816d25061c9c97949e985e212ac2cb821b24d125ee25584b509623e3c7c58f8d013a20b2414c6070c3a20a47c5496389560bcc95643738fce3e242cb81a10c823e2c25388ef132e54c434b8f790a3a14847ca8f930c9e057cb778f87067e04b41b946418886171c29c8f9309523bfa29cc3eb098201d422185c7099a068423e8eff09563e5432791f70c82194c32493eb0ade3dfc7c185391db61a3404480ea8a73015434c80750a724394c16822d0d8e52dc19d825f1f020aac11089e89043165c2668f8d12c6129426c464183da190466793468c8308ec221846f1f1225ec34c85c70b2e13341df88430f421e8c3d388210ef21ffc32095a709be181c7bc939b12c54d1e7638179077e020a98ec4c903420be40508f6ca61f0be496452dd81ee4ae60bc807ca3371e3494187e70e4e10740048080a24355f420d4835906a0f8ca904f658956073403485970b8e1a4c2328f7109b92a961b395e31df120d6263837f934a10e2185d26b24390ba639091211ef906861748ec70342110c1bf8f8f01a6022c02b845b1f110ba60d0837f1f1e09162338f9083430dfc7c78597034212a47c982451eca3b1a122cf9106163e041bf8f8f034212a47c981e91ef20d9c0f18f7d03ce52ac2cb85c702de4ae496b41a186fe3e3c2cb82e9106a3b1c55282451efa0c2c7c0806b03920bbc3a2877923363de40f48f930b8a4ae40d081fca5730efc78441a183d206847c9519b86163e041bf8f8f0b2e2a940e482ef268d44860b78f90954b0dfc7c7859706163e0404880c31ef607940f38f791f2630341344835848a3df41bf8f8f0b2e0c2c7c088350122000c0078f7b03ca3de40b695e9284d20d61bf8f8f0b2e0ba41858f81039220d2122c37f1f1e165c174830b1f02072412281df1d8e3dec048883585de1cfa2cbc0fb01fe165a174c607106a3e2c1bf8f8f06163e045528ec70e423df4890846f1f123e4430685c71f2a273441a8f8b06163e0403581c923362fd428e82e90e8a20248fb85690b5e166c7c942e986160ba47c0519b86fe3e3c7c6896307be238647084d8a24320d47c580e701a610ec838c02501152a96552830b1e070bbc7c04aa59f22448498e8003261d2736049809520e23e0a41ac9cd1069240622293cc906b0dfc7c788351ef207847be81e91f2617147c885d31202113457d49cd86fe3e3c25388351ef207947bd809103920c2c7c0806b03c23df407f82ef255a4aac0f48f9301ce039422190150d223e44290842129d2181c3478f94920320d47bc81e91f260dfc7c784a7034120d67c8837f1f1e129c1858f810a4a24047be824503be3b1c7bd80fb10692406292837f1f1e11342e3816f1202202e3af880b0ac124060b7830b1f020d9c480437f939a3e141bf8f031d8d27361bf8ec70e423df41858f8103920b8c07e89cd088611c42398f911f163e2430783dd154a4ae4259878d1f261f9c0f4841f0a4a3de24e6d71106fe3b1c3908f7d01fa0c2c7c082e300d60724069869119a23dfc8cd821d23ca022c4bd9705004a273490487a10f3a4b0c41282652572181c8f38f8aa413210c7be519ba3363e442298f8b134a575a8cdcf8908be3e421bfc30b1f020dfc07b8f7d03c2077c7bc8f7b06ce44848cd92dd0eba4844003926b0e5a48243038ef8a57f1a8c27a437f86fe0c2c7c081c9257e3e2c307845705de2a92994d27325e94afe89092bf1f1a02541bf8f91263b0c2c7c08f651f2611ac97a872b29c54afe1858f8106fe072495f844308da3e2402293071f2a4c3c174c2e92637194c7c1530fa2420c2c7c0806b03924a2c0488f7b03ca302a983c2f1119d4b562f386530c454afe4d2920c86ff039c06980bf257e3e547b28f93096612bc7c58f8d06fe110ca3e868109e10dfe95f8f95017e0dfc393912125e93d961858f8103923d9295fc0bf01960c2c7c081c9096e3e4c0f48c0aa573032c1858f810c1e12cc1338f9303d24aa61b38f78a0e3194c7c6437fa58a02fc1858f8103920dfc7c98f6583d2078c7bc95ef1ef90dfe05f80cb06163e040e484af1f1a302c0f28f7b0ca63e0c110837e9d9f5304763430ba19e4484863830b1a8703f407c85979efa1c84763430ba57207247c3828304f63b1c7bf806725523d943978f930f4a0b94a728f8d06163de40f08f7d077e50ec8308f830ca63e52185cf8705060b9476392a90e5e1e947b28f930e56019c767827b1efe4ae43b387551a8641c47ca8f7d03be165ca55830b22ae0ab47c591d71f05165e0e481e103be466c7bc8f7b29560eb41d481510122062c2cb92aca5731c9c95490cea0c30b9c83052a9a18e03e4942d2f5241711ac7c84ecf97fa3b3a904c07b010203ec23184571f1e3e242da8f8a9d9f3dfc76790c6a33707840ef8f79250a3dea767c6891d8e010c1b180f91f0e0dbc7bc931b20e23b3c7bd51838ebe1f9c2104f6583d2078c7bc90711ef906867c891211d8e07243908f7d02de170c7bc8f8703ca0a0c1458f7b1f023e14048806b077e03f47b28773034207ea8b4c8090fc544867c894c102f207847be50fb8a521082867c6891d8d350e3448ec71a8602447bd81df1efa05b48384d439d8e0bcc0e48d4302da3e1c7be827f04f6078c7c28f7f1f2603e434a8043096e1c0493e8a01102a115c23184690cfa))) (q (ReplayFast.packedGroup 6 0x6043b5818b0ad2262441e94169313131c2608f930ada3e3241ec0931e0604b47bc81d900d2060441e8745242253d440a8037006a26247ca8a6f0c0e4efa537c12d1ef207640348f03255a1cac01b843b08863e1c141827b1d8e47047bf498985fe18743c8483d825a00dc01a84a3107a52dc30e833f2f96110241ecf9509624d8a3b5c12d1ef2076404980691e061dac3b6872b0eb21d1438d8f81107a0bfc7ca84ab1f1e128c0968037134a478421c8ec708862226a6092f4907b128c0968f79023200dc014802f006a068407587910c3a3e542558f8f29763fe49098f7d08722224763479184ee11041b1851d25751c6e3b592c3044212261b38262825b3c0c08c8037025204ac0968f7b0122122453c871b1f2a0be417e82ff1f0a3e0c7c08d43072e01ac79587911f163b4c7c989891f1a4c3425792808f23122438d8f9505fe3e043c882fd1f0608847818eee8f23122438d8f9505fe3e040948f7b05fa3e0c1cb82211e06504a38dc4890e363e1417a82f71f063e043c88785107a181c947483d8f221e14244871b1f0a0bdc7c082f51f06088453784890e363e1417b8f8102523dec17a8f83072e04ac0748037088248cc7c987010c1a36423c8c1291ef6122438d8f8505ea3e0c1cb82f71f02088478194088e373d0c7c5871b1f021e44763806702523dec24482fb1f06350c53c80e901aa02447818119006e0684138933908761d1c956927f08861e94395819b1f224bd441e8179077a35ba7a1c71b1f021e44763806702523dec24482fb1f06350c53c80d501223c0c08c81a1096a1d1c93f87a5033620f41de83bf1adf083c7be483d9a8641823c8c1291ef6122438d8f8105f63e0c1cb87211efa0efc6a1879104fa3dfa38dcd4314f204a47bd80910e363e4c25b883d1d8e18346a18d6e9d93350c3088d6faaf23f4241eca7924164c1a38dcf0303421c6c25584b509624ce47c78f8b1f1a181c29d89651e863e2476394330e4e4a0c133836302c51c6e0358d4314f204a47bd80911e061d1c3d2871b1d8e1c843d1cf7d0e7f1a54421471b94f201ac0948f7b01223c0c956848901d200dc38d8f8b14fe35ba38dc53b088210e430384430e7d19fe7768a9d1d8d122638d8f8100d604a47bd80911e06075433f88d30912128c26484cb098a1d247c58f931f1a1fcc2b6883c891319fc46981291ef6075438d8f81012204b40958f030342122430386131f1645a47c187a30ca63e4c7c684b30ada3b228b4cf0304424a8a3d1c6510ca61b1c2be939a891300bc01481a101d619fc46981291ef61c6c7c0812d025600dc8b4848926de3e32244c0370cfe1e8c7698f8b11a604a47bd80911e06075438d8f8100d604ac096802f0052068407591690e921fcc1f0806b034212242b4939b0d8e1944930539b8a7a16ea3d1c67f11a604a47bd80911e06075438d8f8100d600dc095812d005e00a40d080eb22d21d243f987a30eda04647c9939b1f1a15b498683971f061944363848907c23e2c29f8edaa7373dec9b7c06b0ca649869308f82a2d345a47c984b3095e3e2c7c689899db6193c4c4516983423b4c7c584a71f1e45a42568f8ca2d31a3c275864f0d8e14f42dc4ed38a763b6a3d1c67f11a604a47bd81d50e363e040358091025a04ac7818037005200bc0d0872d0e8a128c07591691f261e8c25384a51f163e3429d861317e91e8e01b812b025a19fc39681291ef607540488f030e363e0403588d30e8a00bc01481a1094603ac8b48f930f461e247c794bb26823df47c283bf061e1a447698f8b095a3e3498dc68f0c0e4a3c98d5169895212cc7c58ed38c263fe4a4248d3805200bc0d080ed0b2e03ac25f8f8e8cff04a47bd871b1f0200a401781a11f2a19fc076859701d63e3c25d84bd09723e2c7c98f8d0ada3b4ca7591690b4119fe7ca81291ef6075438d8f8100d602447818f2b26721d149568809255619fc28e936f1f1618444698422a6df14740948f7b0a763e4c2d085690ada4d8e8fb8f8c8cff04a47bd80911e06075438d8f8100d64ce43a3881526c63e4c30687011e0619fa9b1d339006e4ffc7c596ef0e363e0430881291ef6024478181d527ed4ce60958129096e12d42588f931f163e349198bf49e57068479586e10dc6058a795c12d02564ce238dced5025a04ac01a82770e363e2c30bc6170c3e1b1a38dc12d025600d413b86151f2a181c0948f7b1e06104c9b186891d8e4dbc38d81d71f26130c25e8f8d1f1e3cac5b4536f896a165c7c784b9097a3e347c983e10ada115ca77841c8e3718543448ec71f2a12d430380910e354d8e096812b006a09dc30a8f95005200bc0d080eb26c63b1c3cf810f1f1d4d8e0178029034203ac076812d025600d413b86151f2a12d430381291ef6024478193630e3729fc38d5363805e00a40d080eb03ae072c7c98f7d2976536c5b453479f1e52ec0878f7d1d8e05b422b92f49e073c0c84382e51f093cae7c5827704f2181cb5e8f7f1e563b1a9a1c037006a52dc30e864f067e5eec76d5213805200bc0879342a2cf0554909897c8c2b1854bfd4f4b85e23e540d084bf1e951f260e890148b2b183417882650f1a1ffc3e4859493d317ac3368039006a06844f48f7902ca459c21b86e1085e08c4b7a49e98c0e27a41368f8093d307642cb821b006200ac0d082f113d2024c04a8f831f1a) (q (ReplayFast.packedGroup 6 0x76c1748f8b0a523c0c0c586111f2a27340968f791e06076c1748f8b0a520ede08c94c10fc1062ea2488d7084504ce0c583b71f2a04cc7c0812d1ef2074c04882e91f163c0c08c8029005e068417c88d30d1203ac7b68111022a3b1c7be8f8f02da129c1b392908d130edc7ca812d1ef2074c04882e91f1601a478184a3098a132c25f87491f1a3e4c7c787e707c214a4776841a831704b47bc81331f020d9c7c2818b1a8604cc7c0868905d23e2c0968f79005200bc0d084a3094e03ac7c7810f29763b1c89e8f7c8317350c1db8f9502663e04096818128a23de40e982e91f163c0c08c81a101d20bf47c18367072e1c6c344818b096615a47c98f3b0b750ede0998f81025a3de43b58f851a860d9c1db476b8ed60ba47c581331f0218440968f7905ea3e0c78d90508ed70ba47c581331f0218440968f790ed61e1e1b383728ed70ba47c584b502663e04308812d1ef2074c04880691e061d1c3a4926b0fce0edc3b58f851d92284c7638019000e108c0a6928a8ed704b47bc81331f023e1c1748f8b096a074c781809100d21d1c9358611050a54bc7bf43b785d23e2c25a812d1ef2074c781809102663e04308927486e70ba47c5812d1ef20464014802f034203b42cb80eb1f1e12f425c8f9310623e32099c2e91f1604b47bc8119005200bc01a81a106e604cc07685971a863e3c7c282f7264a4c3c9a0827709723e547c983631f1a182c418413383020dcc099812d1ef2074c04882e91f163c0c1db8f951f0e0a0c763860b26050ede048812d1ef2074c781818106e604cc1748f8b023200d417f827706c60eda099c2e91f1604b4014802f006a068425184b509663e547c982ff04ee03ac19f81330a221434baa468985d23e2c0968f790122074c08c8f03076f3c6c95e437383020ba47c5812d1ef200a401781a106e60bfc46983b70946129c0758f8f29764d1c08a810f1efa1c9c7c28ec70eaa4b840b683631edd0ede09682e903020dcc17f88d30c0e04b47bc81d301220ba47c58f031f0e0a0c9818ec686e7514449486210d8204ca174c12d1ef201a4781837305d2181c1db876b1f0218747ca86891ef602440e987870e8e1e9440a90871f0a1a5483083af0cf91e1e174876b1f0209c4014802f034203b42cb80eb09763e3a344c12f0262185a1dbc3b71d8e0dcc0968f7906ce105e3448f80876f04b4a6083b7017e4a121dbc373025a3de41db8f8f094a3e343c38820876f00dc2518119019204b47bc87270eaa054428e843906e606847c885231f26149c7c283b709ce105a1dbc72f0f4a02fc25182e906e600a40d0876b1f0218744c68f951f0641841d483b68ed70dcc09692a88a4f04b47bc802f03422622174c12d1ef2046401b876b088210ec28e82e91f1e11c476394c10a4e032405f815124e625ea293c2e91f1e1dac1b9812d1ef200bc0d085271f0a262608a932510430d9c7c04527806e1dac21d82e91f1e11c4763812d1ef2350c0ec852685d304b47bc81d9006e1dac220812d05d23b1ca6085970876110c28e8f7902321906994815085d300dc3b584411f2210ec221851d025a3de47818119005e1c8423782e91efa3e240e685c71eca05447ca875f263a1ffc7c286411041149e01b876b0876110c220851d025a3de47818119131205443f092110006149a4c4c12d298120f678191c91f06024c500476b825a3de478181190946131c26084bb1f263e347c781db012a165c3b587e10f8b1f147bc476b825a3de42638c0d1f250dce0968f791e0604641b984a3098e130425d8f931f1a3e3c0ed80950b2e303495e4373806e0dfc0968443107a484439683731d8e26247c0876b1f0a530453ccd4325e925ee23694c125de3e223c3c4ab26863e523b5c02f03421dac17b882d12f61e1c7c7498986e63b1c41e92110e5a1d7493584431e0629bc4c48f85017e1daa1b9c83d0ebe1ffc221802f0e4211c42378f7d1f1e3e247c885c710420dcc7c2876b263a3c9a4c4c4431e06262403f4a6f903226260038262907b04b47bc811903b2053c3e2c2e91d9d1dae0968f7900d23c0c08c80370ed60be417b82f51f2a3e047c181d9012620f495685971f1e1f14306921d24d611c43ae8ec72982509a3e2c4390876147430391630eb71d6c90e476b825a3de47818119005200bc0d080eb105a3db407681111f1e3b1c7be816d039a053c948921100061cb4122807c876f0edc7c2876b0f87421c7c04787894a3e549a18f8c8ed704b47bc81d9012601a478183671312128c26384c90e8a3e4c7ca87c5259d0ede0968f7903b2024c0348f03023200dc3b58f7b14f23e345378f8106ce1e1c41e87c3255a0edca1a84a5095e0ef47be8f8f1f2608540c791e88f0f128c26384c929ea3e4c3c38f9494df1dac7bd8131025e04b47bc81d900d200d430b8a6f01d2128c26384c904ee53d47c98f9506c61e1e3c392ce94df1dac7bd812f0262185c53c8f8d012600dc01a8441087629bc28e8443096235bc7ca8363296d29e63b58f7b026204bc01b8035098229e47c08617088210ec28e84431ade0d8ca5b8f871f2a09ec7bf8695283935be0968f791e0604648b187570eba484495887870e5a50d47be87211d8e4bfc1504a79898226260968f7903b23c0c08c803704420d9c41e8793054120f63ac92c302aa4e5490e476b825a3de40ec82990232) (ReplayFast.packedGroup 6 0x2fc29382e921f601cc3078f808a4f115c3f187e724221cc48ab800501010eee7638d431f0a02fc09681a105f20bdc17a8f951f023e0c306928f0f1a1f9c1dd8f8b08ae53a48cd851d02be53021ddcec71a863e1417b8f8105f23e5430682f51f064a3c3c488090a4e0dce09681a102be057428e853b06c63e4c38085a1077615a41b945279ef253046a18f8505ee3e041b382f91f2a183417a8f83251e4a0c39387892422165c7c780bb154a053c28e80050102110c23195d71f110ba60d080ed0b2e3e3c0508d431f0a4c3c7ca882d01d63e2c25c82e907c23e32225c0672392566c7c18f7f01260bac021928a8847199416e4373a4ae3dea174c457293d099e050846d1f123b1c03a812d03423e047a582e91f1a099c7ca814b1f0a50cc393928306e63df47898f8326560d8c1b3935d1ef10dce6a18067025a06840e7837318160edea0a8f9286e70744a72426785d23e3403a8f811e963b1c2368f890142110c25d84cd034212c413380eb01da52ec667930684cf3e0430684b107be3b1c02283731f060bd47c28d4328664c1c39381d925063de4133836314e90dce0d08221251e1e1494192b10fd61c9c150961101020e5c2b494c103323dea174c0751f023d2c763846d1f1201147c88443025a06841748f950c1a0dcc06a83b71f0a0bd418b8f83251e1e2494188090e4e4b7403f80811efa02ec05f94c127f2057c10b8f930a3a16f4380859e876f3e043068ec71a8650cc34a87270e5e4a0c3f487a504ce41841d7867686e711b47c480450142110c25d8075099a0684075882d01da52ec7c2807f1efa1a54b4a872e85d30fac03a80a108da3e2476384bb0342052c7c294330e4e4a0c17480eb09d24c6a174cec708da3e240d080a100ea052c7c294330e4e4a0c3958d4305fa3e0c049928f2656181c1b38f791da63e4ca7181559d8e02fc2368f89008a110c03f87272506032406580a1025a068425b8f9502aa2ff47c082e905fa3e0c605932b06170d8c0ae42e98342028403a84b71f2a052c7c280bf08da3e24022844300fe1cb43bc80c91f2260947be8179057b170c1df81fc82ab01d40a584bb05220bfc30e80eb09d21a3a0a5c115261d04c67be8ec702da04c405f80c900e604ceac98f80826302840d0813105f24d02098cf7d1d8e3e14098816d017e032425181a1227a3e041df814b06c604cc2de944b25ae07f47c8868f000a1ddc30e872b1f16115c96e414b9d8e05b47b741338946068415e413185fe44f47c0412d806e0ba47c581331ef604b425184b3095a0edc7c9412d82663dec0968f791e060464014802f03420dcc7c9878702aa0c2c7ca89cd099603ac0988f8f29764d4c0878f7d1f0a3b1c0b68ee8826305541b98f9308461e1c0988f8105d23e2c0968f791e06052c7be81cd0317183c0c5414b82aa0c2c7ca89cd06e63e4c211878702623e041748f8b025a3de40348f03005200bc39090211dda3b1c7c2931f08961f943f3926b0e6229bc0a592f488970ba47c58eed06163e541b98f930f0e132c0998f7b006e25f41dbc6891f190c2e0aa83731f2600a40998f7b06163e149a98f8f05d23e2c0988f810c22108c3c3812d1ef23c0c0c581cd1efa1c8433f430b85d23e2c0988f810c220dcc7c9815508461e1c0968f791e0600a4017818b039a3df4390933f1d8e35047c741558f0e04c47c082e91f1604b47bc8f0302aa0edc7ca861104d10556074878702623e041748f8b025a3de408c80bb0b2e350c7c78f850a4e0be417a81551f2a3e0c3ae861106150ede3c381311f0204b47bc8f0302320bf47c181d906ce4cca098c3731f2604c417d8f8301263c0c17b8f851a8604b47bc806903b21d243f9844b255a1d64074811903420edc7be932f0fc220aca9f82831d8d112e0998f7b05d23e2c2b485732c1e3e321dbc12d1ef20ba47c58f1b0e423b1c09882f71f0a350c0968f7903b20bec7c180931e060eda098c3731f2604cc7bd8131025e04b47bc8f03023200d4211878708963e5430a89cd04ee0d8c0ec92bc8897112c3b58ec705d23e2c8438b688f0f0ba47c5812d1e363de23b5c2e90f3e3e2a3adc4c30d1315cc248444b86e63e4c21182e91f1604b47bc8029005e06847c7933f097a3df407581cd021e3b1c0b68f1b06e63e4c0998f7b05d23e2c0968f791e0604643f08743012a112c7c68f890ae6478a211c029005e0684076859701d612f47c743738d123e041748f8b005200bc0d0876b084603b42cb8d431f1e3e1498782f71f2a182c1b944238eb60ba47c58119025a3de43b589050ebe1f9c3ac86891f02076c29481331ef604bc0348f03006a4af47b180131f06108c17d8607139a09dc7ca94710e0228823adc76b05d23e2c08c812d1ef224143af87e70d123e040ed85291e0609fc3ad8f850836350c00992bc8ed71a247c0812d1ef2076c1748f8b0a523c0c1b190871f0a3e1c6a1828304f61d6c7638f7f008601fc398883d14021f9c30391788eb70a0c54f46898d123e141748f8b0ed63e54308875b025a3de43c388208eb70ba47c5812d1ef2046417a8f8306ce1d6c482482185d23e2c3b58f950c2204b47bc81db0a523c0c0c5476b8d123e140968f7903b60ba47c585291e06046417c88d3139a4c62344c12d1ef2076c1748f8b0a521a2476387212b7e3df238dc61103151a266a1812d1ef2)))) (q (q (ReplayFast.packedGroup 6 0x172c2dc41659f2a0dcc0038f8b043a0bec7c082e300d63b1c6a1816517ea51f42218527119e14ec0ee8f9282cb0bec0d080071f1601d494c821d06060c047c082e300d63b1c6a1812d0c0e09a4217852702ca1b8c96a426985f6001c7c5821d1f2a0dcc7c082e300d63b1c6a1920d0a3a09a47bc853b1f223e4c0ee846b119d0db609681a102ba0db47c34373843a0bec7c082e300d63b1c6a18527000e3e2c03a806b1d8e087417d8f81025a06840ae815f06c614dc29d8f911f2612a425b84af1f1e3e547c680a107d64a6423582fd1f064cac9418727103250cc01e8f892f6a5a2c2da4007825a06841dd80c9000e0dcc28e815e87770bec7c0860f043a0b8c0358ec71a8629fc38a4373800e01c41dd84ad06e63e321ddc21d05f63e041718d4303150dce1b98f8f00d63b1c0d0929914fe087417d8f8105c601ac7638d43153a3e5417e860f1f064a3c3c692830fce1c9c20f80091031001e10e82fb1f0201ac7638f79000e181c22b8f1b06ce3be43c4928324221c9c8b180051031001e7bc821d05f63e04171806b1d8e350c03383bb1f2a184425a871b073249a493a8825000e0534adc43bb843a0bec7c082e300d63b1c6a1860f08ae212c7c686531f064a3c941872711110dce10e82fb1f020b8c0358ec71a86114425397e685f70dcc17d8f8305fe3e5410e8d430d2a2ff4a0e8f7e86e701cc0d083731f1e4a647c6841707763e2a20bc3731f1e01cc0d084bb082d0eee1b98f8f00e606841dd8f93097a105e05080ea87770dcc7c78073043a01ac76381a1014203ac25f8f950c160b9c0ee884a86e701cc10e830300d63b1c0d080a108d203ac1b9867f1f162c947ca86890996131413b8f931f1a0d8c0ee8f310a52459c4be80050fce1cc4178437380d63b1c10e8d43025a06841dd8f8b0c3a131c26084371f2a3e4c7c6827304da05941b9867687770874592868b1f290dce0ed8f78843b08747c242f188a23c52174d0291ef908763e1821d01420684306860f1f2a3e2c16bc2f905ad087610e806b1d8e01cc7c08071083a0bbc293421d882e3e54050806b1d8e068417883731f02189410e929501d63e0c1dd928f0f124a0c404872705d201ac9058ec686e70bc420b8f95014201ac763812d03424c942198f8b04e609e47bf837302ba1072219c4a305ee028409681a1105a131c2198f8f1f2614e401e920f04ea27a229cc06b1d8e0bdc05081a1105a3e3c23486930b2e3c5439887ff09ba17047c842f185e21f0a1b9c06b1d8e115c02184a3025a0684a1e807f1f1a1c9c26187dd1f26108487d8f311e510bc620b8f95014201ac76381a105e2087494a80eb1f060eec94787892506202439383731f1612d429c437380d63b1c82c806b1d8e0ba697a83732981087617880a100d63b1c0d080e909460ba429c8f8b105a3e3c349859504423e0ca6a821d1efd14e622b871485d301ac763812d0342107417487e524d64f0c0ae4417814201ac76381a102960be47c780eb0b2e128c26484c509963e2c7c68f9326220254955943d00863dfc13c94e31f010ede80b8f7880d73c2466885391f2a0284037806b1f1e043c0d083b7097603ac7bf84170d2a0b7c3908f7d0c1a087413292c30f42210a29cc0a100de01ac7c7810f03420edc25d80eb1a860c0c3908f7d05fa0efc6688c3c876f01ac7c7810f01421c847be806f03423e2c1db85391f2a12fc07582ff05fa3e047c1928f25861e84a1d8fd08a733e2c0358f8f0d2a33448f28812876f043c050806f0342183c3058f811f2a0bfc964406b882e1a643908f7d025a06840358f790f0a14e47c587910f4e1ffc7c88465108a0eda3c8c721241114e617184a7089e183c77f87f925564b0c9e2406b85c6350c3908f7d039a01ac7c584a7089e3baa035c7851f221e443908f7d039a0b8c03586991a86028423290151f2620d4237879f094a3e3429c96950ff91e7e171806b23f51e463908f7d039a0b8c0358d43012a03140088f8d07d613047c8846502de3bfc3fc8f71258614749c982648ed7129c0e6816f089a14943b58013116d1dae0b7844d0ed51e1e26282f91ed91e163908f7d0b8e3e423b5c1cd0a4a44823aec4a7088a4e22344cf95098a3e342658f93012a01b42cb84a3044e08bc7bf8f8305c207743a38795294119fe7c286991a8619fc113822f1efe50747c1467f89823e342638f9309923e546a1812d03ba433c33bc46900ce025417384a320822804a62803d07c6483a225d0871f22119c263807300ce06847c28677088214ec4f78f79298229e4393872b0eaa19fc3c88f7b0132112c075467f8b2e0bec17f8f831f2a076404989628cef0f8c7c4804507d63e347c884670d32250a225c677025a06847c28f87089653041b7815c889709ec7bf872f0f4a04b433f8f7906de4d3c667844a8cff1c9c13d8f7f0e5e1e943aa80d703b2112c1b1837106d6054c28e85251da1112e07680d5089609dc8e490371f0652eca1d8f7c8cef3fac2d0c04301da01fa185c2e31a8604b40d0872b25864bd4537830b2981149e7bc81d9181510760508d431f0a165c7c781a100ee0eec4168f8b1ef23c6ca608f790142350c7c285971f1e068403b83bb105a3e2c22b80bf017602f42938f93268201cc7c0860f1f5e3e7c20e4527a9823de40508d431f0a165c7c781a100ee0eec4168f8b08ae) (q (ReplayFast.packedGroup 6 0xc0619183d085f728ec22e8f6885d3023c17082af24c50b8e33484f0857b19844a0971b0cad0876039821c8543158c4e0426786626082122c13524a908861d19456834318f46a6418b823e4baa0aac6bd24b1054e36186bb06f1053e33582552b2d04ce25481dd104904c603797a6825b22bc4f283af07662b52066c39f07a901e617c86a3065901ae07f93fc802b0e6c528400f9c2a533470f8e22800f1a3c262865c800b3c0c066800701da01ac763800f000a52ec096818a800b003c0358133000e045c00a8f8d1efa01e47c580cd1ef23b1c0a78f81000a1c9c3aa928304ce4834a3e851d0c0e3e6c4154015819a3de403584b1095e0052002cf7d029e3e040668f7900d63b1c0b68133000e045c098800f00f23e2c076807b044225ec0028f890b6a575c303851d305e4844415414f9fd603347bc806b1d8e05b40998f85000e03b4979872f0f4a053ca1d8f82829f1cbc3d281331f0a04c400780791f16475c39f8f948267003c06480cd1ef2001c076806b1d8e04540888f8f1efa04b40b681328263003c1b181311f0203240668f79000e03b40358ec729821e2a098c36300f23e2c06480cd1ef2001c076806b1d8e2ff47bf812d1f1e52ec7be816d25e64a8439387a50eaa054c28e814f1f2a187409894d702aa3e4a0a7c007025a3e3c08a8f8529761e8a096c0791f1601ac76384a909563e4c7ca861d089501e60668f79000e01ac25384b509663e3ca5d80159f2a04c47c9400f819a3de400380ed00d63b1c0ec800f1f0a04447be816d0266431c007c00701da01ac7638067019a3de40ec814f255a4b0c3ac88250ee61c9c00780d704423e240968f8106ce564c93a8a6f09120a843038079002a0bc48b18f8b0a3a4e62096c00f019a3de40ec806b1d8e019c00380ed029e209439382211f12068401e80431efe089c00380d501a2033c0358ec7025a09dc303803b225a0f8c7c6884b1f15068600780cd1ef207640358ec700ce001c076814f104a1c9c09681a1251640a47be8245297508860358ec7008a001c076806b1d8e04b40d0826900f652ec174414f819a001c076806b1d8e053c0c5c5271f01053e003800f029e3df4a5d811300d63b1c0498f830026000c18180ed2392181c34c846900fe1c9c39787dd0fd21e94414830f1f2a1ab433e83af128d053e0358ec701223dec00180cd1ef204b40d0816d1ed64b8a007c18b1f02088415e8f89025a024c7c1822f012a3e3400380d1147a3dfc0078363019a3de40ec80ed00d63b1ca60814e848b01ac763800701da091403f414f829e49cc97942bd8442003c0018363019a3de40ec800701da01ac76382bd1f0a04540888f8f1efa11740b694f900f90af611080911ef6024c7c1800f06c603347bc800700d63b1c09681a1057a52ec7be83bf1ed64b6215ec00701da0af439787a50d320c3415591d8857b01ac1348ec684430d8c0668f7903b2001c076806b1d8e019c41292ad0e4e1dcc3ac82a1044209a47c442a1819a3de40ec800700d63b1c09681a11f1e52ec08a8f7d1f0a4b841df8f7b1ed62642110c0cd1ef207640358ec7000e03b406880cf025a3e1c1b58371043a3dfc0218245140108761138f3e831703347bc81d9000e03b40358ec72b261f14066c0cd1f020874941822106c64cac7c1818b29aa57847bf42638b8a167a110c1a1025a057210ec727000e062c0888f7d022a3e3c076806b1d8e3e442338fee83173e440358ec708d608740c58f8b0a763e4c7c8806b1d8e3e140668f8106161ddc3fc82211f1e12a42e08efe844308740c58f8b0a763e4c7c88f8500d63b1c00380ed02263df40bc81d10579062e7c280cd1f020b8c10e851d03161c9c3ee928315a6183c1328019083d062e09681a102ba01ac7638f85019a3e0410e851d000e03b406880cf025a0d8c372818b1f2614d47c884550b4201fc7bf804506da08b479f8f8883170b8c0358ec7000e12cc0c581d11efa52ec77682f114de0024a06878c8317001c076818a819b04b40d08ed502b9001e066800703b23de2003c007043b04b40d0815e82cb0f8c21c4007819a001c7c581d903ba0eda066c1651f1e0dcc10e82fb1f020b8c0358ec71a8604b40d080cd1f12011422e826914021c9c00892830602098a066c0cd1f06026c1b980071f1601d410e82fb1f020b8c0358ec71a86019c0d083e304424ab404a8f8d098203ac17e8f950542181c4d28c1308864832150c2fb1f0218341cc4221800e3e2c20b837f082e001c7c584c11f1a0254110843d0c0e0eea110c51d043a0bec7c082e31a8601ac763806706e6001c7c584c11f1a02543a48817098e3e4c0b28f8f09923e5438094dd1f2103360b28f8f06e6001c7c5821d05f63e04171806b1d8e350c033809304423704a7a92ad0c0e1e5440a872b04d23e241f18417290a3e5434b80cd05420eac33d441780d63b1c10e82fb1f02110c1854269808a117478a416586e6001c7c58075043a0bec7c082e300d63b1c6a18067034212ec0b280a101d60bf47c1809304d24ab46e0872b0c0e50cc2da8f8884d3001c1348f8a87770dcc10e82fb1f020b8c6a1812d034249d4180c36306ce40920b2c1651f1a02547ca80071f160dcc10e82fb1f020b8c0358ec71a86019c34a860d04d23e94a239275075e1e748304269897606840ec81dd039e3de47c98f7d0a76) (ReplayFast.packedGroup 6 0x16142c58da89f271aec85785012a0e517409085452faa56527c7d7070bbe101cbcc8dc09f1b1a34a184f8980ea11ecb1e496b81b625aa5b2cccb0b0a2d925bccd170b0a2de25bdcf6b16f53e0e048856d095e5cf27b8c24704a600ea7b5cf831ed62e7a1a0c2310c2e09cc1a04f6b87662d9a6add1e919bd2196432820f0ba9337e28091eb0a29091637d824518db3dac4d24245874a3e241228c6d0b120eacad48b7e98db337c122cf89073a0e9412286e511565a3a631cc6318d909167c48f81048a356c66fc39d074a5a32122cd5b0d960e741d08d3f18ea337c12289a499bf0e741d08d5b074a3e3437d86fd1a7e0d2428487c7303651cc28a83e500c2337c7b890e51f1e541c236842f0c9e37343548dcf0c5a37427c7cd9b0abe2bb266fc3b319bd356e1d28d5b0b123e3a6adc3ab074a56a46ad4f919afe18cc6be4f8f8b0e0eac5bf4f8d874a3e34aee94729f1b0e948e785090a893e2ead48d5b0b122dfa7c0cf81074a5a5a7c4c3a517bd3e1e2c3858b17b53e16b2697609f070eac1d48b789f031bec9ac4f7f9efe440c34a911a9eff1a6434991068a8714242a14f7d871a4daa7bdc6170701150e2a185769ef337646c383ab1d753dc6a3985090dca151c0908da485d70bbc17591409edf0d948574a27971a07d45d245438a12150ca464a15942a289a7b5d5590b46590a7b3d64b17c514ae27d85990a553d967318e9c853b072c14e43b983ba0ee2425c1cb10951f9602287e49ebb12cc87d476b81fe1daa477c0ff11dd3d2e36a96749e8f024c7df4f4381f24bd2798c1e327f1281e2558a069e5b0e7cb104ed38d823b4a39dc1d50e753cae25695749e53124c4d34a79822a29e2793c70f279d1e2e386878a9203129c4804787813a1e1a03cc11500f13c8607c90129e3703bcb9f4a8b807e2a2a78ac6e126153c4e25c947e93bf05ac4ef49c98a42272248ec19d12391e160d587849e13198c9f54f038cc23cb2777c08f2c4d3bb62808f46833307940cc4eeb80665342774c06f30593b8e08d98349db30cfcbe04ed58cc25ee2769c50f2e1d3b4637d97d89d9f1b5491c408382f2020a764c16b1e413b1e2f196ca9d7f1024afb4eb3867a5aea6fbcdf71c12164c7024e898cae197426495fc93c3278414a4e5f820a510270fc46d27513856082958886e315cc1b84dc180be490a14ec0f1053936960a38061290d36460e9901a9adf017c01d825f080e5aba1dcc2f30771350e079929d0149350635e95ea947707743808f9685f70bec51d8455089a111c7af42fb85f6350423084591ecd35068d584671eb90bee17d91ac99b755c48cb4cd18e0e1742667c141027a576261ec3e32511304e4bd936a981b19a48ee432b8e1a0cac333909489d313a4605c47d273211ea191c1e306452ff61d2960296d3100c28a4b2584e65912569c6db0bbe565cb6996c6891310bc3708488954b155cbad49ef934a14044f78514953f5a8ca2d4a9d85fe0a523bdc0fd0ef50bee17d91b886030e74386830094ff219427885d094f312fc95f4a758dc2151a537d30102b92946bfa848d01d6287e2d797c69427197432b89f185fa1a3a4c5d0970d652086410898b1f39150e8e7854293df1744b7d85d493d3044410b49e58a8e0484bbe49cd829a0da24e0c14d0e7d26469258c14931b43dc845816d1e690e1e1c3940093130d6435f86f292f714044d2851500c2104401b83e907c615042a381e902ba56c487f46038cc6180a4a3c04b07f6494405349438aba4912494d527248924162ac924491af054c31148438a9e23623bdc77b1085234e31d86391c4d0f6619283d8919f05b40b78ed8915f129ca1746a1839a07e234ec6a10d3a1bfa444c1752959212e0b989f0880b1b0c19f833d080a55b241ec111143d20d63878707072920c685a904f02b2531a414c0752f85208604f898b210a0acc8494819813e0abc5064815a81e10e2409c0d527c902de08280b6817f158440288070fba1ddc20d80c9017e07e2404c4b30b86148420d94630ac111de8fb87e908ed1fce1d483b31b491fa625c84908fcb118448492c125b91f160ba8c3124de52b23a6c11d0e991f0e25792da8f470bc4253955e8f43070c02c81c08f3f017c02d81c48f23049cb1c478d8e0a4daa3c5c39d2b59065609181948f0b048c0ef81948e7f04dc0bd973124791cbe1c3924e8e431c2ca41471baf6e1b1a38accc919b51a2626293868cfb398c758400f801e532c33e863d0c6e3aca33ed4cb0cfa3ae233fc5a72f8d19f62f894cb1d7d19ee33482532c6919de28085052a9116863308f2d053647dca9b459fb0525a84a2e84052df9165e34293ca8b2b0e6c523805f14a1158e1d281c08a7314e436586cd1d2e1b4468b86cf1cca158c217925c8ac71b2c2b18e950c7a38222b1c6cb0da2345c36696cf1d2d14e636686cb1d2e1a043658e9b0d9a3a5c3688d1704e61b2c3668e970d9e399436486390c7e3a54704842f2a7514de1d082511e65149e5e5858b1c6512262808540889700dc0128146886f027426194d888671be437e83d0883f427c82a81691ead10763498695230d105e2c78e808777397c2c98e86876f3a24b9a8e9a86ff077c8174373861a145a1b8c1e72e550db60f3925686d7415c1b5901902ee3bea1b5c17102d63b8a191d21b0b710c3635e86c506f50c2e387839f28cd))) (q (ReplayFast.packedGroup 6 0x8f443683af307e24aa1b2c3490446459c429422392a208f42fb87cf0e0a1bbc36e836513ba460c1c8822286cb17dc3e787050dde1b7c4a8823d10da0d948c189ca8f9f17dc524886d0f9e2994ab783af12711f3e2fb87cf071a25423e7c86d0c5a29ec1d789448bef29244e1823d10da0384068807100de27644498a5f0f9e17dc0fa834923060cb4ad58a888f9f01bc11e89d90c0e01cc3e7829104a218b453b91831f111f3e18f912b14ed17de52f85dd00de08f44ec80e101a201cc2fb829110fe0cb22fbca5f11ce01bc03a823d13b211e41fb886d047617dc40e87cf2b9a29dc43fd18310fd43e6038806f13323bc40b58ee0949301d40378a4921f145e630790a686cb491c1c88364a1f3270c11e886d2c7e55bc4ee89cb875e24aa4e1c62f138618cc8bc49c38c5e08f44e1916913966024ab649c38c5e270cb7b84091105270e43680df01a201d44e191830692085c2ae81f5230a55824e1c951047a55dc4e589bb21f229cc8c389bf0aae160c4e1947327ce462a8c3c951005200748c389a4a3172544038806f00520074ac0918786a6457c0a350f9847a037c068807500e60d24aa182170aba43e48c2c60f2229460e03a806f2eb945e611e807500de27545248a5aa2d301d40378478a2cf01d40399180a24329dc8908a5ea2c701d40378a48a2b718cc52b512b8c7244863168a6c9f130d9403a8071044655742a4492d817601f243ac8750b16215244fc89f0b1624b275fc1d103f1260e43090a092a325444c1886c92a321b4aa2892112a124d63858934943b01c4037836a93070ea41d78982936b050c1d189af8a321b141ad49a980ea01cc9d68367133f14948a7499380ea01cc50e49358cd2609a436c9b5126a21b44d48993133e26ba4d1c5292165267eb1e807500de18e423c8409133d264e34880e301c201d4039975713461a3c33791bd0c1e456a436c9a91d7e21b44c94ebf80ea01c4aca8ebf26b626ba75fd5bd0c66268a436c9a92c7a21b44d787072eae268c75f862d133d21b62ab886c935326a449a963d09ca3e2249ac93506913e260378f88a20f1b3c3688930a1f7195c32e82fd0769433e2c58b84a18f161c6a44335866a0ccc62f50c38812522437750bdaf32144c6e050af892a209a84bc5632691425634986992315424e6c9863b1aa9421e04c96169f9b067c39d48b7916e3ff40808fec916f03cc07a917c8f9b0ab47e6444988921f32009c8b7002644827d9c08f012a3eca2b7c56f09860fc2842d18302a1419e25a8420a0b319a499a4d4587663512815d12b20550ffe02683fea0af066cb06450f8a22143c01d505189561a5c26e50418bb2078c2e850378bc23e34509502f89ca11d25cac5870b162e52814c55f0aa62c7a812cd931f3f37941d58ec4923b2474bfe8f9ea03719942f782a50cb119060b88640a03305c488f501782e243e280ac1d903aa073c83350138d262ce4aad8b449ff3472432c4fa787423e9a7c3cf871776162472043d78202116c1eb4fef813657fa7b5c09126452e2e2918d9096f72dec7b58b8a9fd75aa47524fd18b22163c7014fbf832216bca464933926600127d7d1c50d2a46127d2cc4b189e18b46244f9f808203dc0b9807a9f3b05ac8d04f9b81260b8495644f5822a13d27cbc51d15f238442a88b029f2b024c0478fe29f273cac993897c9f030e14a4c4f7d8d8a1414283974704413c1e57c8b211c02156c7364edd8d7e1b0c3114e87854a17bcc054e058b062f4a651c2a50471304e28a851b0a0e051a5ebc5ef04712e0e2c28ca496bb16146514905a17a3c1c22a90c2848b1b746094215848a08547c04245842a09141ce83a51b862e0c5eb89050b1208545ae855f07562cd25aec2452b3e2d745c1890524aa161429c490597ae08541d28edd16ba567c5c192210f6221045eb8215048a0e9448285812b852f5e12283a517ae36a62c48da897af2f5c10a83a51c0a1614a838ba49c0b2f5c10a82452a0e38125ebc215048a0e947438bd70b0a3a12743c215048a0e943178f7d17b216147434f7d81423df45d285851c093df628086e10692501c4d28403081610bcb858547024200ea6abc8911aad2d7610a8245074a0e845ae4f7baf6a00ec2f790fe9dbb18f431b8bd7029e2f626d4c5810b0e2eca66fc58717712e0e12283a5042a2e0a5bcd1e30cad2d962628490842b08546d483a9042a09146d483a5075e3e7210acda9042a0e941228b6507562de25eac5ab12d108565ea82150dca3bb4a038edd2986053c61e4bd5874a0e8466f8bd49dbb0e941d08cdf82b222944d24bd58dca501ca6185b504292efe0b78edc842b587410a48498df612ec4244215842a36a412283a50742337c1d58eed134a051c19f81210dca530c28086e51ef62f542c18bbe9ef7161474e8e9b1ef618cc74b4d87805e051a66fc6fb1ef9085637d8f7d042922967768146842b09141d282152a0a229210ac6fb042a176437283a507423bb44d294071e9a3e54a6185e70b69085666f83a5073a0854068820e842b0e747cb83a5042a1b941d086fb0dfa140477689a51e9a151c2258f952f6a262c7bd8f931f3653fc6c34f9d9af216145c54d879b1a18bc6c34f9b9b26363c3168d889f2f0e9466f839d0df6219266fc6fb0b56056c66f85d09f2b5ea40a34da9873a0e941228b8f9b522e4c2c18b8e9b53) (q (ReplayFast.packedGroup 6 0xa3c02b8d6f821a022a667ce0d0a9e37f220fc41f1aa92d4e0a18f80953b0be454e4a7b9466188a33bc6c10ced2946472814314a2145a4cdc325133529de10685d894e316245d6401d803a42f2536c01d2a3d29ae00e8fee94cb0074843450f803a143a52fc01d2055296e00e8f7a94af00746e04a51803a3df2524c01d1ee128f600e8f8e92d700744b54a37803a3a22519c01d199d287600e8a50931700744c54a1b803a35ba50bc01d2675101600e8404886f007421b4791803a1e42507c01d2bb127ee00e973690630074418471b803a1c6a2cbc01d0b2d275600e92989387007479f49bf803a28f20a5c01d029526ee00e97ae93530074a2e499b803a4cf24bbc01d1dbd25be00e903c92bb0074b3b494b803a5aba49cc01d16a50c5600e831492630074c12492b803a28ca48cc01d146d244e00e90208b3f00742cf490f803a44b2481c01d21c923f600e97a691f30074bdb48e7803a5ed2471c01d225d22ee00e9746916b00749a848ad803a593a44fc01d2c09225600e929491270074775488d803a536a441c01d288921e600e945890eb0074a254861803a4d02075c01d01d5215600e91d48077007401d473f803a472a27ac53719dd133e2f3981c883f353c31c8d52879733cc31c8cf486d7162c2c28dea856b103c89f8518847b5fc4083832c8447007428790b10075038e06f86c681c3161c6f740df803a46da068c01d2eb101d67cb8f0680e7199437f4071afa6071a037c1df0356083a016c70b2cb900ae090815e805340e40af401d844600741c982232406007600e916901bd007601480df04460e7c39f831b01a201c4037801d08124a34015838f07920e2414281c7026a00b403988932ae6252c50d8713029a41ca039c2230e7e0c9c0398639138624e41d9896e80e71cfc1118327111a285c48989770aae1dba016c0df044600ac1c780291f123c9c39f831b003a0344946839f0792071c289832708120c0c07180e100ea01c401695910b465654347890f297e0a64039895d0c5e0ad447140738e7e088c19391208057037c204873f04460c6c039806f003a00ac11e8a4886931c3c91d423d8e7e088c18d801d01a24a34014839f064e038c03a807300e201bc0a18361116a5fe44d6834929da08f420f899b137e1cfa11ec8831125037e111802901be082c387839f0e7e038cbf585d881bf00a4b1f8223073e1cfc00e834901be0e3c1e48389079608f4b7b88fd12561574368833124a604d4a4b81c681bf08f403880730e7e088c19389d501c613d41a4807500de037c84e908b1df6427c17780fb099e5f9a06fc34900e201cc1bb892b0e7e088c19389d501c613d41b3914d09aa26ea014c02910aa22541b5802910aa52f42d195ce80530dac01482230a02037c39f832700ea01c42a386bf0dc248bc00740df844600a41c7836b01be034403a807100de52f415082110b9611ea014c01d0052051c4d2836b86d600740148861028e287443c873f04460c9c446889f2ded0dae43a887904460e24883873f079200740148861028e22b41b58930915b01c4037836b115a240c133813711f10dae2ab836a90f300740148861028e034439f8223063602c444988e71176246409b88790009218639f8223064e01d4039838f10c251a445a89ad22421cfc111838f073621841b0807300ea22d44d689be90c3088c03980712c8a2182441c73f04460c9c446838f00e601bc31c829304b2220a430c01d04460e3c068873f063602c403888611126239c45d8a1b129605347d08879814627ea438c3dd07f52186111873f064e21844388879111a227e8b18639110521e6438873f04460c9c2ab8a1722c618e45074861a20e1bac41f8723113e088c1c7886110f201c44d490a090c304d4111838f00e201bc150807303da21840bd436b844601c4037836b07925602524c25f0525270e532863914f526fe12c8223064e270c4df915b138718bc31c8a6a937f088c193825914b522a64e182928e7f1cfc454807500de11e4039829100561024af68665137d1cfe454873f044601cc0378029003a0a4414a823b071208f4b1f88fd125647344388f6f297a2694a0381472b5e0e7c8f949dd8f563ef24ecc70d28ed2746a1183ce937f088c8648f8892bb456c52d48f7826a13e428b473faad21cfa454c22300e601bc1c782948e7f5bc447b963f134a2744438822300e601bc11e96f711fa26fc39f892b07120a344ee895d047624a239fc6cf047a088c3878267029a22a439f80cc93a3088c4e5c70f20c923deb7882230e1e01cc03785d9041623dc14a487190e2157c2a9887890e321c42ab89be91ef088c014801d11ed270e11d91cc932725cc1ad49518e1e0e7c95749458b1a3c9a49fc36506bd24862c991a6921f24644898633121d1cfe11181ed04161cfc4544803829a0cc440148f993322efc87c487f9e3241e40b8910490db15fc7e981711041214e385890a8c97571427b45f7894e106a1b2c6c50a31088e1b2822300e601d4312886d01c6038432589930dc623e44a8899301c201d4039862501c6192c371839510a617dc53d48538dc617dc31c8a650f9f0964af845f790da0ebc490422386ca088c11e807500de274453584790f9e29b431c85f68f9f088c538886d2ade0ebc49f45f78812295a1b2c22306ca459c5384365844608f41b2918313a2) (ReplayFast.packedGroup 6 0x27ec6bf9823195505fe3678639166218f46e891d103de20fc969872305ca23241c28cab026e18a40bf8243048213fa3b7c58902a7052431c82730ede2d741c4815317b6235c5e34d698d8a239c5cdc40b28bd054e1cf80a107121b8c1399745164a3bcc0a98c2d137600a410087a096bb1dbc0a4863916ba2e6c1d58b8696bb052431c852b248a20dc8e98ced0cda2d746e88f4b1b7933b613986e30142188c3608a339466145a5aec52b0e4a0eac6bf85931ad91dbe0a486390a560284a968eaf1d0233046ca876f026a37b4b99452b8a5639ac2ab8b308a5715742a78b1e87075bac65541498dd20e0c2958b5d02921ba4295800f01423216a0389a508062ebe09e8c84870714ac3748b27070514ae0a4852b04e63c545d3ceed0822501a1c1cba70c662ebc0a486e9001e2f841c18d691d1d0e0e05085a307065e342138c859dda296a5d3c1490c7e14ac5d382731e2a028428089a51dda28cc4dd452b993605221c1c5a32cd505260a483830dd214ac5aecb2717c50e0e64281490a5602845f18b5d0dc63e4c371833707061654449827313f532160a48f78976f04fc01d4b5d8b0a3a420a4c633029214ac5f086e9164f162c914452f841a0e2419283ce89eb2f342c18bb682931b8c31f852b014205242978bc51bf609cc1c4974513f63e4c27a4afd8bb217542d388548a5f1b3c0a486e30c7e14ac3748273071214bc5d3841f15fa33b4c118c85066e0de2297c38904e61b8c050974513f62c9c72e8b5d1f2e155c2974f97871209cc36786e306f20cbcc10852e9cbb1b8c5f38a97179a155c2cc902a964f02841c486e304e65d144fd8f92829318fc2958149178a37ec7cb84f58b0a39720a4c1490c7e14ac37484f4829314ac7cb952d0292155c54b852f8b0a2c9a0a4d74504e61b3c37180a111b220dc40081490a2e145420588e724560e020a4c6e309f21b0436297e10702104c0a4852ea0430cdc1c283789f2f1b8c2958ed31f2751cc6d285e72f313b4e1c288c89ad3160c914452b8a562ebc6b48cf51ef135a63198eb719ea18cc6eb83ab29fd14ae5d78cf50a563de2483d7451c9114ae5d78cf50c7e1ba42958f928d970eac6a7452b920e09cc37180a12e8a1b2c6dc8ddd0d9e155c8e88e49106e14ac6e246cbae8a241c7698f9704e61b2c2ab8e5d0b0638a2365c6cb0dc649141d588371ad235cc295c8012ce614ac20989ac9f2f02847244ed3ae8a02847248e951ccf160c72649078c7e028457e9745120e39262818ded1d66050447e4cf587120c2a649c5a5091a15da5d7ce3d19263a845d786331d3e33d46498ea10c663a7ca968ca9175e5d1437182730142399c3678e491b9a0e247528d7b165a0ccc2ab91d124a624a441b8135047637b41498e85010e239cb394e4999263a94705c3ab1af5381e13a97e09bdb140c28c840b0806362e2f389ba9927324c2c38e4899eb02847054c939c7a2d4c3748fbd1f2e38f41c4863f0dd209cc6f68c931936107c4488c8506665b544948581026a08ec7038dc11da6146264dc5e719e9324e1398f97071218fc71e86e91926224446b8dfa992718fc6f68c931cee326c6b486cb24aa160409a94731cb9324e31f8ded1b16324a46bc6e311ae2df26c5c2730dc60e248108d8b0b2640ae39288d78cda235a810c6cf2e8a09cc37180a107121bac41c87ab259a08ec149808711ce0de27f7c6e91f7b161c9144f97ad0a3e5c7d0c5871b593e5e37483ab0b0e489a7c9c41f11220eac6ce48c984e60ddc37183792f2a23240509745085e239c0af808701ca034c169829314920cb26f6c6e9014237b42ae854f1636382e7058cf49f1f16047474e0b946626924fdc337002a27ec6fac12106f933d61399702975f382c31f8ea096fb164c2a7872493f722ec52347618a1627ea1ecc20d07b10f2e370897a863b01946fa417b80ca33d471340659f1e3e5c03283b3063a0ecc5be40659f2e0f2c3f98f8f175e3e4c0328baf0e1a05ec7d08e0282f7155c5824065975e1c347d08baf1c063fbc704878b28e6521c58281350c0201847de814d0ec205ec03280b91f453fbe2c28bae9f7b1eac7de954f19193e8663685851c113e5e7c788509f2716247094f8f8fe60f2c7c4c70d073e520a7c0d04b0a293d0624786569bf337dc2c885991bf133d667a83af1b4537d67138cf5076635521e5c41f07960ecc4484d57975e162c6fa4d378e1e082c0664cf7871e3e9a469c2990cbd0f2e1e58cee9123386c4698e248d1b1a2c34680ea8fe7224466b88910fe634da5d1c68b27a21304a1848919aae0ea44488cf686d70dac5d149c183e215444e04e178a0227ea6f8c73f0a2d37b670c96491c15309e7a08da489eb33b427a4ba39746160c5d044f59a9e386470b8d9d174e37ec57e86cf03de37b49698309184e0ea427a4ded9c322e9c6fd8afd190a1b3cc114ba5974a162c2c48dec974b2e942c38ba09a932df418ec58b1a910c4e189831d01d536662c58df0975b37cc2c58bac971b2e342c58d989efb07840b14f7b81ae039c1074f718ada3e4a7b7c0df0cbd3cfe01182a880e301c40e24f19a4ae120a676ce1915fa155c6fd4ce999da161c6744f07a18e353277dca892209200e36c88029dd736642c38d9a9c1b37c42c38e0e81c303847064edf9be6161c7084e899906161c6404deb852635bc1474dc18526)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x103c20388e721fe14045ec89a884eb14345ec4157880e09d20a4c1490d6e055a2f1c5871955055e2f281570292178c4948f152c82101c6f74aff98d633041d58c7a8bc709642f14929925218ccb724929991218dc65c45e582921adc57f85e51c3a18fc31981492072101cb208dfd1c42155caf8823b1252354281ccf0902912bfe0a486b715fd3e5e2c48b2e95ff179470e863f0c6605247cb84072c822bfa7cbce1d0c6618fc57f8def8cee14522f2ce1d0c7e18cc0a480a11e2a541ca03840f080e37bc4738f9711fa179487f4f978b162ea270ec1570292028433195f11e123e5ca3096a10476102413a90391c3a18dc6ff8e250aae24a46a94e1d9d8238742af89291b1940e60ab81491e12102481c8637160140e60ab814901423c2433194612d4209d459f502b8812145430185050a0e3e82810c25b0496252a7f7c70f23b53fae28785769fcf19ac86445e38bc61bf47994f978dca02842f086632be23c2472396152d423e844df83e721f53c562ef82731e2a5ea43318f969f43096c125803a9f2f02847c2d5972d42096c01d4b8384b657c2194c0d501d213ca13ac5df081e2c9a0abc1490cce09d45c19335065200b4050859f2be2165c142827902ae0dda5c1c1492f222e0a7bcc3c70bad3d2e2d385d697070524333827522be2e0c2f183a70e41383e1d38a7296af3204302c58b16ad10162808bd484eb052433380a104ea5a842cf802108121cfcb7682750292199c20491f10142167c01096a10e7e10143028518880b09d40a480a1080a199c2cf803730761024a038e0e9c8f1784bd44e0fae0a431414486670bfa5c1486286bb2cf1373663483ab18e9367e80690f3033e447266fc683270d30de237827d2a75178eb5080a1070a0cdc12c85ff06ba178c4834bd98dca60620f9cc3703de07cc59742758292457c5d282750292457c31b8cdf17b11816090814700be028430285ff081e26a26c2c58f1d552ede19389d884eb052433380a10dc65a74b8385df00c609d45db814884eb5184b638275164d2edeb4e970700c6177c33380a128c214044dd424396c2162c64a41498292367c38580a11ef2090c5db8f4b1c1e37346c286370d9536161d58d8497c32f842c58e469e97367c0a4870b176e090c0508f4b1ef313942e88a430cc2262a7a5c62f0c7a33b2705ca97161a028c5544dcd9bae18dc6ce4d9f976e3d2c6cf8ea51c1637326cfcf4b2d0e367c7a583ab1ecf161c6ae4d9f9e962edc7d04b5f8b122d7a5eccd9f17b13d2e3178bb704863d2c6be8dcf07563aaa7a5c2431e9618bc7304f4b9e96090c31783ab0b0e357a7a5cbb7048618bc785c5871b5d3b4e7558e618b0e394a72ec5871c55367e2c58e3e99bf162466f4ced9b3e38841d58d50976f33b40a48b8381420e241938bb717060f3c25f811309ca081407582ff2ebd392633086b299db33b40a4870d2a9e0e24193889911b60f3c5c1839f2436044c10881df03c60784b22980d061a09ac2bc8ed523c638c628c844b0921152e280854a9c1f386c31b8eb69bf73fac7424dedabbe130c5be4da1b06e0dda676c38919d935a62809407134a16d4afc4cf58f424a342414a1f8a12287a676c149064e2eda5edc5ef0cb12ede38684330d5508de11b865a975f13bc9848115079d2e0e3868b2907a12df6281905c96bb034cb924b538cc21a043544b318a061b1a594c6fd302d2c9e39f89ba94f71bf47f34a7780b20b72449c025112522d646488b493f71b042f48517120f05145db48f78b7223660f3857c91af13ac27180ea91933c2c28b489180c65bfa426c5170a2a112cb52476f863e41622f9ce6f0b0e38c2121c14902a709cc37188b882931ba40a481530486003c31786390dd2501c72784030be6162c5f445f381422ebc4d2424382a609cc78a8c9b174d054e0a4862f0c72054c3748243164e2fa2121c1530292090c5a997768487052431c81530c5e5dec73c8b3f0aae363412188d8883f215453b80ea848720e441b87ab0485054e20f8153033609cc37181490c7240847c98b82883f054c0cd86e3029218e41a185f30686054c0cd86e3029218e4bbd841f0aae3e4c3b748338246065a3b7c1370c7249542c28d74883f052431c81530686066c371841e8be73e4c2c28e60883f3e4c2c28b2882a709cc3718153029218e4050841f07121dbc2f98cf51ece2d8cba289fa8edf33d45e345f3883e0e240a981490c7217cc2ab830b153517ce1a1841f0dc6052431c81532ef633d45c38f9317a213ec2f98839248a2fc220fc149083e18e438c441f829218e420f8f671536474441c88370f561dbc7698b628edf18e454d85570d9e090c5c3441f84e61b8c0a486390dd20284a96841f1f0a2afcba2855723a220dc4838d69194a59cc660441f829218e431e86e90ede22446d083ab083d1dbe367863901425d143b785571c9233b4594866d09f620ccb648b469067213457185f38f560ccc96685f310651dbeba28273014235a405089070d9e1b8c31c88d9107220dc3d582431aea59cc6ca4243a4aa23dc121452db06e145a121d2cd0be614b20a9c1490c5e18e40a98fef1d4d05fe26582f901d5054e0a486390c7a1ba40a98e0f112237fc0bf85891ecd05fe13986e301422df433b866d14f6145a0a9c1490c7214ac0a986e3014209ccba2876f1cd62cc4367817f0712) (q (ReplayFast.packedGroup 6 0xfd61e889e10e1e49ba019c2951e120fd401980cf01ba10f427882fb139d0fd600a813f0736484c93580df07ea46c42198656a2b326bc14a824904ae42541cd82d31bde408c909926b1a824834245848f233a0bec1b54d418bce0fd430f91b1076a197a4d7c24904ae3c24901839b064a350404e920d24d6122c27882fb063a35041cd824904ae0274935848b1e12483419284f105f6480c13c831722b2123c01b92b3002a53541bb9285135e60dc79786f90bad45669d5831c9a830c5c13c824904ae4a2c1cd8015212204fca6a92850df23504c1b83d29a830cdc1be8d410d761fbc8ac83f524d542561289094a517408c57c5159a41a4a3a4e9d159092111462288f34939f273c4eb862d13a5367e5a2863b16752be69098514935f0e6c4d7813f00ea16c40cb8af9087e039c90d815f05422c5c6cf4af98b620bec945407595f201d2937cdf9079d49ae47c926a95f32be4937519d89da0f642785053a29e05c48454f3da0a628040778ffc9e6f3cdc306860f23393cde8a4860b22a528165028f370c163cf27b7c4f1097e275406e8f6ea51f535c32f4451a29211448a64007800e1962945cdf7234d4a2617e82a8a50b49e48fc80070bda483a93cc6590cb6027406f51c3a42e0d827b0d1af08d23d828d8c61d29ad428e8fa9344940b1834502500d81e249e27e8d1231fae0ac48a04f75a1460d9c8a84df981aa03941084d9f9eea470c80691b11b3e4fca6fbcdf91bee3f447095281808200fc0025275897a17520b2c4c702c949ce13d96c69ea3533c045814506c10f6638783d899b7336c7a8958b1ead49be937855b0a9a2c82937cb330aaa39b220bc4ed24450ede20b83b68bd31b0c2f485eb24d7241c1ad4bc9964239b40f88bc8905b20b42eb50cf899616e2817c4d11ca939ae27691a0876f39ac7578599076d105eb9a8417076d3d46ab184451ea138ce08984f297971b6c1c886f0935326a447390fe97672f2c5d985890b0a38ca58dc5150e161394b2b902f208248fa2a9c55f0aa62c6a5bfcb7f0b1649aa5bfcd590b0a2dfa6aed0cf1ab92a5654a8b4e882b08ec15c42d98cd2026c04b841505b12f2e2c585830b0e2f2a647c5590aa639a25accc8f16b149ae2c18b80991f162c6474c1ba8e613d254ac585183513a606b84e8951b2a542ac8a8c95232a542a78a90a4d3177c1e04b2f965e13545875261828204f44d4525dadb65b0a520c2e514811e8e1ee87a2a4ab161c72b51d78d7e3d2a8c2c4e523090bde17b827696db33e45b650798b0e2ae27cbcb910b16369a547c587151d2a667cb8a98a0a3518421e4bb3a3ae2eca48cc0e91231407e080905084c712a4131487b81fe21ea7d9c0ff203d22be07b88ae936b23944da4405880a41e2798c1131e613b8e0488fb285d303cc174413180ae04c248cc0dd1231203e0eb880e943b010477145098a1228723d1c4510f45099e368826690330c0c40c474d82ee1d32035c1d100d5098e0e8826294d303f4534496f812e25ba43dc4a710f5407e0e8901e92ef56944bb4c8f8b0a323a928c5130d8d490e36285070a0a22ec1ae523ba416145281cc6e10a022694897903893f70f042f589fa804f033c06c8217004d48e668985811a3948ce12b806106c148be2c48bcca44f241c45d8360a43b00dc81ec4352079484e1c7839b0d8a141c068c50501a1482e2058403120e37c284ac31b052d3ebe84a8faea413082cbfc8123090547ee136828f052608e417a8089065947c67be8aa4a10f346c2c38cfe97d35d44ba94bc59f7a3a7a54bca970aae2fa45e242efa10e3472132c2ef04c939e60b086010a0e145a739ce730c5e39e25f1d55b16712f86914858b14632f845f144f589ea162c5184bf19cae162c5f851e98a12168cb334be98b1638a25f1cbe90c5e2f8a8f0c1491a4a18bc69551d78b022ed264fcc9f0aae2afa5f0c6330c722f828eac0a10d7a5c2c39f51cb8662334a8e0c21303d546e631286232f1e51ea8dbc40b2357017c28d519ba30e23f28c5c1470076100c53651878806252a88ec42f127128a68e482d4923b15b448e467b874a02bc33d4a09941228a2366c62f16351646366911c87770eec2c89624a30b41041078a42a0b341645b551839c7e16245dc49b582860e8c4da835b22d3102c20188f89acb360c2c38d64a25f1b842178501225d459e6da9163875235928adc5a7142d40f6285977c9e971b1419d977c96d740f45b54a3b840a3d2a25bc4b7147544be4f289a4a25b359c2ab8adc96d72dac2c38b6ea25736b45cbc58b172d24c6b918930a243162cb4f511d8d9e1b4468451078b4627ba882c63d0c6e2f8287ccba90c662eaa678c14919e218cc67950f3a8c223f2872c5030da24b44b5b40658dd2019271bce371776160c5e84e378b16161471b50c79a02162c5ba50c5992e42f62c58b62a163101c19c8906a10f161c68050798b5627ba5f3ce4d0b162f9a832d7bd1eae115c8cb505da332115c7ac4b5b9d2a163c73b4b5996b2160c5ad4cf98b16161467c503d8b1240f282cd1cd2d052cc628085770afa2cc42d79428a07b162c67d5039974e10d44f24dfd99fa160c6874a979bfa2a5a78acf671af5388668c8e1d8b0e33f26fec58b16192dc65b8858b19f937be06a82712ebd31c663a858718e135460908f2e9913035c19649298bbe54ec1f196c68bcb) (ReplayFast.packedGroup 6 0x16dc21889572a2a25b4a7e8986886322042c0887c86435a8c5be42fb8d8a42c428a40b98172094421883210172523c36283391f4e051493582510d7e10c4019833b0d86199410982fb0de510c67a89523021a108a17dc9e507d610c421a8a12832f0a6c2f38f030d02449a05cc19704b200cc05c866128f20bec7a88287021e1ab4340817b141218c450a42fb832e092412b926b006e00cc10982fb0de705842a542fb81721e340cb824904ae49ac12c8033042605ec17d80330a950eee3308ed50cad0ede4878ed505790bee2f6803702ba039406980e705524ee47af84ef1a820bea05cc1970492095c935873f017200dc0b085ed04b200cc109837b0de63d44143827d021e035406b8983076e1b6c5e586270df2483487d43b7806e058434785b1076e2e942d88213077618d47bf8f7503e6338a4c1c0752f42260c6738ce50c7233823b0d55302590dee01b837a8de700dc0b082130a970a8409640b98066065c124825704b202e20ffc0e501a60cb205cd26b0426152c1ad86bf017207fc09695531ea2035406980d7055216dc57c41ff8bda123c59840b9a4d602e401b815d2fc64fbc07280d3065a577c1098b7b03fe370a2a5d26b0bda1cfc1a887610d8e1b7400744cf865a4dda0cbc35906c2065c8588602832f0d641b081250672241c4e58197028a1b0c35f86c500661bcc33090fb091647dc267854b0c0216c48e08a17135e03543428f510cb2476414649af84ee37aa2a5c3590d8a1b0c35f866121f647dc1b081250f1a05ec2a580d3135d152e0ae85b70a9526be1ac83390d8a1b0c35f866121f635047a884ef19b51bce1ac8361024a0ce448389cb00661b0c35f89af01aa034c06b82a902ba16dc57c812d028a02e41548033120e272c10982a11eda2a5490086f30df2001a54ac21300ea3f4cbd08a94876f0edc7ba923895f31b0c35f854b07d610d4347865e935f00cc09683611ea20d6419c8907135e3d441b080330426180415049af86c205141ac833915f210d44d74af9a3ae0d624d7c9af1bd5291e3168c4a9397123c5be43bb87760eda33ec68d0c490e6e1548006871f0c9c272870f1c9100ce1c780330cf90dee2478d7080670dec1cd8033071e1c3c5238351049204fc4e583d101b209e49804585977a161471c4a478066092481189cb802a482c57c437b871e0dec33ec39b13250dee0a1837a844f16c411345e99b420f3a1ecc5ed24f2483c347437b802a04fc33e83d90066095c124837b0d7a1454201883b00750dee1c7803306a217a4c1b837a87b319f401989cb071e00cc1a886e504920dec0f083d9019e08424e5c6e506a20e3c2f449c38806109c23c48f9adf215e2113c227234d19f6811803304920e3c00a839b242604fc5b492268b2b1234a1643f59ca2162c5f543ef9d4616245f243d9871e00541cd813f244e100ca0343bb87b20eec316964716b50eee1dd8e970b1e39f21ecc3d90c5a37ea1ecc3bb1d550df621483ef2f39089e731867d1eca163c7414033871e48b45239023002a45a4bc04015871e00cc00a8287073637bc1e74033802a0e6c1b09217079e00541cd836100a635ba00ac015248200ca0c1d407265a2e9a00ac183148e00cc372838f066e0f641be8227002a165413983f484eb00dc13a43f5a80e04fca61932d2a010f660198a470dca0cdc0ac8501280e43fc11689c30bf206220c1c8f904a20fd44e58183062e0e6c1fa838f07b21c3c01983d3040a03ac2d489ee99ef501c1f18ba691f30fd41c788f90e1e417a47cc317071e0e6c1b0922d06720fd41ec902306761afc362870f00660f4c9b282050a8e03ac21892268bd323e41bc43f587ea005419b803321fe04fc2f48cf7019e03641084cf78b2a037a2f4c3f5148e0e3c2f488f984f20f3a2f4c3f5066e00cc372838f06f10fd61c783f52a0600ca21dd7d508763d842a243f58bd20fd418b954f071e23e412c800e91f348b4149833904ed17a6811838f00660e6c47c84350bd20f0419d8339244d23e61cd902300660e3c2f483c10dc23d2a1fac38f00660fd41cd8361049233dc1cd835b06761b0c35f83610a0251b44df843321f50fd61c783f506720d4414688f924de09da47cc3f5028a408c47c86bf027e40f401943f5827e0514811838f00660e6c70b83f4a1231b84507862a9ebf0a6ca3e4641823e190277dd09b228a3becae3446388c611ac22f84651ebd3e8ebe6953d2b751d862f391350ec200ea787d8391e1d3dce9c38a129edf179c1e04f6181ce49da6f7d5872385273e85690a51e0100ce5288032935f0bdc14b48cf9f46233c7e244639ec2116c2318f729127388c6f984d51c2100ce1c78032899f1a042674033873600cc7a8832502160f3a019c39b11be0e6c9019095006648cc44995db148e48b4af8829720460ce4414831d2fda0c5c19289cf2445224e019825903120e6c01982491a8226bc919909524d617b444983f51bde534c219865c912717b41cd833711260f3c1e884330e1e486c5094d41a46602741f2926a935f09649018033062e0c944d7902307360924919926b07c600dc18e94d520ca273eb888f6e935f09e412c92032122003a019d09524060e6c7848033148e48b41b082970526408c3628339063a051418b832524d609dc6a0920d091613c417d40338736095c12489af22b20fd4019809d15f1))) (q (ReplayFast.packedGroup 6 0xadc29880a313062c521afc403120d0c8623e813b804e0e4409d800e82f751f49c68656827705ec013813b05120a0c19083a32a46050c0e3835f10d2080c104868d1db90c86013813b05060c840bd43a18742108a190c3cb00a6485c1a6889b0116033c4fd85d306425d5220bc63d0aa50fc626585ba8277294409d43538bce09b4651427184da0a420c4c82102d215fa09dc13b12e6009c1c8817b0276269418e818906a62694bc785e70a2e51cc1e586bd23c609ec138862127a20d7c37e83a123b24f4a1a9c027134a145c1e592230d7a1b1413d881510920d7a0c4c5e71456146435e85052d8e09ec138893f0dfa0e845d191d90cb20fc49e9413b8066179c0138391063a05ec1aa834d06a6051409f8f6f02c2062428986c726f6488ca2182210cca217416d82dd23e647d4152827f022a088c09d4221882e088414844178bce09b48ec861b121e197a110c0790c490626013834d1ede0e4418e84631f46145425d86bd102905ee0138391001e009c0bd82890506062411096e911ca26b402b88288797145c4d286bd2e950626019894882f7294401980270722084c26b904b031255fc1e5817b00ea04b420b83e302c2241cac044d789da521c231836a84b335942c38db507523412013c259262a009c01987cf14450d3ea678287069d133e487867c804f009c37d83a104b2185489785e70d020a6c5a991d923710d7602b808a869f13ac359433983d6145a12cc0270df61bdc0198339069e09642048a22869f009c1d0833904b2100c37e90350bce45a41a78357130d0d3e019835d23f6241a19cc027069e0ce41ab836486730d3c19c834f09ae00cc12c80270dfa0e8c37d84cf01121454a4386c10a0a152c27087e91425152e820820f0bb1133e013834f07421bf40198145027e1454a4384cf0d8214144ab84911425135e1a784d706c90ce619c835c86cb0d9428c824904ae07aa26bc02706ae096437e803307420e8ca0385150426180436085050a96022442d8887051e3bdc26b44cf8c8e133a443c85b0cb2476414748658bde191a1a7c51b004e0d5c1a782590dfa0e8401990350bce47ec2a1485bafe20cb22a1c1451295133e1cd97f1099d0bde424843e84b3009c17b83570c2a0e8412482570a36096437e878c899f133c7fc828c85ef185442d802707421bf4019833906ba05144328deb05ee150c8e48bda8673009c1d086fd00661b0c19c839b01aa5fc44438ff9051d219637d921710c90d961b2835c86c3179c7c683608c2b009c30a86fd206a261e92185168c2b009c37e8357028a0e841a7861504da37aa4c1c98307660ebc69c4983998e0eac66c46158bce40d439f86150cb2476415497ed01aa5d9230ac6151bd5216e01383a110b6096412b824906ae1bf44c1878d03d614623c6c4112afe243c2f6878c9307096412b824906ae1bf481a85e714da55fc487865d1f1a48d242dc0270df61bdc42d464781be191c04d927892932decb488bdf0b1222aa42dc85b12e60d7242dc9492be2009c01983a3028a084c03a86010a96022c086885a92af03a406b8007065a08bc1464949804e0d3c01987f313723dbc31b8a08927b2274449c50f0af122064408070910f16dcbd8828e899f1c542db84cf05fe0a32440d28d01a6495a432c89b0bb1216ebd0812d137228542248639154a339241dcea90b0e3942419cd831baa0ea4690478d942603a41cd471581aa035c347464781be194432380db07b1009e52880268cfb17b41dd45b785f20cb226bc475097e135a2a1ca9d0d1e32244f044498892221a26bc4f3011211e2224c7150766332469d443180f20a52206d6ab089246bc22791ac86fb568c16a435b8cc2065c1acc68100590bee2d1854285ef0a5c17b829284a3135c44940b983e207bc6e940858c5a2d12013c0850172092412b802706a2547406e80db01b2027404d899300660944044820f14860bec2dd89490ba90d4639f923a85f744bc2809407247611bca8495950fdd094691283510b6e0bea0f5c6c10fde1cfa013c085017200cc124825704a20d6c1a1802703d50bee483873f0806270c1be847883d7461c483413b906607ac09f813b01be10c2128c6c506a2145a09dc9070bda19f4bce40b9810a00cc1ac840d0d8a1afc19c813b0172145491d80cf01b20374a8e893d041e21942ec85bb08da5df209dc35906721b1404280330172145491d80cf01b2036c1078a43065a0a5c147937f10b609da05cc08501720d62068c13b0b2e49e205cd781107645a2042c0b901a237bc7a8810f0ba6035c04280d301aa033c17d824924d61cfc28a8d4107d209442ec86f906c3534c32e42fb86c20d6420686c50d7e0bec28a882906425df42dd433b8676367a379cb7f171e0ea45b640d181a200cc2dbc0d9019e083ca84854a886320cc8fb81eb146d0cee31f863d1671034605c80d104a20cec3838988867700cc05c80d1126a3e9ca4786c5028a1454414825105f60ce419d890f0d8605ec33286572446510cb88814b084503464c980b9006604fc0a280d10a2a16dc208832120960fa41f183e508623dec40982a90de64bec390865d0df229fa379d3650642581c6ad922302f510c601984311cf2152a2dbd0b128a5034636280d0886304fc05c80330a9649dc9f784050ba61c2cb8840b9806602e40678f512a3a542406e80d90426) (q (ReplayFast.packedGroup 6 0x2f9c4e995f10a6e162c1d58b8493a7138caf8912b0a6f052429b84e3129126eeb448e448a6f14dc4dd49cb9b6234044e1c3af1cad26ee4e189cb09c626ea4e5c4e31305270e31c858b218e2fc41d98b86935318f431789a91b5e0ebc67f49a986b20192341c4e5005b00b499a86832082285a29bc4e30a6e26a44ddd1671a0926a638589a9063e26ec462c661118926ee317858b17d926a627189a88a6f138c29b8982935f1b042bc49a98cc2009c707453789c6162c5bd44e389c657c429b8e3c8c2b052430a45378c72138c29b89a9120e3e1a4d4c62f09c6460a4d0d12f0a5514de271853684730a9c11c44e38292138a4b5c70f0dca501c2028eed134a100c0a38035005e0484178896b0b52107a271c02709c657c44d085ab2d022a5c27a90e516e1099e2ab82668b57268431c97791352431c71b8bf1066251cc09a92530b56162c26949a98c7243124d0c6e920722f824c9c02716b1227e192831701d613c44c445ab9536155c5e344eb806e009444f44e3abe20c9c330933528de1a044c944178e1e0c9c72484e30cc251bc34280a109d603ac10293350dd20f3cab3831d0b56105a4c9c6e9220a0c72483c681120d03a633180e893131c3c51d415582aa430a1a0c0270681261e3878f7892e728f4b4e4957804e4e424aac1d71f0512de17984b68f9303fc3e4489d891235a20f9c3bd03e5088e44e822281d303a481b4131880604c249fcc2728e5241e48388de926b1984355491183be577a483c32714f50c56332831491cb13945a948bb93d6106a455d4871635055ea8e8503290e3acc0ab4887aa3a140c4dd4881921e3faa434c7f10a2916962d2848d28b5217693a85d88c0756943018e470fe1216e2f086630cba337c38b48499ef616a42e984bf16f120ce36092610a311fc62078407135101c6010814100e11f3e105839f19e91e7e4d28eed0a02112c5ec81468f1b082c9048f188d6b07a4aef43c5878a1bfa100c201079d1abeb49925c8c8f4954757461b875231aa2aecd750b06358218aca1f1e5a0e942ca8509062a0a8c16a454b8ab22fda106c70f0d5e1764820820d0b2d150e68e8d7f07663aba29bc3bd1729134e1d98d60876f384c2698e44874340a46ff855716010e460f380ea86b319841ac43858e2e250415480e9270d0dee069971c86cb0ce4038805b11010d7e05b95e50bb10ce63cf9380856f34e42c38d3e84930924896413b9522157409d425780661742124c55d0a9e2b6a09dc5571785009e09d8385066e4e8c013418380e20e44b8a41458b063a4a09fc419160500cebc18c0a804f294409f80330a96009a09fd4730065009e01385032a3a0dec09f88bb0c8d00ce2a580270066186c0c192490fe2501c01385010a2e051409f84030d69060e2a5802700661b9419b87cf030507ae4e983ba8067152c0138033066e186c1b28249027e05142a180df03d61b7c12b83a12d2d095e2a580270492051409f854301be0d9415b813f0a96009c29b87cf066e3ccc37e835e8493152c01389110492095c19c43658a96009c19b8365027e05142a180df076e07ae1bc86c704d607aa1dbc54b004e14dc3e7878d06ca051409f854301be1af47c083b70a2920865168ebc8f1b0d940a2854b004e04fc2a180df0f9e0cdc3c6824903d61b1c36f800e8f1b009c29b8f330dfa37ac267c26b04de0e6a1b2c54b004e14dc3e7924f12221bf4124825706ca133c3c643a1904202241d045858b0a162c7024829854a0df2051c1ef01463e6476681711f89208627483a0869b0d349284791881628aa32dc6590cb617b424842f180761e4409085448087010c17846f3926640fa35ac6e5066e00ec33ec26b06f1133e208957f099d191e488813f066e502c281837b120e09ac980837703d2473caef4621a4f2026c06f8f410075150e06c87ef02be60321afc35f04d60de435e85151ee6039c980435f828a04fc43287ef0a860d7c3c6461b829204ea30bc4cb1425185669286331a45154e2ae8ea68a970e1409d439180ba22021adcaa70b122a1a09dc7cf027509660fa81ef17b904ee1ad813b126a09621adc033027609640138391137228541ad862f1411096601982590a6320cc45589a084b309642c3898289af1a042f3965288fb161c6d34423ad46418a1e0d47d28b65f54a64949a81732bd405c8b9c87431394385854a86a71454464937a8643243c28a413b8f9e00cc0138391137204ec0198a090c660c841a8cd951bce0ea46994321806604ec504863306063514672430387560ebc66942b784920d4209dca51006604eca3986f28443045442d413b828604ec0138355069a0884141839105164d5c1d085e7078200cc15b830313710ade9ab82b708de18944fa8fd30de6194c5be42b7a90e1bca110c027069a0d542f3813b00660adc09f81450642100c289846d0d8e088442e8353120d0c862f383c1006611e4a438429085a0c84273847d120e0d4c211447d81b240d410785bb0d69108e2f3826d04720a9cb974321a9da13cc14880cf04da241a15bc033004e0d341aa85e702760e441e0813f028a0c8420185130d621b1c30b861308261b241488955007608e4153901b05320cb415b83030846162c5bb8bf307662e22211ce591a060ebc6d94303825a155c22442b786062524acc858d13721bac41c88370f2e20044fa8b7b0892) (ReplayFast.packedGroup 6 0x81c135808723360e241e798370866021c135873f04fa112c191837f0af20a5c1c4980d04d647640f58389301a28b2103c0871be209ac779851684030a341c482010dc609cc169867d06360a4c52f825e84030e2410382011de6145c1c4832506360ddc61698370d6a04841b9839f02825d321b9d24b1942051c02f84e2840f081c135828d0f3a492c0a48389086a0fba186d1251559081e925947302925afa100c389079e0804779852d06ed08061c483cf040e08043158bb2852f02ccb0c4207851a1f041ce83890f126034186826f04d610cc1e7829704a60dcc4068207027a03ac212920e901b486c8518c0a86e70e243c483728f830e243c4830d04d624cc14b479d8282466a3c4c389079e14be0f09837308d0c3e29b8584851b0c3c387924b07120a341e78327062e17642ea886103d22c94007428d861e0e24102828d0dc609cc592979502bd0a3618782050a5e0e241469217011600840af8372851b0c3c102924b051a0c9c007428d8e1e0e2446d878906ee0a340af8791806a008412f4789871209ac14b83cb84be57b48d543b9a29212cc8a8430fa4960e2418783b90796003a1dcc389064e1c343c8430fa4960ee41c480752a463ffc3c4800f0d220c9c8bf83cf01e62034187806921410ee6925807507123d640338789001e1a44193917f01f20c3e8bf83bd06c60f3c172921b06460c3c21f91a70f3a1e948cc81dd0f82539425983b9233e53d48d4865322dd1e261c48273229e1b8c33e8607077a0d8c59289bb1df230b418d97ed0f12438c9b8916e909f220442790ce9067102441985fc9387077c4f445ed8dca17b244fcbf528b51a2e185868b0f3d226638790b90b0a140c34585e10cc6169444f89cb0a2e00ac51648938cc63fba0c8c9a90cce167c01096a106561edc19389c311320f3c1cf954b06463c2442d8191112528ee8af8a70945b133c1bb49c38ca2194cb7049a9864e1c343db9477097e2eba345c6e30bbe5b3c13997e1099226a44cd868b12523c224d4c2730bbe1b8c76c97e120fe3e841f18f0893430ac48b046f18dbe1bc437c90692b2e177c139953b1db20f8c7d0496b8d6a6032499c25f2bda59ea016c4e50e1600b2106c66109ca290c1e3820c92231b1419e833f1192145c8cd8146800b001449982b320911e461cf83d08d17056c1bb465f948e313a2f6c33f302913ae76c803a846f039c07280270d1e08dc332831b079e0784186980d0cae3dcc718423781ce03943478027046e1be437e83d303c20c341bb980d04d64764a5f84eb0cbd08de3478237092200e42f6839a8c570c8c488448b867a28ea212c48b080610922dcc02712d626947768a2d028d10d621a85f10b725a5c37285010c562a441cf88df001d18ae19e826b045a53dc5eb45b9ad2e10d42f8839f11be5afc35a800f0b72466c13583768b7305043c84595adae3ab221ac5f1086a1b8c813802706163e4c2c2443584e61b8c2f38379067a1b1476c90270b72326cb5f9697143e165446489a9153e266c21a89c3212116e613986e30bce0de419e86c51db2009c54389a10a2a145c4d48147121e0f8cb5f8a9f0c56213c34585b892d70c2c4b5879e8d6b30b435a88f8952323248cd49ad82b2296a1e5c6770dc619f413983cb13421454516837900760f8c4d64a87ae8a1b8c33e8a5f0e7e362a52fc2730dc6021c205837905261b14b3d4a2d867e04845164a4b985218c46254a3d997e18b465d425184a23ab48178e229477091c74348f98a0623e251bd6d91d6128b6139966e942f017c12f49d3a76221c24e8c50b007502be6478cce80e302bc03849cb840a0f3a4e1c201258e22b428b89d10af926ee13986e3079e2c94bca960a93531b8c2f38b2713430de436288c8906303ac2d4842b106258c43628a5e8cfb0cf433e48e58222299230bc6170cad231601383828b575e34111438387065e1c2f8813b0c7a0e0c105870f01420e7c03285539e4e0d2425e84e70f9e079c46244d38cbe232406f438382760e0c26985438e1a3032269c63909a6161c2a144d39a02134c72b438382763e24317863d0c7217c403283831342154c5f143838c720e0c31c85ab2ca20bba2d5c5ab09f923164cd83d48b57161c6214417a25e0192121c7d1270504ee2f880270276105c2d5863916d6239429b823b027616ac12184170c5e18f45b591cd118a26a42c48dab075e39124d4cbb51742153c26b8bb0918b36bc1d789ba8b57105c121813b0c7218bc2d58e411a022eec368833114962c422d5c907118a5bcc71f8bb90662292c5874417827614dc31c84170b56272a472c9c31b6116ae31789a904f2394a20bc243027614dc2d5862f0476231420b91cc918b241c67f4243ad0604ec31c862f0c7a325c64a8359190104ee29b823b048618e431e88c511ca162c7c38ba516d6135c09d91cc91cb18bc89048c593a618f431c862f118a431c1d78bf0918b14dc13c86610a6e162c2c18ba9179e4cd42d284e50e1602841438a17080a302a121d6830c7218bc85e8537048609e638588c511ca3c0c34085e704f25dfa511c51900be4e740a349fb8666472a4f5d04b2bd9274e2c58b950a6e08ec317863913a627ac8e6863d0b56105c5cc8359171927ae5b38b73120e2dd24e9cb5516c2241c5b145378a6e57c45f385372be2274c2718dad075635724e9c5372be2)))) (q (q (ReplayFast.packedGroup 6 0x21d41a48e7b06863ad4bb688611a5a20ec1058b41029a1e841858d372fc60a14145871320e50d2641d88610e1e3bb48838405069202d43c64875912620ea430c0d91075216e0138cba8f43082c1cf8d370386041c3d0941090ab14044d690b4909f03dc9d04847ac5232323f7ce591ac60eac6d9443d80a25014a7991f28173110c05c9763087a222c01b8161139d1bce51e8cb4831332642c38cac800b062400286f28c07008c5e045b98dd2052446283948a17024c9ef4487892a121a269c5690b610fcead280270322391cad280270322180c7d080272b4a0644372850b0cc617841f9961521f508de642831b064e1b9428083b5046e266c2158547209e0564a4984c309a508de2808389046e16bc4b440d98b7203622ebc14b0996175a06cc389004e064401780d902be603459287ee8b730e2418585b8901b185c2bb475d8eba388c0a480650cc65184af88f0900c636645d589d7049623f23aecd531c4a1d741d98cf28f83140436e843ba80e145c203843b13c91e762ef86db24e51d76bb78e0c8d6b380c3ae86b519d51e26b048f0906ca216a3aec1492492380235ac3b31a9519f611d95f08c571c1435545c998b20904600421d8a0a1af428086c102aa5b1c28386c50dde146c37c821d2b2d14460dc83a686af0ec48f185d0858f389c6d183ab1aa9093e333835707e6093c2488f092be2131442d94d50d59093e1ab82c70d5a193cab6840922be093c4ec85a1129109768bf916f1ffe443c7e690e2849f199c1ab85a1058e51dc356864f07e61c14ab68681049e17fc031809d12062fd4aef840916ba533c911814914763842127c66706ae0b1c356864f0bfe55b42d095c10812457c127424d84ba093401d42c7abe2092c163857511690b1e33385e10bfe199c1f9809d0b921bec16385108b931a742e445e982be240c0ae45c98cce1722288c5790a223e822e4c5e12fdd0b1e19385732be2199c1ab890b0d52193c163809d2ada0f94013898b27b20e9c7d0813d037d16861ab809d0cce1c2ca3b86a925ca1314327956d0bfe4e1c03185a10ae62394b1145a1a2b615e4125850e849f577c28188b5049e24fa2a5d1550a4642321abd5f104963c2425c93870a060d5c45a95de89c71b1c116812f137d0d5e2f0809d09c60d5c38588a110e90d5e25c8f09270e199c2f085a128e617241f2809d2be2007436481350786457c271897700c608ec2c681f32fe6240c2f4862b0cda1a7c4858357042a152c33e8bf90e4a2fea33ec6292d2d152e2a5834b0f52474c33e87030abe314a2a5c54b17f119f65578aa107662a8a315d5f10bc2199c53d96150c5517a60f982ab0bd218aea41869f29a619622f4c135047629ec1ab866d0bd20d2cb4145e98f52474c3818bde8b93168404e915f09c6172434288751749172678495f10bc225dc33386590d5658cc38685c9137e5fcc72387f28b431784c2044e389723c249c385e10b4e6104b91443580da025425692ac886730dc834429b8be21ba405081490c7a0a6c21988b9045e168418e8503152110ce2f886810cc21ba40a488c51e060a6c35e95c50286050409e839508661884b518229045e1894965829288671a04ae281411e060a6c8fb84330c49060ea3985170a36141c0c14433845e22b21e5cf5b0ada3c321b2c4330796109402f80210df659fc1b243cb8796026c33388328797457c1148027079510ce11482a929aa1a1449a44258452009c12f40e9a77a03a4a6943ef84824f821cec42f0dc22792168c5350a7a08b202dc05b29e64a9416891f286e712748fe875c869f03cc7cd4323894a124c423430d8fa2574a180c7550fba14a425988b322ad0b4e7268cfd075e36b214bd7970e2a587c347428dab0226641468ec902ea3bc2146c999177e3b8212ccb3515960ebc576425791a22c62128c5c31631089e43689f48403155422441c5838e270c0e241f381aa4f720f7ca2703e207bc6cd40b9887e10f406b907080eb052405c924900ea089c35a8376827f112c0a388e71be902e60a48201032204fcb3480750cd2089c13981f3017219ec135850f290e04f4456896b109e195a05cc0750172112c21e919883e751cc113413f840259a403a8273027e0a0413e95232fd2292c624413f840259a403a822704d651cc50b913b061a140cb5186b50afa508c15040b980ea084c88780b91792096409f81f2840309cc924800e83d712fc34741918712021c1288ef324b2052404381910e1e08040f58667069e58220f5c389010e06447f382568323492c1c4807503d60c040c841eba4960e240f542018712021c12882011fce0a54193825786162262128c08720560524043838904020c2c1c4808704023f9c128832711310946043820104de0e244e582510cce29cc46b8b2884a30e241008fe711310806925838900ea26a40f5c2511cd5021e1c481eb051a0c2c10080871de623240a3812106ed021e1c4828d03d60c2c100870f249609bc12b8087050209f40a389cb09c6048c20f8ded0b09095e0f5828d04e609bc13583890616080438788db142e138c12b8855040a2bf41c4830b24961612100c5170a361af4283840b0cfa462a0f5c28d0402021c1c481eb2e8a09cc473908883d70a341008389040e07ac18d828106ee30b4c1b8c2b2692120a0f5c1eb07120a3410085e9040d07ae1c4828d0402) (q (ReplayFast.packedGroup 6 0x73c0418fd7011e147449a8881229a03b4033803f229e171c0bc807f25ba1c9c3968755104a1de41d6829d26ce537c865819b239e422a041c881229a040c08381051e6a450c87b83bf039e020c8a7407f8b8e05e499092dc801300243a48fd68013002479a914f00fe22048a680d3069e451c0fd905302ee42a482291490a7600aa0fdc34f228e090c06780d700fe03540fd90f7111a450c0048f35229e24d4440914d1e3623ac3938731055e1f443ff9141262e454c3298f2922950d3e12180cf01ae01fc06a81fb21ee22348a180091e6a453c49a8881229a14cc78d88eb0e620abc3ff9141262e454c329834f094a452a299c243019e035c03f80d503f643dc44680091e6a453c440914d01a6414c0bb90450056048429e853b0a6a4cb452b87932291090e440849f229907ee0048f35007e453c03f8935110245342e392dd02f21ca439687310e6a1de43ff829d219607ec8a38243092a19ca121c9351102453407680d32b92029c26c9045094a240a0fdc0091e6a453c01f893525ba1cc43ff87290e6a22048a685c700fe034c24e93b306465724485419591ae4112004d14f00fe24d4440914d01da034c081810b1fae43dc2e38009228e12740fd819b034a067c82290cb11ae06548a58569094a090cae941fb82063f5c440914d0012451c24e914f021643dc2e3810d228624d407693b30e7a1ffc34c84de801300248a4810d228601fc49a8881229a035c1f1846f2faa10e429986130d321ab43ae400982063f5c047810b21ee04348a1914f00fe22048a680ed019e1f0c8a38057001212548a583e50ade0ec43ad85692196067c0e581fb030e046408f80e3211614f479741fb894e01b42e387710eda1d9c3ff87450ee623bc18381fa801322048a684a7021643dc0818fd7229e01fc49a80d310f61fe43fb92ab0fd61cd4ae490450ce2002420d851d0a4a00ac845467182063f5c08590f72b92411407680d3014e19c40cd819f0ad21f260ca90ca8f87042c87b81031fae24d4440914d093a012c43d87f90fae21c23cac58909b11e4e8a1912300864b7cad94675a19619ce112914a8ce303b406995c9014e3cac48545e98a3a25f22bac107052901fe440914d22a201fc1b9c5c1229d0d3e49a8881229a03b45458699296101fe8a8857522921d247eb807f21ee042c13184872295098e0858f35007e098c440914d095224d4a9581112286042c79a808f00da22048a684a9126a03b406b80d3019e1274329864f228e45041f2938705c20d3c3c992b10f2a1cac3a0927d0086075c8458063219604a42f4434f855e0b84036829f2942086c89189bf0b360d3c0eb81db219604a4845407f811e01b4440914d095224d407681d100fe1f2495683731e6a043434c914280ff098c440914d095224d43388f35021a450c170914100fe1fe43fb92ab0fd6194c8a583e1092a25f43e184850a52432c2b48199211519c6440914d095224d407683730ff2127c26c4373807e24d439588e484c722048a684a9126a03b4131914b07c212544704263a2a624fc8a1810d1e6a044487b806d126a22048a680d312920dcc42287f90fea1cac4b482191e3619d4131898d02e6147441d4373927e450c08890f703a2043479a8881229a12a449a80ed01ae19c43398373228e25a4408859d0ad24e1a4b4c93501a64aac39590671eba3c6c28e908b02e620ea4a4cf35007e43dc0478881229a24d4035872711c924fe047806d1102453449a80ed05ce407c09987f4911714848a74749820e040c14a40439e6a010c8914575a2a21d2449f914b0aea3f5c083888a8aeb45443a4893f229615d479a810d1117450c17382e11116454a2bac881229a12a44a49143022215d24a4c93500fe1fe42cdc72b151515d649f914b018e22048a684a9126a03b487b89490e4e1cb439882190ef21ffc26e91f70ad2166c2ce851d0ce62fd48a98613229e15d4484819f2195252687b803f126a239249fc881229a12a449a88170ff21cac1729143020e04440868fd721ee3cd401f88e5a5ba453a40bc9351102453407684d9092a3f5c0838eff22851d26440914d22a212a40068fd70206041c082914300fe3cd487b8881229a24d4076887500ce1fe43fa872b00d6000c03e407f926a220477f914c801b22048a69151095224d4076808f001a422c03481db104a1d243fa881709b212548a591f70ad2166c291914e801b22048a69151095224d407680d701aa033c00690f702162bac79a9143007e01fc39887ff1dfd121e79a803f11024534254893524e100360478881229a454425488e50a3a24fc3e8806b001a2524243914a9293019c79a8089241924fe49a8881229a03b439387f509b2127424a9147229648348a7846f1e6a00fc95c48e5a2a207440478881229a12a449a80ed127e2094b9e87f50ad2136424a88e4927f07b449a888100ce3cd404485d3138d24d6440914d08ca453a485d0451207235c8a548e5a3ee452a46dc1a524f660ca46bc19b033e432c0918fb691a3583486548b391d62266157888b8ca64502440c10f022a0a5243ac179229d21862b9819890b7496c8a5483b805641123d0d0f71e6a26340b9927720891e3633e91cc8e271ea491e440591ce4a9a145cd8f05163b0a1fac6f9074a02b49898a4485170a2c6f043499066457a145c28b2f0e20ea145c3f510b6) (ReplayFast.packedGroup 6 0x66c39d91408153127402580f50ff21fdc3eb873501520aac1579141084a17c4200407f80fe13fa055c49d128d01fe03f97e303ca04a404c88751e6a00048a78175208a014c013808b122229ba03fc07f208a05d48a7407f90ea3cd400080530242022c03f93ef1e5e501c20180a1080901fe43a8f350002014c04580270242051c03f914903da4544aef80ab23ca144c8a6914f0ba6171429080cb209e14c41e794110905032e0b08e5b24920524b5c8eb081570484a038ef502c101fe237806b8a2a501c7799720801b023c15486530556454c05282f30f0500263988a8a8003033c06980090d7e043487b80011fae040c79a806b033600340b987a1208a0cdc02c813e801b00047eb81031e6a019c083914300fe454408690f703a222048a685c5001a12a4004893501da034c97b87270e5a1cc43bc87ff295207f442290cb060e3daa035c00101963f5a000c07f22a2043487b8881229a1714254893501da023c12184d90fee1fd43fd87350ef204447d980a70002012401f806b22463cd41439143060a02aa088c111208a043487b800d01a6066c0cf87c8822322048a6807f22a2043487b85c5095224d40768047034a04cc8a381112e82029a088c00d1102453406b849503ad043600480d701a6035444181111fae450c29a810d0e6e034c06a80d711063f5c0858f35001a22048a6941f215e451c0ebd38722950436086904501a6035406b88831fae042c79a89350e563c6c0cac177229d0436006807f22a21e1486581d70012043411580d301aa035c4418fd7011e042c79a803f0222450c440914d00fe4544254893515163cf439482e705c21cd48a991410552194c15590af2295043606980d501ae220c7eb808f02163cd401f8111228622048a6807f22a212a449a912315163cf4159872905ce0b8439a9153228242bc329914a801b01fc00486c50ad215e4006819b0012034ca14400d9102453403f915106e6043487b810b01963f5c03f9151032a031c00684872292098c8a541959102453403f91510952032c7eb810d21ee042c088914305ca07ea099c49d2e824eca086c07f22a222048a680cb1fae04cc7d983bf2286043479a8909229d04ce03f915103a222048a685c5011e12a449a80ed0ee61df410c87ff0b3a1364380849522a6452c32982eb001a20940369148819722048a6807f22a203b40818107020a3cd48a190f700ce17141e783bf05ca3ecc3b981330ba6267203fc07f2eaa521c8a781951e6a040c7eb800906ee43dc06980cb0336067ca1490ca81970eb40ca8f3502063f5c1bb90f7039e22048a68c310efa1ffc065853307c60f948a4914b092a21ea065c881229a0eb41bb90f7039e171c0ca8f3502063f5c086914301964f1a299c1031fae002435f86c5019e01240239123208a049477443ad86ee43dc03f80090d861afc069816f0052422a0cac37721ee22048a680d300ee14cc309908b039a453c2e383ad0e5a1cc43bc87ff26ce19cc8a581950aea3f5a0cac1a5032919ce440914d094a205a338c525115d184e03f800902563cba299c37700fe002436186bf01a600a44c6437780fe002436186bf01a6042c79a853306ee451c06780d701aa22348a180d311063f5c0858f3500121afc36289351102453478d8727258a184c24a914b07ca1d6c86580cb105e068c822812500c200ec52b8235224652848a0453585560acc29a4613926a3c6c39487350012035447595b3055614d61579123228208ac1544377819e035c06a888d2286034c4418fd702163cd400486bf0d8a24d4440914d01da12741bb90cb0a6a4fcc47581a305560acc8229123024a017c52b895707b617c4ab5453581a6042c79a807f00121b0c35f85338052414a1bbc0d301aa035c4418fd71102453424e80cf111a450c0858f35126a032c475834f869e453a065c0090d7e1b1406a853480ff0024440914d0a3a01fc8a380cb06ee3cd494f87270e5a1cc43ee87550fa21de43ff8901229214ec8a7908b1b22432c9b981d9025e411429990f70f0a15a42b995d3229514ce2e393670646066cb06914a86ef032c03f91470a3a24d4440914d01da040c08583771fae43dc8a4853b229e422c2e381cd11b641142998737100e1582299c881229a4ecc0cd819f2bba432a065c0cb021643dc1bb91490a7613fe8a7816f21150dde03f914702063f5c0258881229a127428e89010fbe1fac39a86708197147403f91471102453479a80cb229201143d140cb8a76414a03fc51d1102453403f80cb0192129c2529149229614ec8a7908b06ee14cc79a905309fd14ce49a810d021611bc1e787f289ff002435f86c5126a22048a680d701a603540678f350a6643dc441888d1fae450c01f869909fe14d615582af076a4502299cf35110245342e383ad0e4e1cb43aa8779105636449b3811920ae432a1d6cf35126a4bda041c7d50ac101fe28e89351102453406b80d5019e020c7eb807f21ee042c4468f3522860b948a781fb03aa0764865908b0a7645241a78f1b0e4e1f742fb897d07b61d6c8a5434f82ee508c82241fb9e6a00fc047893501da280203fc1ed00fe3cd40868057079e453c03f8f35021a450c1df82e5039e020c7eb808f0a3a002449a8881229a034c06785c703f605d40b79045211614ec93b914911ce01b41ed88ba83f7023c435900c80ff))) (q (ReplayFast.packedGroup 6 0x5ac8a884bd09e6068c28e85b111b25fca0d1c00912fa01fc3f38fd70e6253cc7a193e3228505ae1f080090a42202403f90f701663f5a0b4d4630ac904fe00080612e4607cc27684ef13aa12fc15e407f88aa01fa088c4550a4a01fe9988f1a80872c7400dc6cd1641002603f90f70012453400d8f35229e414c0bb9045306e4d9437280430222140448c9308822301fc87b8009229a006c79a9053229e05dc822983726ca1b94021800103c2048408881b90b9e172c28089190a8229fc42983528223083c00a88a4808700248a6807f21ee04442e591510b7a04fc8a1801b1e6a414c8a78177208a60dc28e936500863f5c07780671de65e9417281688223000403f90f70012453400d8f3520a607848a78177208a04fc0b5983726ca1b94088416b89ca085caa5870d07a104fe00d8f3500fe43dc82981e100124534000813f09ca1a94353821123b6085a09fc07f21ee006c79a9053229e05dc82298370012453409f85cb113905a61a7857923ee432c4aa914a827f01fc87b801b1e6a414c8a78177208a60dc9b286e500124534088cef3123238ca054c0270322058a00dc009229a479405490451136014c238802722920284063807f21ee06ac865914707ba01b48a780431fae012c0478009229a466ca0394870436481cc1b91512116272408f801a818f051c05dc1270a2902a6004914d23ca52ba021c07f21ee010c0db9045015204fa05bd3d9052502a603f90f7008606dc00493a52299010e03f90f726ae0442004c16b001201fc87b80b7000205ac03f90f702d202a410781a70176031c38783bd00124d5c0d191490556563416782cd22864be402140a982d600249ab807f015243da0d3c16b001201fc87b80b7000201fc87b800902d605a410293571e6a03ec38783bd03464524253806d059e563489182c5059a069a0b4c16b03464524036800900fe43dc0008211042607240ef81e3077a432c8a8809102d21c7c9f482ab1482450a0b4c07f21ee00040b582110153078484580091e6a05a4054416b801201fc87b81b7208a05ac09f41d5898a452a0d3d14324ca45020b5c00900fe43dc0db9045034e422c0b5914e834f002403f90f7036e2694004952300fe43dc0f081b7012e081c0b141a3801201fc87b81a32a4611bc059851a8347002403f90f7022304fc054c0b32089003602c81b7272e00549154009801a00248298f34801301fc87b80a903c645440ef90cb01ce00348458009228e3f5c00080570116453c221846f0a464524aef9387229612547b840a9801a422c0548009228e3f5c03f90f7229e414c0b58f35208a485c221846f2292149405080cf00d203d404781d90222454448991531e6e258c95590668223452407a808f0b8204443c3914b092a4e9a088d1531e6e1a4c25b400d801a01fc87b81e102c63bcc296400d80fe43dc0f08009228e0004088815d24ee0084822800d229e05dc0cacf35026711bc045400d9fae01fc87b81e1022249dc82280472fc6432c0d180a902ba00bc06780210a3a03d42668001229201b4006914b26fa110c0458450801b01fc87b81e124ee411402397e32196068c0ae8119006a075493f914105ea0032088c0a11fae00248a380a9022204cc0cd9045008e17b428e807f21ee0784537833d032a0f8c202914f00ae05dc79a4195814200048a4844f26fa452c48780571e6a50e479b816185f213149a6413f832a3cd2099d0450bda0d8c03f90f703c2000410783bd14de282c19e90cb03464b9c8a097ed0cca20f2098cf35007e018428e84cd07ce0fa41f283e32f9e452c8a484512a9a48aa088c009228e01847eb80a10292043401c83e707d20f941f197cf229645249158495089e4a5c8cd8df2821b018420241078a3a5ac41f1914b26fa4522065c09d00c2038a054d1430012451c7eb80f5011e0004013829500ae453cbaf828f0d3211bc8a4806d094e02a4845816b208a144c0658147006a048c20490cb1266074c15582e524c5032e03f90f70012451c8a7816b208a11bc8a484a700da1a640508fd70356432c0e982e9228208a409840a98012451c000975f081201fc87b81e10012451c14a80012ebe11bc8a484a722861a64147805701523f5c07a80cb0422083c2de83bd1dfe1ff43d29403062245041558424819701fc87b8009228e009c14a80012ebe0a3c05080cb03c226940af80350261040e07a88c3014d032e2378057306e48ac28995f905a204c2054c00108865d7a02acf350033119c8a7400988b63f5c24e804b0032015400480a9013a452c1ef83fa81533cd424e804b00fe43dc06782692a561ca439a85892765002600c8f351fae1f6c004405580323cd48a18fd70b36127439b87ed0ff2209c50382af22a6450432989a7229500667eb849d009602a400f805500a6448c82285f50196450cad981a70e6e00641c540cb893a012c03f90f7019e032c24e80f500fe43dc39b87f9276613640cd81a30b7a0dfc86540a980fe43dc05080a9019e3f5c14391230bea127402580cb093a03d439b87f90f2a4eca067c4ab0952454c489915081971f5c20040a9804e3f5c24e83f701ea450c14786990152432c06584db0fee1cd49d9819b1825032e25384a5095245248a5925b22a102a634c849d01ea01fc87b800101520f5c50384df09b6452c8a985bd0952454421b8df905fa) (q (ReplayFast.packedGroup 6 0x6dc87b81b12196072c00685bd0012066c07f81f90eee201c8a785d3089a073484581e9005614742b0405580263f5c02c8001032a004c7eb81b721ee06c486581cb001a16f4004819b229a03fc0fc87770e564bdc00c914c802700340cd85bd00d6451c0098f3500aa43dc08f914d003204c607780091e3604fc39691510ef23afa08fc05521ee004c79a806b228e0184006914f01de066c2de8009000204348a484551e361cb43bc81cf03f1043623684bb187a457c278405580263cd401f806b228e01840cd800d001206ac865810d21164d94c1b851d2ab2047c8a6813100aa07cc24a914b013a0ec442a405580aa453208fc0ef00ce16f400485cb23c645448a7914b00fe25542b6914905be21f425d8878821b00240e9810d0b9645448a78b8b0eae1da477285690ada478c8a5410d9e6a16f48a680f383a600fc077800908d207cc78d84950e4e1cc48a587670ffe3b942b493870d12128c8a9869309b9004e035914703360034004914f01e6068c8a6813321ee06ac90b90cb088611bc8a480a1094e0434845852503a6047c0099215210a0b7c9be8f3703aa21e2086d21726ca60dc201810c8267068c8a6800d00d6451c0798001229e018404f819b0b7a00240f685d30bb230cc37d870b0386026409181e70266452422684a7039a422c01592770fe224e40a48085051507360e686a10a4a05ac3b9413380c204ca0d1c06b23ca451a0c5d15305ce450a079c0f5014f47948a6406b813e0034004800100d603d407780f301e2453479a914321ee080c90b828709c2448c44a80a10bea3f4418995f1155101ae8a783f7014e01ac84540a78096066c00685bd0012062c2928523229245440d181ab21ee1a843ba8735014e126442d41a3a196047c0e9804b0336128405387330ece061c2b491f70ad6452a0c5c00d0616012c0cd8009040a1f8c39c81fb2766029c8a4914d0932452c8fb85690346432c0e9818a834712ec0cd800d0002496c0d581b322a243dc39087e5034613c2102c19b001a16f400492110ef2364435090cb035643da0fdc3dd088e012c2de8009132e272420d897d229a454406484b52296172c8a990f7278e0aac03c8899228507ce78d80ef27e1075e16f80ea81033cd4004808082d71f743aa841b002e054209fc0ff00123c6c394872d0e6a1de4a5c829d0ce9041e000849d00874d7c7eb400d801204fc8a6914f008611940068afa819714742918439098e4542006c00d229205ac1f1813f229a041c79a914f0086032c8458465001200042e385c121ee454426381e30872147411590cb1b2248443968f1b1fae06dc108416b820e3cd409f914d229e010c00691490196422c2328009228e521c94f87270eaa05ac2e381f321ee1474121416b80124a7c39887ff0e5a1f542b083230a3a075a083c043000260aa065d14f027e4534232914f027e4534021800d2292032c8a885c10409032ea109487243d0036021914f027e45340048001089a07ec28e85010432048410385c70b8243dc8a8921703c600349b2853d1e6a3f5c439821102d600fc03f819b0282451c083914b11ce032a10cc21903f614748a7813f229a010c000908b04a260ac79a4251801254e4338921121ee090e6c88785219508660fd851d229e04fc8a684a70826010c00480012a3a086484585490b5e16b407582df0ed643dc90b8f3501f6539c865822b8356577210cd48700c254740fd8043229e04fc8a682070b8e43dc90b800d26ca3f5c0988404840f453c09f914d089a010c102c00915f507ee8a7813f229a113402181fd0d6907ce2e385c121ee4544263920482d72404025849d13a5010e8a7813f229a00240f9840903f60814237816b008610b410385c70b8243dcbc99150840f2cb45998639029204ec14d852a8087453c0048c0b0066010c07391510056148c845416ba40205ac019889e840b453c09f914d001245240fe8b071632135458f93152302010a0fec5210a4a45446a8908a83f704fc0f984030812144c03080a10886453c8a680090002147494b8205040e452423d84a7004e051c61581190246422c2a48a75219607ec0e981fd210a452c79b8085237e3efc2cb4207800251047eb851d088600242378f351e361cb43ea85650ac2052409d85c70b82382c87b9151042a19948f74205a52e04fc0f98409229e4534004820508f65c3421581fb040e452c24a8fd7016643dc2e389bc840f4a5c050800123ee14248a68009052a0c648fc901322a5081609e92970a3a04fc0f98403081201840508443229e4534004800108de24e48a481fb03fa452c1028a1f091a03ac18c8085165e2cfa102c491237e039c52d92770a9107f6004897d092a1f8c7eb87d5016615842e390f683f72c34589862f161d07ce8a7914d0012451ca43847523ee452c2498b0b0b8e170487b915103c6131ca0385b2810b02148b28b3a810b18bc04241d7a41a452a09fc13f280e521c0b541a388e23cd20b5c0090b622c5c8a8413f801200042898e1f229e452409f844308e6100c0b591e3097213cc0d181a701ca075c8a895df14ca079487b91eb04a1075e0e48f35229e1d6c86581e303d243dc84580f70c81069e34880a122920004075859705be454c79b84b50cf1068e28e85250a42422c8a881e92fe505ae09f84731e6a110c0008e1f2292453c28980612296) (ReplayFast.packedGroup 6 0x12a407790f702c2454c0ee850a80af005c006904501e6046c845811d21960464041914d00120a1c8a1869903ca30b40ae929702922d1200bc00d208a03cc08d908b023a432c0f28099023202ac041809f0002448c1498057002e0aac7e882b322860bd41968dc1185a057488e8236802f0a4c006904501e60474865811b2116005c055914d01ea011c052873725563704221846f229230b428e85f681e7453424f914d01ea00348228047001252ca054c44d01524522055d14d228e116c8a691470012003482293b30e6e1d3c07a94ad002e02aa041d14d01ea003482280470012453c041914708b24ecc0558737002e4dd2041d14f0d2245340069045008e020c8a58495094a119408140838106003405dd47323ed020e8a78691229a03d40069045008e452422684a7020612548a5809d07ca02ec87b80a7010615bc28b4083a29a4524253914f089a1a4400491510b82233426e8f350fea0c048459637010502ee253800d208a011c2268103092a452c07a80090b8e23bc3fd877903f20a740e880ba81df003482281a50b8a04c205dd0cb0eb64542054c443241a029e00689a4810707840548c348103003482298330eae1cd424d95c880ff47dc8a4405b80120be48a1805581fa4cda029c00d208a047425980090a42203c2b491e3228e01164e497172959010e34988cc807f028400084dd1dfe1a4c8a182d722a500ae0069045001207a40f181e7211643dc865819d0d41006e0cd935680274a7c9828322801b003400d803f229200ac8458013280e1454a4398370ba607a491f4013807e452400d91470976004ca0385150d7a1b147a488151e6a110c0228080802700fc8a484bb0036004c02194070871010e01f91490036253a009c7290efe00fc8a4801b228e004c0068001088611c42728f3526be48940228fd700860f6c1f584292296126472783fc808700fc8a480a108e200ac845812100861b1435f8a570525010e01f91490002004c006935f1fae1cb43bc802b211616f4004804321ee0a748e790ca808760dc9b2853f06f100ae015801b017500ae00d9147229e117c009807f2196010c01580531e6900ae87b801b228e453c009800d0b7a0024000802b00b5010e00d914700260034000808322a2172c8a6810700a63cd402a804280a7014c0138146810701fc865914f001a16f4004852310162e2a03fc01b00fe521c3c2407f80fe45448a78523007e452400d9147001a16f400490f70ba6029c79a805b01061cb2053c471280e1ad203fc01b002615c428a405b808a4b7201fc01b228e453c009800d0b7a00242238515024e00fc84585252f5620143ee8755060225f46c8915111a2452a01fc01b0a2a049ca03914707ba453c2238009306e43dc4048f2f22a100ae3968779053a010a00dd14f002600342de80090056452400d914d28863f5c01f914b00b6029c79a8f1b00fe1cb429085250ef2454484585cb03d243dc14e948b2195029e00d80a680b700ac8a48453229d00fe00d914d005645248a791e51e6a115400d914d23ca3cd400994431fae00ac8a480091e361cb43bc87d5229e004c00685bd00125eac2b0908b0a3a1484090983722a2583401f404f9f4257c200dc02b003500fe865829d21ed006e8a4914f089a129c009800d0b7a000401f83e5229651047eb80f5092a13643fc801b255617a201fc03f003745248a7844d094e00342de800903fa1ad42b09225081220143ee801b084100fe2899149229e1134266800d0b7a002428e8561100a1f744be914b007e168c8df403fabf2174a015c06100020654015914d08da144c2da978f0dc212ec0308001187a13c40508972805700ac7eb803f00ee013c1f1914f001a16f400484671e361cc43ff8055092a452c04e84c123ee016c466869101de1a4c8a940ef899a0f8c2de80011dfe450c17c80eb131216dc524829280b7000425484ab22a2454c2d185a70d1a110202ac009229e119c78d87310ffe1cb43bc80ef002600342de84d9095212ac252915122a6452cb06809d1166432c8a1829d019e43da027c0130002010c090908b0246432c0e9809100d200bc1f1914f001a16f40048001009e110c237846d1e6a45340778f1b01e61c9c0cf875521ee2e2c6c891510a3a078c263941901d6454c16f93da809f048484581232196074c08c914f001a16f400480cb02a21d6490887770e5a0a7487b92171e6a11ac78d402b80024d7c009d14f001a004c7eb80090056451c027914d036e43dc0d890cb039616f40cd80ff03f21ddc3be87ff25561dcc22c805b00aa4524480851d03f9015602a91f709b2124c8a5405b8056521a02ac4ab094a454c8a5865327ae4502027c02b228e004c7eb81b721ee06c486581cb001a066c2de8009009e3cd407b81f90eee1cac977404f80263f5c02c800d0002013c25d8471251a56dc278404fa29200ac8a383dd229e111c0098fd7036e43dc0d890cb039606f402c819b001a0024000928d009e50148f9880922a1013e15585bd0012450c07e81f90eee4aac3c089c922a2016c8f99123058a013c8a0821f273d00ae0098fd7036e43dc0d890cb039601640cd800d000200ac086805500d7479479a4055a29216f400480f703f21ddc3bc872b00aa448c0c28455229d0156bb88a590586016c8a1914107723d1a015d14d00aa452425380131fae))))) (q (q (q (ReplayFast.packedGroup 6 0x2c033908b00f20034822811b008a452c25781d1012a00243f080f700d501e628e852900f1019e01591e51e6a025c865809903ca453c07b8067008a452c00584af03a2025400480010b86020c0eb884e812f3cd40069045008a452c48e800a80f35e3c8a4405ba29e00ac00581d1001a41142e1806b00ab0104023d2dd25824d9a015c00d208a066c0d294431fad002e022914b001a41148a8914f001612b42529149229a00ac0238f3500824b74393875500aa451c236942107c6422c065983280ab4544022914b001612948a684b122a600ac8a7800d208a011c79a804125ba1cb43bc87290efe1c9c96280c9094600041ef83fb093212047eb884b012e432c0f38a6b01d6052c8a0805b2286066ca50965b2245011e8a880452296002c2569149094a4534006847123ca451c023853b0161011e0069045008a452c004908b0236548c0678fd68057453c2358f3523ca117c8a3400ba29e002c23581071e69002e0239153039e453c8a880452296025400690450002002c79a804101ee4b7408187290e5a0b9417587350ef2450c53580790056079c7eb85c721960afc8a6819d0e9a5dc48a3400b808e454c8a79151008a452c00690450002029c005805505ca0bac8a18a6b050e079c89190cb023a067405d91e5228e17d41ef888907fe1f6c3a940bb801a41148a8804722a60004053800b00aa0bac53581e72196067408e81e92116073c8a78009229a005c2e387c51fae07348a380f32291002e8a88045229601a4005806d2116452405d914d002e3f5c0799147092603ba05dc06d229201a4845853b001a259423880b1aa424eba053d151099603fc07880fd229a3f5c8a186a3087a53b202ad151008e454c26581cf229e01148a58095001a411400087410e8e209439a87a50ee601e47eb809700a201540cd819d0162432c15581e701d60be494d914280ab073c022914b012a1d0439a88250ee601e47eb92ad0fae00249d08055186216f48a1914d14f211cc05d914680f3073c00690450012069400b943700aa07dc1559143077a01e2023c1cf229e01148a58095001a411417980bf228e029c7eb804701e2005c084806b0207019c0814109801a41140538fd7034a03c405f914705e6073c8a79151008a452c04a8443020e3cd40338455255a452450e94212115041e22180bf228e03d6000835c814f02fc8a3914f01ea041c0538f34820f0174000846708aa45348a4810d288503d617981cf229e01148a58095001a411407a8f3500ce010407b8103a4be4b7207ac0bf228e0bcc8a79151000203cc8a4806d01ea453425e9771288611cc1d282e323e613ba07ac1cf008a452c04a8009000203fc2e380a9274103ce237952281df01148a583df001a4114026800907f61f4c3ec87d10ea2121409c856903360674b1790ca819f1264ac240bf801a5d2205dc04522960f7c006904507fe17d49ec91228157003428d40a78886548a00bc00d208a069400b409f8142000434c8693228605fc8a9407f91ee16c203dc0e5229a3cd407d80670002076414a80cf112a3d8c8a04053a2ae14a43af87e72799011600680bb01563f5c029805100024a1c05f9151229e452429083b9001a411403f90cb023a00240cd8045228e029caea914d0b82203c2b486891e6e189458e4053817e454403f90cb01563f5c8a7847f00023cd403d80f501f203dc8a6914321ee12e404f93d922921154077819b0376014c9f193b681df148400494430a6e451c0b489c8817f15bc05bc00d0a2d02a60cd944080ff02ac7eb80010152454403f819b2c1a0084943407f816e45348a780a922a2130c2b99387228e00348228009017e422c08d94ad0e961f744cb807e817f02a44309150815302dc8a680ab1fae453c23f800d208a00242e080f50206041c0d690f703a202fc07f81f90eee1d6440389df2116079409480a901de027400080f301d5041e0558fd708fe02dc8a6935701e9040e0558fd708fe02dc8a6801b01eb3cd407d807a816f02dc006947281e70b7c028934900760aac151821b2036450414f978b00b502fe2e1800907b60f941f591472292111c29080be816f02ac7eb80b722a212e48a7800911624e1c8fb8491035a451c8a483db21ee111c40440b78ae6079c3ad803724ad02ae00680ab2baa146a055c00d208a06a400b409f813e43dc00080ab08e23cd407c80b7228502ae260920d021213bc385866114e6572c10a835e813f0fac26080f701e23cd47eb847123ce042490c88b880f7453c8a5800d208a3cd4020800900f64534233807d0e4e1cb43ee87d501de02ac04f40ef8b82452c00484c1229214842b040ab801a51cc9c3407b8b1a453c00690451e6a01040048001097201ec27784f3088601f439387dd0156387c8a483b90a42069c21081c91e6e1d0c32982ea8157453c006809fa28e272405d914880f716f42c6914f001a411479a8041001201ec393872d0fba1d543ea89df2116027c8a38461139215842b391490a3a47dc0a4949d014b5c842bc409f801a5752041c00d208a010400484b90976452c8a484550a424cc403e405788d6453a00cc2b305ce1a546a1401780ae0a5402b8f35229a006402b8f350156005c031800d208a03cc08e90cb0132046c845800b0232453407a8047001200040f98f1b092a1cac8a583e5121e1d6c11491512282) (q (ReplayFast.packedGroup 6 0xe94041c71100e5020604180810d6e35ea040c097013e02046c0409f813e18e46bf409f812e027c6bd80a51b0204ec14d862f1af9029604b8080813f020c4b6866710663e2a04bc14924923602041c0831b02029404f8097199a009c3c68c68812f020c0a48d808107027c4b6808301020e343788096814b02946c09249014a36046a68add0aaa359c36e87630a6102966a6855f15b9027e04f8d810102027c6c08d7b1a9a59a431d8d7e813f06846bd40979afa35fc7c8862d0c6a36046bd81551a99020eb34808181020e4c29840818dee01f6384853080f72b549fa8ac680f301e435a90f919e2099c64340798c6618dc3ae406d847614da035c589151d019e2c38ad880b7009c00b4059aa8e5a9202bc5871665014e9448384802f016455f80171582015c0298abc80b32ae42c38abb007e2af402b8ac1002f524455a80171585015e02c907900ad016655888c5156a0ebc561405795862aec06c80171569014e42f863f20562ada028c40928d6013602f80c6808b3f1c7e085291f31010ebf285fe80833bec7a7403f8e1657c4a4185a120d500ae64b85e30056327c01f8f6f0056245c55f855f0eba2444897403f9972245cbba948728e600fc091862f196657c42038fa0807f00aca4395592f0a18bc2048cb28057245cbb98ca5005601046608157008655640c8803f18f5010e64b9773194a00acaf880450cda010c01a85a50d1e03943318aff1fde064a021d773194a00ac66087250b1a57c4b3f8043192d01164a0967f0ae61c5c11480438b5642f2020ccc118c20ecc635402b996600ac63083830c3631ea015c02b15fd00fe1d58c6a80575dcc65289170e1e31b4043401b80b2048c0d88146802f0eac55940138072009412f400d99621bca005d0171e2d0026bf196ef01490006004800d208a01148a5800b21ee005c00d8f350082000422180bf228e11b48a680fb00fa1ca49368013092a3f5c72f819b00ba38541e690ca8027002400d8f350002110c00690450082005c05f914708da453407d807d0e621ffc022914b094a453c00590f709b2136c2e0915103c6027a000c01300020034a364013802e004c21c83ed016d004e000914700363cd400b80452296002425d84c7229a454422e929f00261ad4393858f06190006006904500363cd4020801700120f8c000851d2f1e10e4b62914d0946131c8a99151229e1704021400180363cd400b80010056453401f908b009a3f5c02b800d208a006c79a80091e361c9c3aa9372809b0174033403f802e16d425d80a107c60034822801b1e6a010400590f7008a452c04a800900020784a10934d22a20b7c25781dd007e052c8a180f925e100fe2f396f480570034822801b1e6a010400b800b21ee01148a58009094a03ec234807d0e621ffc015908b03c2508401f837322a100ae004801b1e6a11a40069045008203ec03e87270eaa1cac26680a1002e002c87b80012fb636440ed90cb22a2131c03d8a648037005c055846f01e9005e00b801b001643dc0f0800d134a058a00dcef3016d005e8a4908b133e005c022914b22920f84256801b11ba1d5a00dd08b001a41140049372802f0034822908b023601148a59149095a002c87b8009002e453400d914709323f5c0158f352066014c8a881e30b96013428e97f2809b01349e687e30fce4844398892d2fb500ae0069045023601148a584ad001643dc004805126ae38540cd90cb229e074c2238525295a05ac3a5401ba116005c8a69149001643dc000801b1fae00ac79a847300d645440ed805a80d7172cbd9405ba29e14940069045008a452c00497db0ebe1f9c229897c805701148a580090222453a00dd08b002e4534022914b229212b400590f7001a41140049443035a432c0e9801b2286479479a804101f2453c22a852500fa05ac393401ba88606ec02e9405078e4f8c8fa971e802f0034822811b008a452c8a483e100da002c87b80950012000424a84931fae451c02e8e5f283638540cd90cb03a6005c0809143057e0b248a791412246149490a821f0e39005e0e9800d208a046c8a4800b21ee01148a580170eae1d643b48435030e0b7c2b6915103c6220c265915305ce0bb48a182bf2281005e0e9800d208a4524004899f2fb5002e004800100160744015914d002e03fc2e28fd70036451ca20819b03f21ddc02d800b03a200ac8a685c5001203fc00b8fd70036451c0009441033607e43bb875900ba4a34035858d03da0114006904507c61044a2d85630332422cc19851d029e5d8a02dc02b229a452402d844d229d016e022914b07c24aac015914d00b617da00dc02b002e3f5c005914d0b8a01148a584af03a2002424980131e6a116c07f84d90ff61de400d81f880d7002c015914d0b8a03fc022914b095e0034822844300d6451c02683df09265192035c06b2292110c01580171fae002c8a685c503a20034822800108de453c79a80a900a901ae221802b002e3f5c005914d03a201148a5800900020f840359147229e14842fb87e30ef202a4618406b808a452c1f0800b005645342e280ff095e124c26c87f900b64aac2fb40678976019c95b93a880cf0b8c05a405b9116002a015c0ab00ce422c0069045001601e4c1987590eee00ac004806b017a1a842de805b088601148a5800101023f5cbb884ed09de0c7c25f818a80d7) (ReplayFast.packedGroup 6 0x1024013821505b2102c20185010a2e02a409e8083143e02b203dc03100d601ec05389b8810719a4152901b0bde034434e978880f7501c2048027042a0b6433480a7027602a4152901b0d0a056434e97890a1101ae0188215010500c605382150a021b7492393590df226944f2842b0062091ca7b82d523f2406a018c215280e100c20580272922029c9ad9359134a00bc36e850113ca1bd423786f911fa03f4109922b02465e645d987c70c9e19541be827b006201ec03580c8806328242988b7b03e205aa005c60d001500be018802f01f9056601c80ad8cca17bc05641018cca00c404d80db2a3a04040ab40e38136055a056c2a502ad02968af814700be0292053c50101c60cf419f8eed0642009c07186c3067a0cfc4d28eed0cca1b9410a85010cae197404d82a30076501c3f883e3080625ec039904f0a8e051c265815b14d602b40ac96130cca1b0c32b865d0576029a0acc5a311c5029e265926728460f3c37a8149014e161c3f741578cb22d9432e4117abbe2eca071c0e3134903f601d96e3028d038e372802721fe03f40718665063e3bb407c40e3842a14047f280e30282045a07ec501027a03f428a41178cca3f942258a5714ee051a07ec16702b21b9479d816926b6048caac850d17aa11bc236802f004200d40ab833f004e40ac8fb80fd02e607b452185d90df205fc418951302fa0c4c08b82c3061d05fe137838081fb0cfc01780fd04de1a1a0b9c1590dca3cec09181692ab2059c013802f20564d6c2868bd50a8a11b4010803502ae05cc0bed5ed061d05ce372802f2f524d6c0ac833f042a1dbc18980730b9a604429b9385204a19447bf416982b21b9419f981102d105ae005860d026105a629b92492d2d059e010802f006e14346c5827482c30cec088415788563cec4e8854682a31b8490e4145a0fa05e477e413fa4465d8c23140f7804e3302069c12d04021fca042c1110aae1ad203bd221010100a609a802900ee145c9148503028901de145862d0a2e48a4281976a805300a40428027001a04dc09a8a31134a04fc069807723c218e430a4077934a054403b8e730c6639c203bc9a502a2009c0068331010a04fc0a485910aae03dc31986eb106e20fc3d9872306d205f413080771152047c1058bc481ef26940a88085029203dc08f820b1f7a3a820a8c085004e18e42dc80f71ce504fe0a88639027e47820a8c1510c2a053473841518c5e18cc30a813f829a39ca069c135010a009c0068149026e28c40698029027e01dc51a413f804e41ec2dc8149134a1644778815117d204fc28d4151810a05f43b2901c80530214013800d026e003c09a81ed02ea059c0b9802902a228c40a480d3214251cc0ab80270b723e3c74f40d3934a034a0a8c00f051605840a8815681a75f8c0b19721037e158c069976882af269428b851b2e42055a0a8c28b001e054428d81579e024284141815682a307b40a885170a0230b484b81be82c342645f2415185163d641b78f390a2e183430785050a023ddc76d8f68805302844d285170a36102c35e86c10a0e1cfc0a8814904d60a2c0ab80291e5e039407385d327321a3c8f28a0482af3c04847846f22f105460138e791e02428409fc83526fd02160428b3f166e04e631c828a826714044f2400b801641d2098cf252032420a031c06312ad04a69668080824f14c446294911a3d04661d2807280cf016c0938adf02aa04440338ae10c6a2b8cb3481191589019e033805a824f016c0938ae30c5a2b84033d75700cd049e02d9669262a2b1457383931389046602d8119138a2b9a02dcae500b62b8c31c8130823f009c1ca405b95ca052402d8adf118a04b202dc11f007e2b94af8823b0492052456291cd00b5047e572811f15be04cc57181270d022b8431b812882672b9408f813195be18fc094c6b70221049e1278940823f2b94317863d0c722b8408884d715c504763d6867d2cc5019e03380808233492c78485e10e0a2284483832707262edc8f289e082232c140888b0302920464564411ba1e62e92088c1110e12046c85c8ac882372c1408cc3b315ad044656b8b0507562ba207fc155280e03fc3e0410dace20fba03ec70700f90426219959680e30e9403841078bd6381a081c5df206100ae0158cbe8203179c1ec40ff8812179207ec70f083d03ee30f834081a3198406840f98bce2192044c08909d103de1b191f081e3033c077924901e103d685c86f92d420e3436f85e12b4a5e44af88f0900861bc426780e907ca13aa078c0f10292276c1a182c707121a2c0c840f181e20fcc38880f50cc61bfcaf8906b04b6092c45640f581e20fcc38883430cc65e444ba40f38b0e0202078d15f007e2e92077c0cf01de1d7401f8ce881df033c42895f104aa092c12d8691115a03a2067c0ef19de033c0a48e18819f03bc67780cf24963672077ce1b0766353a067c6cb1c35032e06c831c81930ef412c40bf9a363aac1d78dce817b1b84217970b015102ae6578dcd0156524465640bb871a1bc205bc3ab010102c63338348815702c465480ab18be231463a83af195d02c67848c910812320c8af863f195502ae3748149195902a62808a90814f018452780a711ce360468f83b31d61029e7218cad0d860cbc36281350df20f941a38d810f521ee42c18e8b0afa0604a2782990cb902960309704813f))) (q (ReplayFast.packedGroup 6 0x18345ff409f800e0244047809f1f6a02dc07590c1020a06dca0d851a81d702442e190ec813f0234326800701f202dc04f86a901d503e638280b7013e03ae53e80550b26523450c409f8b8a135446a898f011e024c07e408d8122024c77790d7011a027c78984b90cc2196c4d78658811b024404990d71dde02343828f13013f434c0488093016e170486a408d9dde024404986492b9642dc05b85c321a9020e049809100ff0e34868407b871a3f82023c5811471001e00389e3016d00864d58a7d075625e200dc99514420eac4b3400797fa00841d2808d0106140c023818d031e01fc2bb848f091a001c10b972d0035001e281808300fe15dc08c8665074a011c0c780d5000e14640e283f500f626fa003c5030aee123c3328bfd074a050411180f9054a0b6c00386db14ad006e33283a5042e03ac0e38141003603e4bf8407f8cca0e94023818f031a140c5ae837100fe132c10b901b038e050431040478386577c0f188f880432ff40238021016e040c04f80c1024a135450183ab12c104960488095012643a486982bf0ca6436c34a90f082073c4c1bd857a8183161c4c740b794a602dc4ce40558b0228ba023c9e3020500962c38a02804306c404680710a2d000e61c809b004e0244047809300aa000c6198209004201bc0598fab0c9a3b8a010c6fd0305000e02a81252eae139c001864b00de02cc0be400389ce1c1c2de819b0baa41dc01081b1000611ccafb40038886000c92d822508f1000e00180c1012a023c8038fc3008e3b5a010c7070baa139c83b86fd038e4d2405a8021004a1d6c1b687070baa079ca12815f024d015609297570e0e0234b1d815b02ce13840b585d500aa079c9ad86ef0b761aec2b98a1280ab1c1c2ea9757088616f40cd817d037a4d24bb880b500420094093805503d2057c768847680ab0304048809521d640b485f80551e21049e1468127002d05f61cc8091011e024c7d58ee323b2194c0b9cfa90c1a3eea0b5c4e1011a056cb1d87070122023c04985cb2b9606bc43c8fb91f563b8c17a86531f5a3eec0b4c70111da29f418489b682cf58ec1cc87070122023c0498c330ba2410410495cb035e3eac7718a6b23b23eec7d486111f622fd476891f682b71c1c3414125824a23ec47f88f502b6243431d89152cd20ea4478415b8e0e00fc9b689150c6a0e62092c15b024a257c0b389792d9a4da44b886310731059e383863526da0e620adc15b1da21c1c4d294070a2206f40d985d923c63b8a0adc127024a056c4b3855512bd056e092975712be259c048808f07320bdc20c9003036a439a092c125026a192a093c08f012621bc42c88672c021efc3cd95fb28aa221401f888e81fb5154ba195cc8137524404d80fd1179026e09397870135049e474809b011e024c4498a61004e036448d9361129904963de9600820728942c189e682030e64047809302023f547ec86530c163f72080c08f0c1a183c80286531f2903fe04a808f20023f6a04fc58713ed026e04d9491013d03f62c589fc813f161c4fe409ba922293203bcfcb0135003e2f8800f0dd218f418e40718a0e140c282815900e200ea007c0fd013e2314007854f0aae2bb2007c8c5001e027c09d86e92dba20e43d596b3023e26d407f85872d2601da07fc8c5013e04ec37496b3023e26d463890e519b103f6462800f013e11f46db409f813e161c07e800f0276231406886e9187619948ee862f020239a207ec09f01fa161c1d480fe82030a6c38840ff8d9e04ec46286e9023e2b2c4da8557066a02ac357925281fb03cc04fc62f01a2027caab8c02813f1ba4462813b013e04ec14d8d5f075233fa007c0fd02760344007912f0c5e31341d78c0881fb231409d80d1001e44bc3178c1c81a303445ef80d10c5e03f473080fd01a20a6c07f8843053617c40a486390c7a105c74040ff804e034441c87ab029218e466096651a6503f631780d11d560a6c31c8eae81a3034406dc149118903460a480d1004e0adc0688c7104824b343d883b310822b1c4a1812681a305241d580810b0e0ebc66340c9829204ea00fc01f1b0d02e673c80b9214d01de03b80aa8137026c04e80db01ba544a056c0f11915029610a8031001e501c4d28eed00e619ac203803f0bc20294092913505f621247b940a5ab4a19ac1268829007501ce4d2800f0062029ca0396a7014a01cca128584814b003c053969700e704ec50a405987c65a92007c5010a2e029c01880830286140428a80732f22003c37080588107501c4d280a70a021b744f283e3027a5244920803101061c1c4928a5700b2040c07f40738286085409e878b014e01cc3828031014a0c744dc863d1429006e0a0813d003601ec07e4083842a00c4aaa824480d745dc87e904d21a63d1448e91748063029c89780a7006201ac04188c5015a5e1cb4b40ad8062029c0358083118a0324b5f806b2a3a0344054408380d6501c2058403042a14040418517027a237c08080a9015a034612383148107501c204806b2f0e38f203dd2e905b901ae0358083019201ea041c06b0062020c064c2150cca56d44d28027280e102c201813d01f2040405482a5203602b432e84c523f2556400d93788107269401394070816051c0919559014e04ec2c2407b80d6269401394070816051c0919559081213d2035d407081201ac03d8e3d280e) (q (ReplayFast.packedGroup 6 0x3a7202dc05b00be5d5cbb78e651d2e106459580571a2e053405c405fa6b6016e71d8e8c80af2cac2af855b0aaa3a74746935b1cc9015615782b3225101365068819056244c2023c3eb013a11b403080591d8e0074af84023804e008a012c4bd0721007e5a48b13003e2bd402b80d915a20ecc033401f96920eac02d401186aa007c02f80110c06252a010c13102de05e4782401186aa102414485fb0bf2180c003805f028e48c4bcc8011004213b40128047244618649068656808f10245d24025881213b409f81110be21b9c1b18079015900862fc8255049e0eea008c2890dc20954008801b849e5f42008c409174a13b491183c11765001e1aa803f00a2001c01085f90bf6004400d402186aa013200dc00706aa014401f85f10bf6006cab3811f06c6052414580ad0c6a409200dc05f06aa051c2fc803f00a20a24bcc85fb000e4bb400d813f288647cc2e584bd09e21b9c38a81490cb20a2c160863507e6313c72a8bef168a028c6f2401b86aa00fc0288007022201e45d6400786aa0144144803f00be051c0918603003e4bb4918844b047604d42ef9799164e49a4364811f1fce0a1413d8663000e559c1b0858d276a5dfc329866d00362d5c1a587a923a61c0c6ab401b804a006c31f802b074218a200dc01b00420e5c836890530724364866913d1e1d00962ed846b08ae45ca010c58b1711006e6b18d0307663962008c05f06aa031c0a381230f3e556408f88352ace0d5c30b4007823e20d41e24003800605240088985004a001a008c0110756001a008c01b000f0084013800711e223d41d9891e800f011c0108003002223140018091012601541cc863314ba001c4bc405580aa01ec4b883b3127501ee048808f0126053caf8823b0466248c465811d0f320ae202ac0910126299c0038984808f00840088055008e1edc5db97910cce57c478485e1120e30bc0bd97710732040407f4055800600444628047019e18dc3308a810731011e0018149008e004400188c500aa24ec1c78a3f23be221202ac70d0656199c01f95f123b6596cbc88bb70f6e092c78485e1120e387c1dd8c2f0201011e0088021008e000c46280552f0e28fc2c389ec80ab5e44023c047118e23b41d988ca808f0154013804680ab20e43cb8093011e0ae411d87bb2c02000c46295f112e1011e00188c510721e5c0478093121a1054af84023814e021a010c1490005004600181490041001e00895f08007001c001858b1405000e00380031181001e001809b000e000c1d588a30b162582008c23b0465001e453858b131d000e001897f00062a0c04d83ab1361000e04d80030046011c36f8011000e0254047809300aa0e347fd916b035a47648858379077e08d4bf6917a80ab024404a838d21bd011e02a8021004a0eac010c95900f626da008c0110042023400880210756006a010c011000e008c01083ab1195008e060899c804302dc00880210f9659a41d5897906125c044334021811e024c3cb9455075659a44bc4011800e00440478093136e23b44c2804700461f2c3cb87bb28aa5804010891f06ca0e8c1c3402394a659a453e83092e02225a008c0112b82008c4db898501060092011c0112b820244049802300fe023603d895880470044ae083ab0106006e1d78922802302dc0498023003600440478fe9035a440404689b703ea225a046c0930046006c008808f1fd206b4880808d12b207d4433408d8036024c01183ab00f60e348b8407b8766249a02ac0810b0e258200dc0230022001c03d801b013e0154046409f8b2602da03dc023002202d404f80c500f6030a062c3af07662562061c9270756248a03dc08f012601ea05ac08d013f06c44d2408d930a26dc0478093075201ec4a94055836a06c4048808f012626dc47689850752254c397891f2c0208cc3df82410f36299ca2a96cd0041011e4db8985004b0ea44a940238022001c329864d0caa00940119661016e011c0d6823d004210747bf8faf0b8e471a023c6530c9a00940119661011e404480486930041008e01286550c9a001c3298011004602340479011000e008411086951fed009632a80070ca6476400880b50186009404f80c5016e063402a80f9073219bc02340c58caa194c8ec80c501f31b6c31140c5aba2476419483b50dba2fd4080409f8c9a001c329808d8e0a1aac25c97ed022a00e444a818d0fd1009632686532cc2030c05a8655000e004405b809f2fda07fc11a95d10d8e1b7436d808d073219bc012409f800e02dc04780c50b82027c7fa40c5811e05a47f940c3816a195432680070ca600440d680232cc202dc11e80c5035a06c407c85c12076440c061817726923c7a07cd119013e5b7a062c64d0caa194cb30823d018903ae5fa8f36818b170cb6f80c303ea3ebc4d540c390b221bc184888e816b004404780b70ca602d406185bf1f91030e32680b7016a030c0d7892b28f20ca2061c653011e402c2e0900e816b001c05b8653035a008c05a85c50b86471205ad11b0b82447a046ca7d0b262862008c08d0ca602340038091011e193432a80111f7243d401190ef2cc208f486e809f8d2e0082011c6551e2602d438288a11e7d0046046864d000e4764048808f013e0044bf682f5022a008c1969369073202d40b94011802218ac7894011802203140618091011e3ea47dd8fad2782) (ReplayFast.packedGroup 6 0x3a436d810909c65e6404340578e12178433180432d425694287803701ea203402b8a088137178433180432d425e4401b8f0900ca48040bd84ed20ca022c06a839a812f3c2c6e74087aaa65c54109405b81ea04b202bc48d0bc200dc33180430c0e5e4494b8bf500ae1c548fc868f13e24a3417f80f5000224bc4fa40578c0e198c2f0809b23b21962028c05b2922021c02b80c3004e0144060808718b90146062805080db18d4032405180b6014404380c1018e34340aa870700ca4db402d80b90c6a3442028c09700b601441208057075e01b4b34805b26d2491c68886bd0bba145c28a813507ee3f7c1a5406d80ae016c1d7806d2eae17c49a5409780ae0ebc68683ab012d031e0438d0e80a3016c92480512e7603160628056816f156c032405180ae014403683af1809014602d870702320142043d24900b501b6bb7805b80ae021c0368051018e016c06582ab0f1202da065c05b00da031c06580b7816e3712065d79100b6021c0288789187d016e06580c700b601b4043800f0c5e18f41d5806506b2371a065c06d018e332c1d78d3c818f052402d40c58b0e0eac6ac4087810e01b46e48d750756015a061d2fd19b9021e02d808700da052431c8dc50182343a05bc3af1a1d021e036805b010e02dc6e4408780b6030406181491a25014e0ab8053054e534a036c087018a031c74280c5010e01b406c8d0e80db021c062806d1ae5031e04396c1018b036c02d40878cc62e0c02895a5010d030e05b805a810f5a84879406d8766015a02dcd7700ae0ecc68a8d772d7e015c06c83ab1b9501460288a930b162c22028c02700da0194043853700a2052402d40c1875e015a05ccd0f006e344a043c58500ae021c05c8b9307562e0205cc087171e02e43838057075e42e467c406d818216140618993026e14e42af806d0c51030e06180c117a602e431e863f179a2f4413c95f0818703045e98637179d030606080b92eae5dbc02b83af1a2218d43188d13007e343a060cb8f010f52442c28149010d02e66d48526810f52440438584816f18fc05b408780b6009c05c808700c902e6a3584092be246dc06340878c7e021a02dc13b00b5021ea48808701723a6409d8e908173021c05c813b018248bc74240c18172021c09d838f120e019431b8e8e8173524468a8057076635da043c0871c6d02de35b8064816b009c63b40af8c6a18fc14540ad8c16023204fc45900c90216316813880cb0194a488085013e0192042c08519d9027ebab809e8147009c0c8409f813e4924032409f80ca027c8138eeb10ae0ebc674409f81c2021604287f3013e009c646836300ca59a4078862d0eb9027e04f83b3015a303c6a48f071872019204fc0ad00ca027c6008991015a027c1d58c0e813f02bc08c809f174a028c66283ab2192335a057c0650e121c1c78383ab1dd502b605a80af0eba02b431680f0816b009c056806518b2319c1d5924b18dd02be0568065004e59a462c80af06663312057c0652cd2009c1558037019e172462c85dd0da60d143d787a90d72206c27c92b507dd02b604283630fe5028e85c8064813f021437c806521721fca03ac38d00e90216a488065810a027c0328149013d021604f8149004e198cad2809f014602b405a95f10476603ca308fa10496141c36880b70dd6021428b90f3015d02de1de88390f56598c42340b58be203ba056d5f11706092c33195a50235028e01385f101de028c41c87ab015a57c411d96631d1102b62f880ef2be208ecb318c6f1902224c30240a38146027c01385f101de198cb508b83015a2e9433186d12d421bacaf88f0905562e0cad2873f12ba145c04280af824655641b540ad8cc6569487940a38bc2585460a8c230b16161c5a888931849027e1638bad1dbe224c065409b81d62502026ca0d009a1f347f6409588964652049c2f907a902461cf80cd07a6218c4cd403782aa0f0c01b40458a42268a01bc0370cce1c14a3a82850ded00de33387052f225694a3a825b2d42009c01f80451436048c01b88fd022d011602281550e0a1bbc35d88a10cce1acc9b4956d0b6a1aacad2947504b61bdc14494912cda59a4b50803f28c223f4a39893101222c5c12c98130a9a114c12b9116808b055438286ef0d76228433386ab2b4a1bdca3a82892cda59a4359803f02220114048d7231262058c146404582aa199c38286b326d21bbc35d956d0b6a5e44bb895a528ea096c37b8289292259b4b3496a1004e1ba401f85f10d22180450d8123006e23f4aef8df70089023e09480aa811b02346dd8e7d075635aa046d4910516023473888c51cba0364734408d8516009c64e808d02923422046c67d239a023435b803f0d6a18fc1d0408da39a3c2420480ae810f00fc5d9404584261ad408881ef1e46191402240839d4a03446234063845a018c50b85188007000c978407f8006209203dca8910fd01e66a28de680bf052c312405b979a162c71a4057ad6a016c74e80571c12055474a8027194e017c68b97571d2e13dc32586bd026a145491e83f70f5e206c31683ef1d361dbc620405f80b6492474e405b80ae382402d86b71d29016e02d8c4101a2015c70486390c5e3a6c1ac8e9680b7015c70481492f223a5431c800f0ede3a6a02bc05b1d3a009c02b85390dd620e43d58ca700be3a54af8823b259a35e202fc05b0c7a)))) (q (q (ReplayFast.packedGroup 6 0x5ea02ac18f00aa3f8c1568ff080ab01544d0419d82ce067401f81a502f6140c92c80af815e01920cec027033a069c0c2800702f654740b38721074e083403841a7834a021400341a58236162c093419d82ce068c03b9787033901de03b858b01e1068e06f858b010506760ce858b03430eac094419d8756026a022c0450c160672022c0452156148c8de419d8c1a152a0ccc3f900c9065623a840d00c904fe09f806481e703cc06f4193820a161c11f418fa2523f3c157913282d3134403241578ad205a20a4c129026f161c0a440c1826e161c0ab4007800e03020c6c0071f49007e003801e8313001c0c4418b800e3e7a0c3c0070b290616003828a8307001c32f417f800e28f20bec007146d05ee003858482ef001c8494173800e26e20b5c00710ed05a600396be82cf001cb4b4161800e27fa0afc0071365056e0038a8482b3001c73f4157800e39b20a5c0071a8d05260038dd28287001c6f2413b800e340a09cc007193104de0038e2e8253001c6d94127800e3952092c0071c8504760038bdc8237001c5f74117800e31f2088c0070c8504360038ce68213001c6274105800e3112081c007183d04060038c5281ff001c75640fd800e347a07cc0071bd103d60038ec481e3001c72c40ef800e365a075c0071d61038e0038d3481bf001c6b140db800e364a069c00719a903460038980818f001c66140c5800e34c204dc0071739020e0038b8880ef001c5f94073800e2dda038c63100c9019e2bc8050801f140c0284007801e052400340238916466a007c6b70046003c0a48a148047052400388bf00ce40ac387802300e2082c1cf855280e3009c007853709ea306c3c88da480cf001c35b8067001e008c823808280cf003c0398f148047003c03397912f0e01c40118073ad0e0ecc70e4071801e42ea033c0a7004e199403b819080473d9c007c023001e140c04d40158a061414360866501c601c2007c149018e019c0628537074a17c400a800f173619940398159054a169433f831305a9032609a80e0818f008ca8e809a818b0284033824704a603240a480738be2466c00a40238c72008a016d4a31b15008e03380c90046150c016402380ce01cc2f889f91b62008c4624073877a00b62f886e900ce01cc05081490cca0054007802d023e39e406240798aee0142033c0db029201e4069863900ce34cc1d48d9480cf01e406f80d101a6031c31c824113f60d143d888410c5e17c400a83ab1b1a019c2ae91e923a235b203cc0d30c72052403c8ce481d3577c02840e1a8e6014206fc14913e9034e06485f10292005400780cf8e16198437f84e51156290cb2b9041037251cc28b89a506ae1b041f88656819b161c60b40c78192052452880c70197032c62a83ab18ad032e1d983af18c9031e6318c7e818b2c446808aa51c5902e61fb80b881870d8c4c1916681835a6cba78e4b0b0601447518ebd28e646ec09a8cb501821ea49108d888183030473a85a31b123c9c1d58dda818303041cf88208183298c28188c928e604f406f86d50f72474c8dd8cb5290e030454f96a71b1216342be8703030219b4469944e81831c8475c85031192298c8cd8d8923a60ecc6938eb305160eacb1689451bb5026e2c18050812301ec4368a69222a41f40b88f1c80a74cb4b524043812236f40298db90086369c2c585830b0e2e440288db70a0651cc28a8135028656dc9b483f718e63064046809584820432048cda70086161c6db80531b725d5c316808c80a7010c01b8dbd08fa36dc383815500ca4db431a808c808736fc0a4804300a636e2021c6e90085014e35b8006808736fc7cb80431b7a0a6c317808c808718e46df401b889214c4504858f22b9002636c89cc800f005404d8007050e0a24a679587079e092c01380c1012a006c12a80d51e12198c2f083a70736014c00486fe800f030404d8027002a1ba42f08091012a095412d80c3028e3b9c00381230086501caac80528187005404d80270182025412a866304b61784ad280c328e6014e33185e100a5030e5368a2b0452055a021c66300ca010c061905081230304048809b018208ec01390588187486430c84c11281030600a95a50182101c20788fd092e0052060c0152b4a408404d40b98b06521c028409babe2005200dc0152f22005400d95f0812301942af855920b62a32043ce2b161e053467f4015802a18f40324057942234a200aca15118a1ba403280150abe18dc0b08907166d0056462801500a2399c02b8015118a4914043959d026a014441b8801134a160c7148ecf1619021e4628dfc802b231400a80872d0d005604d870f0a06005405c8c930cfe082c04840b98a0614dc4f58a2281375e1c46296872f0e021e462808719fa0ecc78a40878b0e411a02dc3b30101015e00a8057118a019431f8cb280af005446280570cc23fbcb40405781563e245af4043a0ba114c2358f528013178433194612be256947d080090dc25e644d240098cc6140caf880092d4222d41b04009abe2198c2f0804328c2221cb508361241a12340cb80090df624f402b806500b61c44bc983cf050e488a02dc93d00ca1bec8f685cd28e6488c0458d6f12de0354a6980d304b9015e8f994f08013002401b870900b50026ad285e10cc6010cb50850f2f221c2401b86fb2c763c24af8809b0b3e4a5c07a800900ae) (q (ReplayFast.packedGroup 6 0x8e20180e7006a49dc03091e5003e004425d84bf0c4a035c30380a104da23f4a2182110046008415083bd04fe01ec34a94e120c2044441187a6806b479400f8011097612fc31284bd01ce028401a840b0912058c146921b04da466a01ac02909d9008e00f8213004500a60398029002200d433d8196806b02840148011006a0f94781403581621042014c011014211cc205846d00e6466c13681070c4a1a8c34f869b052a476c08f4023823e0a82008c023005200440be40238052061400880a107ee00d401f840b0812001c04280ff008201cc3c5802302e5010601380ab020a09041f7881d0f62023a01fc03500520614008806d024203fc8af81250b16047201ac029002200d401f8029002210240038085030e161c0948f8900e500fe014818500220fdc1d78027007e102c20480410b0e028409d802300e501060038587027208fc04a813502ae038201ac035024100fe0148121002200d6027915f00e500a600883f7006a00a438295f5007e01041d780272922010c785949100ae5244b4640578e0a303428b813518e20254066404386c614c2020c03f005200d400883f700823aac01380ab13e6311c5fe8bde8083010c01f802929221c14afa803507ee015c6f1802718fe2bdc4e08b9f181a145c0208c2080af00d42c39162808700a43829359006a00442f9870526b252441d78042807f00a4a488035006e0d8c50a4029802200d401485b529220d8c1bd803f2fe6058c02b8dd11bce010c57985510b26420202bc3af0c8d013e20484ec806b00a4924803500220bba01ad669292200dc0278011006a0fdc02b87052bea2dac0138c0d0a2e04d42c38c5b012a13f202bc7052bea00dc1fb8d1919f6009c055858b16de303428b8c07008304d404a403580220102014c011005200d43168041a492421a01fc9a50dba04ca01ac029002200d420492491c4100d6348801109d900a6348801109da0044239840b0812100c014862d1da618b41d79491012d00a6348949106c60ca40f580291bba375c6d6866f172e524405088fd006a0decb8f8aef02ba00860108131216605b47bb4029875e5a1a008c5b507ee004423984e5081201040149491007e015c04380b5004e0ebc65b4087a92218b40438027075e32f2043c02718f1015ea4884e500ae009c63d405789ca0ebc07b403f89ca138401494910e0e4d6401f80571bb20ebc75d40578c9604d4a4880570e26192ca48870726b2474c04383af2c5a010c2c6859901221752043c7b306620d8c3258601292239dc59e80870c12002202bcdd7075e3ada01fc0570c5a0d8c01f40578c9604d41b186012922015c6ef80430bba2bcc3898087829a0cc43d986d7001202443078145214d015e325813506c61804a488707075e3a0476085dd012a314409a923d0f521ecc19880a10dae02442ea80dd075e0c4c5a3807b029a00241df954080530d8c0c28007004e05fc042833100ae27cc0c180a502b239e400f8029023e05341a390a1213a1ea428f938e80af009c003817f030a00a404a978703050106008840900820364008840900824924003808509ca062c06d404189ca01040038085018901062729491007e0104027c05719c10106316949119ca0354699403fa9222822008c5b50022192c44d935b09ee1b7c30087072bea52440138041007e2134b538bfd2ee2013c04380ed00e202340cf83af168503b659e83af15dd021e5668071159d013e01f804f010e06745048071032206d467e4087811a01c4683404f8226010c0468071075e39da020c01129224d6c32584f70dbe180444d85b5008202340cf804f1a5e044c5a1404f809e0ebc567404f811a16d4050819d01da0534695817b1a46101c043858b16e604f4027419f95e2338c089c19d029a03b685381a71e0101060089491244a4d6c013864b09ee1b7c09a923700da0104048835106062bcc181804318f6339427d819d0b32200a06ac3ab19a50106383885d00e201b444d84f10e2a035402081a30c16069c7bb40d59d7637641d78d248083585402040918b96044c03780e880835dc4036935b0c02226c01387070b7a16d442e84f101aa03b408a8715008217ec1488277045e180c02a819b01222aaa020c06d014251d4b50827b1436281409181a121ce44548018041033e1dea008c121008e101c20780a10cc65a8447e8df1002257c20dad1b50936400a0d9c58b023504860c28071000d011e8f280a1244a007c0238f59034e466425d83e32f1e4e2c90c89a51dda14040d982a10a7604841788a5704623702023d1e50142489400f81a103463d4c25d83e32f1e4e2c90c89a51dda14040d982a10a76048417880471d6601e47aa97e3079506ce2808eed134a172c2e789ef1d660bc20d8c1e327d90446221811080cb111403241af889e01920d6c44d00c906a62348064834f115c03241a588ca01920d1c45300c906862358064833b15540324191883201920c7c54d00c905ee31d806480a315f40284167891e014206ec5a700a1020e07380828033012400c409baf0e1f3a012c0990049020e06e85d680ef0cdc488407380e6162c03b81a30342009c041817b2a3a063c0c8408380e6162c03b813b0766068a039c08300e601dc0b381a30756036404d408380ee0ecc041418f831e06740b3817b23d2108a0c7c167280e140492c840705f6) (ReplayFast.packedGroup 6 0x5e04c801e802b04f47d080068023005c0084007802a00ac00380178b060eac06f400780e6005c00395b70056008400a4017800e005c03980cf0326005c0038073019e00a40138188805300540158017075600ba003c02b002a0eac007801700e600a400380db152200d47598084805701cc0088017005603ac01380c7002a03bc003815b001e0324548851524420fdc3d7881b0752038c759818507de18b4080876f01e900861d580f2802f005c006817302a6048200bc007004205dc1d5801580e6003400b814b005a03e40af80151522122c1d9810c805b001c0068017005a05ecadb8142805b00340a44017801a04a409b800d0252001c0138117005a066400b402d801a01cc0a580f9000e057c1d9810d025201dc06781430b0618b40078185173600b200bc00d02960ccc0818241068a1ebc40d83ef002d00d60068172805f037c068800d0296160c007802f1522061475983af01a50086003817b01e9005e0c2800d02f6065c0a1400d801a005c0be80f300420ecc09d402181e605f400b85870041005e0148016806302c4039402f801e032428a83f708120254003402b8b0e03c2012c0e5249900861d980fc803b02342cc8d84802f028c005c01d002e002c090802502a2007400b8ba6803b2694a03801d027a57c420380a11f4100760058072802f002c03980171f12002c0128172802f002c0128017001a05ca00bc9a5004a14041ce95070016001c04281868017269400e86dd004a002c0998059280d002eb368031004e007436e9491004a14049ac813326b60e7437c86fb084e10ac0319407119200bc237800b027a02a4a7b8231052247e493c400ba922009401386dd02664d64a03929708de0fdc280801d0062018c215839d26b659b47a69293042600ac13f91f90016005c1ad400b804201f45048b7b03e2002a00bc017153238f44f98b6a80570a448e482270259007600e81550dba0094280843a803b1b74a48802524024db42ef81510df21bec38389a5227e17f42ff834d005e0072012d2490a02145c012813d00e5009601285012b4a21a2014c16b02c10096013924900e626940a0813d004a501c20180a114b50096372897b014e269403981410dca1404a038cf713d6151c02983751bd5008e0078eb30dc6179c33182b521f6059c593401f813a0142006d491001a34dc039400da92200341858072801b003413f83c910c6007c19294910e1e17540f3809b00e5007e18b870f1336020c31284c7105900360068317064a0c9c387801f0d6e198c4a083c7287e176200fd49303d6198c4c3400da9220c6c1938027000e061400f818d001a021404a80b9024d007ea4880731e4e04d4105839f0382079c00f88f3071225444cd85a90145007e09a820b073e0704bc397f92fc6524400f9349051900462c180f0800b3ff48be82b32271000e05080bb0022028401285df0db6101c20784090012009c813814f0426410c014892904da00ec36397990256000c37c95970f3a09f43b04003829e1b6c49480a123b209b401d812b025e177cbcc9027042624dc3ce828304fe008c21c920d2d8a0594251901513ea15fc00281a91e424a04001806b05da4622011c213004600fc5a68b4b07522d3a014cee7134900460a780a100220096289821c8023177c36d86c70022177c36d84070142009437c86fb2b2e3e1400e812f0671009681386db080e10249ac8ad3087224a437e97972a6603ea008c6db080e103c050970b11f9002600880090db613dc0128037009d00960128029187900960128029005600440508a3300120094014802b00221b6c27b80a10c4e08c49238034807f15fc0d38054806b23f420184ec8057004400486db0142140439f978f2e1500960148011004a11b48ea80250012004428b80290db6100c05085e70e363b9a012c025001100a6004840b004b004436d84f7248e13b2011cecb034e0b2a004c0110052008c012840b081e018402e8eed2e22001cbc7802702f60564015801f006a098413980c500820cc4bfc8009023627743da40358142017c4484025804a102400885df080e028401a86e311ce19dc3634035804a00440a797710812101c01180a1007e04540878043007600d40204043849609c2020c023023e011a01fc029004a1024008814f2ee2101c01180a109e212ec25f862504da00ec0b98035a41201ca012c03f000e00d40bd807308da100c01184e708e6004405088fd020e09b4312804104160e7c387809b1e4e024c0124041823e10c201fc007006a00fc0bd4035806a00a400880f5024e11b401391d50056145c09a803f021206cc3038111103e4a0c00380a1017a2a440ac821b020e597c00f86d5018a1ea4198814d0f6609941b4403f802211b48ea8473004602840398a912f0e09b41238107023e0a4a01ac011005230f4050957f141e596407a80db07660312011c02909da004401180a1017a01ca011c46d081600448ea80c10052008c27994ed1c6611b4201840b08e600440ab80350a2e41bc1bd80a11b1653c40b1807901d2060409188b50142362c28b826d05220a5411d811f004e0ef400f81470aa201ec0cd88cf0b0e1e3c09c823301bd00d6008840b080602846c580eb00b603f2011c011097612fc31282730976039c014804f000e004400f91e5006a144c93b8a75004605ec062811302b1))) (q (ReplayFast.packedGroup 5 0x11c03b8005002604fc21f810b06ba0652009c005007a01dc01d80290d7a011cbc9804d003201bc03f86f90df6004c605804f002a006a027c27d050228a2026c04700fa01e403381df1256014c605813e802701dc01e8047000a01f400c806f00d6009c015807f1efa5e4c0148013051e09dc11786bd009a02cc28b40138026566c2208044809b013402c402b803200ec37c80290d7617f401e806f0d6e013c000800702d201c2010c02118c600aa022c05d00e601148ae4071810a01c468240158016256a008c0150021021e00a8350810b0054061401b802a006a03ec0152fbd001e03e80068107005405f4081802a5c7a03fc015052d01ee00a82d280ef4a5c0034075802a14c2039c015089101c600a898280df4c54003406d802a3dea035c01523fd01a600a806e80c733440034061802a204a02fc0151429017600a8a0880b700540964059802a27d202bc0150e31015600a8f3080a70054608404b9866001a024c4f7000d011e00a9796808757d40034041a46e001a01fd247000d00f6912800680771bdc00340398dde001a01bc707000d00d6376800680671b7c00340318db6001a017c015041d00b600a82128057005463f40298dea001a011c64b000d003e00a800e804300540654001800e492400a8001025900669248006801b001c94b92010dea11ec01986bd17ea01e2002d201000d000600380011eae4a5c002852f213e05c48d0400580023d5c006910c8003001c000910d234205bc0ba909f20aa002c92486008003001c9248007244a00541098c35213e00040db8f9d20a9000600a80071822078c8d18c35213e042c7fe8005007a012c024808b231e44e494b846f04fa468490091970002148c307808c800b00547fe8c35213e01a460881e323465e5c08597df14ca43840e4821303360084000827d050244e48be88b7000a4d5400c82e50e76350c39991a522da1a4403f82970c3a194c8d94021802a001c60881e3234630d484f8367262a46849008523052e5eb494b8d0a801b05e48d04003800e000c01b8ea500e24da47554003804e0204001800b002a001c6ea8a55075201d4690400380060fdc78440039d5e000c0058021001a0edc8d740039d5e01b40018eaa80430084591818f166900860ce80b71cdd007e00380152eae1c1c0449184802f0e3400340038006001a00ad491000d00467608ddf07563632007c1ab042500360038155006e13b2003c00d2f22001a006c00d002204a4006801102be001c0188011001a160c0078143000e49640af8035004602ba008c073000e57c4008800f000e005420380172cfa00e44a5401580220384008800f002a) (q (ReplayFast.packedGroup 4 0xc2208023008d0036201800b0006003422085b527fe018c023400d8a26102c006800f0002042c00c80690022160c0384011801603a402881e309865e4c21b802f0082012445686bf047100061418000801f0a24000400d8002002420186b707ee002c3588055001a00cc01a8027002201b40074011826a000c08c805d00be008404a8058801f009cc1b800300c200b4301801f0d1e09dc022400d807e012404040098016485c0018009027d000e0008017006200e401b800b008e5e4c001858100e9000e070800f01d1000601486bd00060004002c0090a29000e0058019007a004c002800309a60034041801d234e171c888400d803200ac006862d00bd00360018019007a01bc269805700b601d42c78551234d000e012800300760064266806f001a11bc0088015000e013402b805b010e1544490404d803200ac26a862d00f5005600c800500b90046037803d000a005402691992352182c3498010809b0064b77806f000a00f400a803b0026001c2e39109222641ec29280ac804b51ec0144015804a5202001c1a5000a000cbb181af2331000e2668013000a00548c8910f00ca466421f949b0992469c2e997c90b8a000a00ac4cd0026001404f81ad231a10fca4d85d3035a463426484c7232644dc2e08002802701bc01e8081007a) (ReplayFast.packedGroup 2 0x19000601d4000804b000e00e435e80048003001c0008075000e00e401186bd00121452000c00100861452003c019000e0064001c58700e1000600685170d7a00fc001800f002201fc00580e1008e145c35e803f010206c400180191816000400d4011801a008a007c4030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40599 : (runProg 6 (evenMask 217) (s40599,get4 s40599 0) p40599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h64 h76 h84 h93 h102 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40599 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,Z7016,(R u1 Z3 1)⟩,⟨Z787,(R (R Z4550 u102 102) u127 127),Z787,Z787⟩,⟨(R Z1738 u42 42),Z5210,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R (R Z2610 u116 116) u122 122),Z5678,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4024 u76 76),Z7199,(R Z165 u20 20)⟩,⟨(R u84 Z1002 84),(R Z4730 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1873,(R Z5352 u102 102),Z1873,Z1873⟩,⟨(R u117 Z2852 117),(R Z5815 u127 127),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4272 u102 102),Z7431,(R u7 Z344 7)⟩,⟨(R Z1177 u95 95),(R Z4846 u76 76),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5461 u102 102),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u31 Z3231 31),(R Z6760 u108 108),(R u31 Z3231 31),(R u31 Z3231 31)⟩⟩,⟨⟨Z599,(R Z4416 u93 93),(R Z7714 u108 108),Z599⟩,⟨(R Z1393 u95 95),(R Z4971 u93 93),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5570 u93 93),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3491,Z6888,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3795,Z7050,(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R Z4619 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1790,(R Z5246 u127 127),Z1790,Z1790⟩,⟨(R Z2660 u116 116),(R Z5701 u127 127),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z261,Z4064,(R (R Z7253 u28 28) u108 108),Z261⟩,⟨(R Z1049 u53 53),(R Z4769 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u46 Z1942 46),Z5390,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2913,Z5840,Z2913,Z2913⟩⟩,⟨⟨(R u65 Z415 65),(R Z4314 u93 93),Z7489,(R u65 Z415 65)⟩,⟨Z1222,(R Z4874 u76 76),Z1222,Z1222⟩,⟨Z2194,(R Z5493 u127 127),Z2194,Z2194⟩,⟨Z3327,(R Z6789 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u46 Z656 46),Z4448,(R (R Z7759 u28 28) u108 108),(R u46 Z656 46)⟩,⟨(R u126 Z1544 126),(R Z4991 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2427,Z5595,Z2427,Z2427⟩,⟨Z3547,(R Z6907 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,Z7084,(R u1 Z37 1)⟩,⟨Z882,Z4654,Z882,Z882⟩,⟨Z1817,(R Z5291 u127 127),Z1817,Z1817⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z5735 u102 102),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4119 u127 127),Z7302,(R u7 Z308 7)⟩,⟨Z1107,(R Z4797 u76 76),Z1107,Z1107⟩,⟨(R u71 Z2016 71),(R Z5416 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2961 121),(R Z5867 u127 127),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u106 Z484 106),Z4351,(R Z7568 u28 28),(R u106 Z484 106)⟩,⟨(R Z1282 u93 93),(R Z4896 u76 76),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2236 u108 108),(R Z5515 u93 93),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3384,(R Z6819 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z701 u110 110),Z4480,Z7834,(R Z701 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5021,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2459,(R Z5624 u127 127),Z2459,Z2459⟩,⟨Z3606,Z6939,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3990 u76 76),Z7158,(R u65 Z70 65)⟩,⟨Z917,Z4687,Z917,Z917⟩,⟨Z1833,Z5324,Z1833,Z1833⟩,⟨(R u126 (R u117 Z2800 117) 126),Z5793,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4232,(R Z7357 u28 28),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),(R (R Z4821 u76 76) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2061,Z5437,Z2061,Z2061⟩,⟨(R u121 Z3058 121),Z6733,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4379 u93 93) u102 102),Z7636,(R Z543 u76 76)⟩,⟨(R Z1340 u122 122),Z4947,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2264 u42 42),(R (R Z5539 u93 93) u102 102),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3433,(R Z6859 u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z736 71),(R Z4520 u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),Z5042,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5645,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3645,(R Z6972 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3729,Z7028,(R u1 Z7 1)⟩,⟨Z799,Z4592,Z799,Z799⟩,⟨(R u106 Z1752 106),Z5217,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u52 Z2617 52),(R Z5686 u127 127),(R u52 Z2617 52),(R u52 Z2617 52)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4030 u76 76),(R Z7211 u108 108),(R u84 Z186 84)⟩,⟨(R u84 Z1010 84),(R Z4735 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1897 u53 53),Z5360,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2858,Z5820,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z364 71),Z4286,(R Z7446 u28 28),(R u71 Z364 71)⟩,⟨Z1197,(R (R Z4851 u76 76) u102 102),Z1197,Z1197⟩,⟨(R u121 Z2121 121),Z5476,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3303 126),Z6766,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z623,Z4422,Z7726,Z623⟩,⟨(R u84 Z1425 84),(R Z4977 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5575 u93 93),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3503,Z6893,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3823,(R Z7058 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z4628,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1794,Z5256,Z1794,Z1794⟩,⟨(R Z2664 u116 116),(R Z5719 u102 102),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z270,Z4074,Z7275,Z270⟩,⟨(R Z1070 u93 93),(R Z4778 u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1986 7),Z5397,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2925 u116 116),Z5845,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4320,Z7505,(R u65 Z424 65)⟩,⟨(R u84 Z1227 84),(R Z4880 u76 76),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2207,(R Z5498 u127 127),Z2207,Z2207⟩,⟨Z3352,Z6795,Z3352,Z3352⟩⟩,⟨⟨(R u46 Z670 46),Z4458,(R (R Z7765 u28 28) u108 108),(R u46 Z670 46)⟩,⟨(R u31 Z1554 31),Z4997,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2432,(R Z5600 u102 102),Z2432,Z2432⟩,⟨Z3563,Z6919,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,Z7107,(R u1 Z41 1)⟩,⟨(R u84 Z892 84),Z4664,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u52 Z1821 52),Z5301,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u117 Z2748 117),(R Z5740 u102 102),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z315 7),Z4196,Z7320,(R u7 Z315 7)⟩,⟨Z1114,(R Z4801 u76 76),Z1114,Z1114⟩,⟨(R u71 Z2022 71),(R Z5422 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3018,Z6714,Z3018,Z3018⟩⟩,⟨⟨Z493,Z4360,(R Z7590 u28 28),Z493⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z4903 u76 76) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2240 u108 108),(R (R Z5521 u93 93) u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3390,Z6826,Z3390,Z3390⟩⟩,⟨⟨Z705,Z4486,Z705,Z705⟩,⟨Z1649,Z5027,Z1649,Z1649⟩,⟨Z2488,Z5629,Z2488,Z2488⟩,⟨Z3613,Z6945,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3996 u76 76) u93 93),Z7174,(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R Z4692 u127 127),Z943,Z943⟩,⟨(R u52 Z1837 52),(R Z5333 u93 93),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u126 Z2813 126),Z5797,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4247,Z7383,(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),(R Z4826 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2075,(R Z5443 u102 102),Z2075,Z2075⟩,⟨Z3071,Z6743,Z3071,Z3071⟩⟩,⟨⟨Z548,(R Z4388 u93 93),(R Z7645 u28 28),Z548⟩,⟨(R Z1365 u28 28),Z4954,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,(R Z5553 u93 93),Z2295,Z2295⟩,⟨Z3443,(R Z6865 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z749 71),(R Z4528 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),Z5048,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),(R Z5652 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3661,Z6979,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3753,Z7035,(R u1 Z13 1)⟩,⟨(R Z806 u76 76),Z4600,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1761 u102 102),(R (R Z5224 u93 93) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2632,Z5691,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4040 u76 76),Z7224,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4742 u76 76),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1919 u102 102),(R Z5366 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2878,Z5825,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z368 71),Z4295,(R Z7450 u28 28),(R u71 Z368 71)⟩,⟨(R Z1208 u20 20),(R (R Z4856 u76 76) u102 102),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u121 Z2128 121),Z5483,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3315 u127 127),Z6773,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z638,(R Z4428 u102 102),(R (R Z7744 u28 28) u108 108),Z638⟩,⟨(R u84 Z1435 84),Z4982,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2404,(R (R Z5580 u93 93) u127 127),Z2404,Z2404⟩,⟨Z3519,(R Z6897 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,Z7065,(R u65 Z29 65)⟩,⟨(R u65 Z851 65),Z4640,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1802,(R Z5262 u102 102),Z1802,Z1802⟩,⟨(R u52 Z2669 52),(R (R Z5724 u102 102) u127 127),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z294,Z4094,(R Z7287 u108 108),Z294⟩,⟨Z1082,(R Z4784 u76 76),Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z5403,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2929 u116 116),(R Z5852 u127 127),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4334,(R Z7512 u28 28),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R Z4886 u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2214,Z5506,Z2214,Z2214⟩,⟨Z3359,Z6806,Z3359,Z3359⟩⟩,⟨⟨Z683,Z4463,(R Z7812 u108 108),Z683⟩,⟨(R u31 Z1564 31),(R Z5003 u102 102),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R Z2448 u127 127),(R Z5605 u102 102),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3570,Z6925,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3895 u76 76),(R Z7118 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z901 84),(R Z4670 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1825,(R Z5311 u127 127),Z1825,Z1825⟩,⟨(R u117 Z2758 117),(R Z5745 u102 102),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4209 u102 102),(R Z7333 u28 28),(R u71 Z319 71)⟩,⟨Z1121,(R Z4811 u76 76),Z1121,Z1121⟩,⟨Z2041,(R Z5426 u93 93),Z2041,Z2041⟩,⟨(R u57 Z3022 57),Z6719,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z515,(R Z4366 u127 127),(R Z7594 u28 28),Z515⟩,⟨Z1322,Z4925,Z1322,Z1322⟩,⟨Z2249,(R Z5527 u93 93),Z2249,Z2249⟩,⟨Z3417,(R Z6840 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z714 7),Z4494,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1654 u95 95),Z5033,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R (R Z2501 u108 108) u110 110),Z5635,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3620,Z6953,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4002 u76 76),Z7185,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z950 84),(R Z4706 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1851,(R Z5341 u102 102),Z1851,Z1851⟩,⟨Z2832,Z5802,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z336 7),Z4255,Z7391,(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),(R Z4833 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2079 u102 102),Z5449,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R (R Z3119 u116 116) u122 122),Z6749,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z555,(R Z4399 u93 93),(R Z7649 u28 28),Z555⟩,⟨Z1376,Z4960,Z1376,Z1376⟩,⟨Z2334,(R Z5559 u93 93),Z2334,Z2334⟩,⟨Z3449,Z6871,Z3449,Z3449⟩⟩,⟨⟨Z771,(R Z4534 u102 102),Z771,Z771⟩,⟨(R u65 Z1703 65),(R Z5055 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,(R Z5660 u102 102),Z2560,Z2560⟩,⟨Z3668,Z6985,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,(R Z7043 u28 28),(R u1 Z17 1)⟩,⟨(R Z810 u76 76),Z4611,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1773,Z5238,Z1773,Z1773⟩,⟨Z2656,Z5696,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4048 u76 76) u127 127),Z7241,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,(R Z4746 u76 76),Z1023,Z1023⟩,⟨Z1931,(R Z5371 u102 102),Z1931,Z1931⟩,⟨(R u52 Z2897 52),Z5835,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z387,Z4306,(R Z7479 u108 108),Z387⟩,⟨(R u84 Z1215 84),(R Z4869 u76 76),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5488,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3321,Z6782,Z3321,Z3321⟩⟩,⟨⟨(R Z651 u93 93),Z4440,(R (R Z7750 u28 28) u108 108),(R Z651 u93 93)⟩,⟨(R (R Z1472 u30 30) u61 61),Z4986,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2413,(R Z5587 u102 102),Z2413,Z2413⟩,⟨Z3530,Z6902,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,Z7075,(R u65 Z33 65)⟩,⟨Z859,(R Z4647 u127 127),Z859,Z859⟩,⟨Z1813,(R (R Z5267 u102 102) u127 127),Z1813,Z1813⟩,⟨(R u52 Z2677 52),(R Z5730 u102 102),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R Z298 u102 102),Z4112,Z7296,(R Z298 u102 102)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4788 u76 76) u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),Z5409,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5860,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z462 u42 42),Z4346,(R Z7526 u28 28),(R Z462 u42 42)⟩,⟨(R u121 Z1270 121),(R Z4891 u76 76),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2232,(R (R Z5510 u93 93) u102 102),Z2232,Z2232⟩,⟨Z3376,(R Z6814 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z690,(R Z4468 u127 127),(R Z7823 u108 108),Z690⟩,⟨(R u31 Z1578 31),(R Z5007 u102 102),(R u31 Z1578 31),(R u31 Z1578 31)⟩,⟨(R Z2452 u127 127),Z5619,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3589,Z6929,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3983 u76 76),(R Z7134 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z905 84),Z4676,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1829,Z5315,Z1829,Z1829⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z5752 u102 102) u127 127),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4218,Z7346,(R u71 Z324 71)⟩,⟨Z1126,(R (R (R Z4815 u76 76) u93 93) u102 102),Z1126,Z1126⟩,⟨Z2052,(R Z5432 u102 102),Z2052,Z2052⟩,⟨(R u57 Z3034 57),(R Z6727 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z535,(R Z4371 u93 93),(R Z7627 u108 108),Z535⟩,⟨(R Z1336 u122 122),(R Z4941 u102 102),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2259,(R (R Z5534 u93 93) u102 102),Z2259,Z2259⟩,⟨Z3425,(R (R Z6844 u28 28) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4506,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1658,Z5037,Z1658,Z1658⟩,⟨(R (R Z2506 u108 108) u110 110),Z5640,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3637,Z6964,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z156,(R Z4014 u76 76),Z7191,Z156⟩,⟨(R u84 Z997 84),Z4724,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5347,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2848 u53 53),Z5808,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u7 Z340 7),Z4262,(R Z7419 u108 108),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R Z4840 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,(R Z5456 u102 102),Z2083,Z2083⟩,⟨(R u126 Z3201 126),Z6753,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z564,(R Z4411 u93 93),(R Z7690 u28 28),Z564⟩,⟨(R Z1389 u95 95),(R Z4965 u127 127),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5565 u93 93) u127 127),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3472,Z6884,Z3472,Z3472⟩⟩,⟨⟨Z780,(R Z4544 u102 102),Z780,Z780⟩,⟨Z1724,Z5206,Z1724,Z1724⟩,⟨Z2596,Z5673,Z2596,Z2596⟩,⟨Z3691,(R Z6994 u28 28),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,(R Z7018 u108 108),(R u1 Z4 1)⟩,⟨Z788,(R (R Z4551 u102 102) u127 127),Z788,Z788⟩,⟨(R u106 Z1740 106),(R Z5211 u102 102),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2611 u122 122),(R Z5679 u127 127),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4026 u76 76),Z7201,(R Z166 u20 20)⟩,⟨(R u84 Z1004 84),(R Z4731 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1876,Z5356,Z1876,Z1876⟩,⟨(R u117 Z2854 117),(R Z5816 u127 127),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z361 71),Z4278,Z7439,(R u71 Z361 71)⟩,⟨Z1182,(R Z4847 u76 76),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5462 u102 102),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6761,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z609,(R (R Z4418 u93 93) u127 127),(R Z7719 u108 108),Z609⟩,⟨Z1421,(R Z4972 u93 93),Z1421,Z1421⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z5571 u93 93) u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3498,Z6889,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3799,Z7054,(R u65 Z22 65)⟩,⟨(R u1 Z825 1),(R Z4620 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1791,(R Z5247 u102 102),Z1791,Z1791⟩,⟨(R Z2661 u116 116),Z5705,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z267,(R Z4067 u93 93),(R Z7254 u28 28),Z267⟩,⟨(R u117 Z1053 117),(R (R Z4770 u76 76) u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1977,Z5391,Z1977,Z1977⟩,⟨Z2914,Z5841,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z418 65),(R Z4315 u93 93),(R Z7491 u28 28),(R u65 Z418 65)⟩,⟨Z1223,(R (R Z4875 u76 76) u127 127),Z1223,Z1223⟩,⟨Z2196,Z5494,Z2196,Z2196⟩,⟨Z3337,Z6790,Z3337,Z3337⟩⟩,⟨⟨Z657,Z4450,(R Z7760 u28 28),Z657⟩,⟨(R u126 Z1545 126),Z4994,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2428,Z5596,Z2428,Z2428⟩,⟨Z3548,(R Z6913 u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,Z7095,(R u1 Z38 1)⟩,⟨Z884,Z4655,Z884,Z884⟩,⟨Z1818,Z5295,Z1818,Z1818⟩,⟨(R u52 (R Z2691 u20 20) 52),(R Z5736 u102 102),(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4120 u127 127),(R Z7303 u108 108),(R u7 Z309 7)⟩,⟨Z1108,(R (R Z4798 u76 76) u127 127),Z1108,Z1108⟩,⟨(R u71 Z2018 71),(R Z5417 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),(R Z5868 u127 127),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u106 Z485 106),Z4352,(R Z7578 u28 28),(R u106 Z485 106)⟩,⟨Z1288,(R (R Z4897 u76 76) u127 127),Z1288,Z1288⟩,⟨(R Z2237 u108 108),(R Z5516 u93 93),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3385,Z6822,Z3385,Z3385⟩⟩,⟨⟨(R Z702 u110 110),Z4482,(R Z7843 u108 108),(R Z702 u110 110)⟩,⟨Z1643,Z5022,Z1643,Z1643⟩,⟨Z2461,Z5625,Z2461,Z2461⟩,⟨Z3609,Z6940,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3992 u76 76),(R Z7159 u108 108),(R u65 Z71 65)⟩,⟨(R Z938 u20 20),Z4688,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u52 Z1834 52),(R Z5326 u127 127),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z5794,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4234,(R (R Z7358 u28 28) u108 108),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),(R (R Z4823 u76 76) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2064,Z5438,Z2064,Z2064⟩,⟨(R u121 Z3059 121),(R Z6738 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4380 u93 93) u102 102),Z7637,(R Z544 u76 76)⟩,⟨Z1341,Z4949,Z1341,Z1341⟩,⟨(R Z2265 u42 42),(R (R Z5540 u93 93) u102 102),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3437,Z6860,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z740 71),(R Z4523 u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),Z5044,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),(R Z5646 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3647,Z6975,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3732,Z7030,(R u1 Z9 1)⟩,⟨Z800,Z4594,Z800,Z800⟩,⟨(R u106 Z1753 106),(R Z5221 u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u52 Z2619 52),Z5687,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4037 u76 76),(R Z7217 u28 28),(R Z189 u76 76)⟩,⟨(R u84 Z1013 84),(R (R Z4737 u76 76) u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u117 Z1909 117),Z5361,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2863 117),Z5821,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z365 71),Z4288,(R Z7447 u28 28),(R u71 Z365 71)⟩,⟨(R Z1203 u20 20),(R (R Z4852 u76 76) u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2123 121),(R Z5480 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3304 126),Z6768,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z625,Z4424,(R Z7729 u108 108),Z625⟩,⟨Z1427,(R (R Z4978 u93 93) u127 127),Z1427,Z1427⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5576 u93 93) u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3505,Z6894,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3824,Z7061,(R u65 Z26 65)⟩,⟨(R u65 Z845 65),Z4631,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1796,(R Z5259 u102 102),Z1796,Z1796⟩,⟨Z2665,(R Z5720 u102 102),Z2665,Z2665⟩⟩,⟨⟨Z271,(R Z4080 u102 102),Z7277,Z271⟩,⟨Z1076,(R Z4781 u76 76),Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z5400,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2926 u116 116),(R Z5846 u127 127),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4322,Z7506,(R u65 Z427 65)⟩,⟨Z1228,(R (R Z4882 u76 76) u127 127),Z1228,Z1228⟩,⟨Z2210,Z5500,Z2210,Z2210⟩,⟨Z3353,Z6799,Z3353,Z3353⟩⟩,⟨⟨Z679,Z4459,Z7798,Z679⟩,⟨(R u31 Z1557 31),Z4999,(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨Z2434,(R Z5601 u102 102),Z2434,Z2434⟩,⟨Z3564,Z6920,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,Z7111,(R u1 Z42 1)⟩,⟨(R u84 Z894 84),Z4666,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1822,Z5305,Z1822,Z1822⟩,⟨(R u117 Z2749 117),(R Z5741 u102 102),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4199 u93 93),(R Z7322 u28 28),(R u7 Z316 7)⟩,⟨Z1115,(R Z4806 u76 76),Z1115,Z1115⟩,⟨(R u71 Z2023 71),(R Z5423 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3019 57),Z6715,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z499,Z4362,(R Z7591 u28 28),Z499⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z4922,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2241,(R Z5523 u93 93),Z2241,Z2241⟩,⟨Z3412,Z6832,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z707 7),Z4490,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1650,Z5029,Z1650,Z1650⟩,⟨Z2489,Z5630,Z2489,Z2489⟩,⟨Z3615,Z6947,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3997 u76 76),Z7176,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z945 84),Z4698,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u52 Z1838 52),(R Z5337 u93 93),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u126 Z2816 126),Z5799,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4248,(R Z7384 u108 108),(R u71 Z333 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z4829 u76 76),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2076,Z5445,Z2076,Z2076⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6744 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z550,(R Z4392 u93 93),(R Z7646 u28 28),Z550⟩,⟨Z1369,(R Z4955 u102 102),Z1369,Z1369⟩,⟨(R u46 Z2304 46),(R Z5554 u93 93),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3445,Z6866,Z3445,Z3445⟩⟩,⟨⟨(R Z754 u95 95),(R Z4530 u102 102),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u65 Z1698 65),Z5049,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),(R Z5655 u102 102),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,Z6981,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3754,Z7037,(R u1 Z14 1)⟩,⟨(R Z807 u76 76),Z4602,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1765,(R (R Z5234 u93 93) u127 127),Z1765,Z1765⟩,⟨Z2651,(R Z5692 u127 127),Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4042 u76 76),Z7227,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4743 u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1925,(R Z5367 u102 102),Z1925,Z1925⟩,⟨(R u52 Z2884 52),Z5826,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u71 Z369 71),Z4302,(R Z7452 u28 28),(R u71 Z369 71)⟩,⟨(R u84 Z1209 84),(R (R Z4857 u76 76) u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u106 Z2171 106),Z5485,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3317,(R Z6775 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z646 u93 93),Z4434,(R Z7745 u28 28),(R Z646 u93 93)⟩,⟨(R u84 Z1438 84),Z4983,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2407,(R Z5584 u93 93),Z2407,Z2407⟩,⟨Z3521,Z6898,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,Z7068,(R u65 Z30 65)⟩,⟨(R u65 Z853 65),Z4642,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1803,(R Z5263 u102 102),Z1803,Z1803⟩,⟨(R u52 Z2671 52),(R Z5725 u102 102),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R Z295 u102 102),Z4100,(R Z7289 u108 108),(R Z295 u102 102)⟩,⟨Z1088,(R (R Z4785 u76 76) u93 93),Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z5405,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2930 u116 116),Z5854,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z436,Z4340,Z7515,Z436⟩,⟨(R u57 Z1242 57),(R Z4887 u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2226,(R Z5507 u127 127),Z2226,Z2226⟩,⟨Z3372,Z6807,Z3372,Z3372⟩⟩,⟨⟨Z684,Z4464,Z7818,Z684⟩,⟨(R u31 Z1566 31),(R Z5004 u102 102),(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨Z2449,(R Z5606 u102 102),Z2449,Z2449⟩,⟨Z3572,Z6926,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3947,(R Z7131 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z902 84),(R Z4671 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u52 Z1826 52),(R Z5312 u127 127),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u117 Z2761 117),(R (R Z5746 u102 102) u127 127),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4210 u102 102),Z7338,(R u71 Z320 71)⟩,⟨Z1123,(R (R Z4812 u76 76) u127 127),Z1123,Z1123⟩,⟨Z2042,(R Z5428 u93 93),Z2042,Z2042⟩,⟨(R u57 Z3029 57),Z6720,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z518,(R Z4367 u127 127),(R Z7596 u28 28),Z518⟩,⟨Z1326,Z4935,Z1326,Z1326⟩,⟨Z2250,(R Z5529 u93 93),Z2250,Z2250⟩,⟨Z3420,(R Z6841 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u7 Z716 7),Z4496,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1655 u95 95),Z5034,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R (R Z2502 u108 108) u110 110),Z5636,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3632,(R Z6955 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4004 u76 76),Z7188,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z952 84),(R Z4707 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1857,Z5343,Z1857,Z1857⟩,⟨Z2834,Z5804,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z337 7),Z4256,(R Z7392 u108 108),(R u7 Z337 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z4835 u76 76),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R Z2080 u102 102),Z5451,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6750,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z557,(R Z4400 u93 93),(R Z7669 u108 108),Z557⟩,⟨Z1377,Z4961,Z1377,Z1377⟩,⟨Z2336,(R Z5560 u93 93),Z2336,Z2336⟩,⟨Z3469,(R Z6874 u108 108),Z3469,Z3469⟩⟩,⟨⟨Z774,(R Z4535 u102 102),Z774,Z774⟩,⟨(R u65 Z1704 65),(R Z5056 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2564 52),(R Z5661 u102 102),(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3670,Z6987,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,Z7046,(R u1 Z18 1)⟩,⟨Z811,Z4614,Z811,Z811⟩,⟨Z1787,Z5239,Z1787,Z1787⟩,⟨Z2657,(R Z5697 u127 127),Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4056,(R Z7244 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1024,(R Z4748 u76 76),Z1024,Z1024⟩,⟨(R u46 Z1933 46),Z5384,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2907,(R Z5836 u127 127),Z2907,Z2907⟩⟩,⟨⟨(R u1 Z389 1),Z4307,Z7482,(R u1 Z389 1)⟩,⟨(R u84 Z1219 84),(R Z4870 u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z5489,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3322,(R Z6783 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z652,Z4442,(R Z7751 u28 28),Z652⟩,⟨(R u126 Z1539 126),Z4988,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2423,Z5591,Z2423,Z2423⟩,⟨Z3531,Z6903,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,Z7077,(R u65 Z34 65)⟩,⟨Z864,(R Z4648 u127 127),Z864,Z864⟩,⟨Z1814,Z5278,Z1814,Z1814⟩,⟨(R u52 Z2678 52),(R (R Z5731 u102 102) u127 127),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u7 Z304 7),Z4114,(R Z7297 u28 28),(R u7 Z304 7)⟩,⟨Z1103,(R Z4792 u76 76),Z1103,Z1103⟩,⟨(R u71 Z2010 71),Z5410,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2955 121),(R Z5861 u127 127),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z472,Z4347,(R (R Z7527 u28 28) u108 108),Z472⟩,⟨(R u121 Z1271 121),(R Z4892 u76 76),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2233,(R Z5512 u93 93),Z2233,Z2233⟩,⟨Z3378,Z6815,Z3378,Z3378⟩⟩,⟨⟨Z692,(R Z4470 u102 102),(R Z7827 u108 108),Z692⟩,⟨(R u31 Z1579 31),(R Z5009 u102 102),(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨(R Z2453 u127 127),Z5620,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3591,Z6931,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3984 u76 76),Z7152,(R u65 Z67 65)⟩,⟨(R u84 Z906 84),Z4682,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u52 Z1830 52),(R Z5316 u102 102),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R u117 Z2769 117) u125 125),Z5789,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4220,Z7348,(R u71 Z325 71)⟩,⟨Z1127,(R (R Z4817 u76 76) u93 93),Z1127,Z1127⟩,⟨Z2053,Z5434,Z2053,Z2053⟩,⟨(R u121 Z3046 121),Z6728,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z538,(R Z4372 u93 93),(R Z7629 u108 108),Z538⟩,⟨(R Z1337 u122 122),Z4944,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2260,(R (R Z5535 u93 93) u102 102),Z2260,Z2260⟩,⟨Z3427,(R Z6845 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z723 7),Z4508,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,Z5039,Z1659,Z1659⟩,⟨Z2507,Z5641,Z2507,Z2507⟩,⟨Z3641,Z6965,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4018 u76 76),(R Z7192 u28 28),(R Z162 u20 20)⟩,⟨(R u84 Z998 84),(R Z4726 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5349,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2849 u53 53),Z5809,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u7 Z341 7),Z4263,Z7420,(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R Z4842 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R Z5457 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3203 126),(R Z6754 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4412 u93 93),(R Z7691 u28 28),(R Z569 u28 28)⟩,⟨(R Z1390 u95 95),(R Z4966 u93 93),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5566 u93 93),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3473,Z6885,Z3473,Z3473⟩⟩,⟨⟨Z782,(R Z4546 u102 102),Z782,Z782⟩,⟨(R Z1734 u42 42),(R Z5207 u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2605,Z5674,Z2605,Z2605⟩,⟨Z3692,(R Z6995 u28 28),Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3725,Z7021,(R u1 Z5 1)⟩,⟨Z794,(R (R Z4552 u102 102) u127 127),Z794,Z794⟩,⟨Z1741,Z5214,Z1741,Z1741⟩,⟨(R (R Z2612 u116 116) u122 122),Z5680,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4027 u76 76),Z7203,(R u84 Z179 84)⟩,⟨(R u84 Z1007 84),(R Z4732 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1893,Z5357,Z1893,Z1893⟩,⟨(R u117 Z2855 117),Z5817,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z362 71),Z4282,(R Z7440 u108 108),(R u71 Z362 71)⟩,⟨Z1184,(R (R Z4848 u76 76) u127 127),Z1184,Z1184⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5463 u102 102) u127 127),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3301 126),Z6763,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z620,(R (R Z4419 u93 93) u127 127),(R Z7723 u108 108),Z620⟩,⟨(R u84 Z1422 84),(R Z4973 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5572 u93 93),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3500,Z6890,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3800,Z7056,(R u65 Z23 65)⟩,⟨(R u1 Z827 1),Z4623,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1792,Z5251,Z1792,Z1792⟩,⟨(R Z2662 u116 116),(R Z5706 u127 127),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z268,(R Z4068 u93 93),(R Z7268 u108 108),Z268⟩,⟨(R u117 Z1056 117),(R (R Z4773 u76 76) u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1981 7),Z5394,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2920,(R Z5842 u127 127),Z2920,Z2920⟩⟩,⟨⟨(R u65 Z421 65),(R Z4316 u93 93),Z7501,(R u65 Z421 65)⟩,⟨(R u84 Z1225 84),(R Z4876 u76 76),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2198,Z5496,Z2198,Z2198⟩,⟨Z3341,Z6792,Z3341,Z3341⟩⟩,⟨⟨Z663,Z4451,(R Z7762 u28 28),Z663⟩,⟨(R u126 Z1546 126),Z4995,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2429,(R Z5597 u127 127),Z2429,Z2429⟩,⟨Z3550,Z6917,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R Z7097 u28 28),(R u1 Z39 1)⟩,⟨(R Z887 u20 20),Z4656,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1819,Z5296,Z1819,Z1819⟩,⟨(R u52 (R Z2692 u20 20) 52),(R (R Z5737 u102 102) u127 127),(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R u7 Z310 7),Z4192,Z7308,(R u7 Z310 7)⟩,⟨Z1112,(R (R Z4799 u76 76) u93 93),Z1112,Z1112⟩,⟨(R u71 Z2019 71),(R Z5419 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),(R Z5872 u127 127),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u106 Z486 106),Z4358,(R Z7584 u108 108),(R u106 Z486 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4901 u76 76),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2238 u108 108),(R Z5518 u93 93),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3386,Z6824,Z3386,Z3386⟩⟩,⟨⟨(R Z703 u110 110),Z4484,(R Z7845 u108 108),(R Z703 u110 110)⟩,⟨Z1644,Z5023,Z1644,Z1644⟩,⟨Z2463,Z5626,Z2463,Z2463⟩,⟨Z3610,(R Z6942 u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3994 u76 76) u93 93),(R Z7167 u108 108),Z88⟩,⟨(R Z940 u20 20),(R Z4690 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u52 Z1835 52),(R Z5327 u93 93),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z5795 u127 127),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4244,(R Z7359 u28 28),(R u71 Z330 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R Z4824 u76 76) u93 93),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2073,Z5440,Z2073,Z2073⟩,⟨(R u121 Z3060 121),Z6741,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z545,(R Z4386 u93 93),(R Z7639 u108 108),Z545⟩,⟨(R u31 Z1352 31),(R Z4952 u93 93),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R Z2266 u42 42),(R (R (R Z5541 u93 93) u102 102) u127 127),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3439,Z6863,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z742 71),(R Z4524 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),Z5045,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),Z5650,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3649,Z6976,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3750,(R Z7031 u108 108),(R u1 Z11 1)⟩,⟨Z804,Z4596,Z804,Z804⟩,⟨Z1754,(R Z5222 u93 93),Z1754,Z1754⟩,⟨(R u52 Z2620 52),Z5688,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z194,(R Z4038 u76 76),Z7220,Z194⟩,⟨(R u84 Z1017 84),(R Z4739 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u117 Z1911 117),(R Z5362 u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2864 117),(R Z5822 u127 127),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z366 71),Z4291,(R Z7448 u28 28),(R u71 Z366 71)⟩,⟨(R Z1205 u20 20),(R (R Z4853 u76 76) u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2125 121),Z5481,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3305 126),(R Z6769 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z629,(R Z4426 u102 102),(R Z7741 u28 28),Z629⟩,⟨(R u84 Z1429 84),Z4979,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2401,(R Z5578 u93 93),Z2401,Z2401⟩,⟨Z3506,Z6895,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3825,Z7062,(R u65 Z27 65)⟩,⟨(R u65 Z847 65),Z4632,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1797,(R Z5260 u102 102),Z1797,Z1797⟩,⟨(R u52 Z2667 52),(R Z5722 u102 102),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z287,Z4086,(R Z7283 u108 108),Z287⟩,⟨Z1077,(R Z4782 u76 76),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z5401,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2927 u116 116),Z5850,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4326 u102 102),(R Z7508 u108 108),(R u65 Z428 65)⟩,⟨Z1232,(R Z4883 u76 76),Z1232,Z1232⟩,⟨Z2212,Z5501,Z2212,Z2212⟩,⟨Z3355,(R Z6802 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z680,Z4460,(R Z7799 u108 108),Z680⟩,⟨(R u31 Z1558 31),Z5000,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2438,(R Z5602 u102 102),Z2438,Z2438⟩,⟨Z3566,Z6921,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,Z7113,(R u1 Z44 1)⟩,⟨Z897,Z4667,Z897,Z897⟩,⟨Z1823,(R Z5306 u127 127),Z1823,Z1823⟩,⟨(R u117 Z2755 117),(R (R Z5742 u102 102) u127 127),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4200 u93 93),Z7325,(R u7 Z317 7)⟩,⟨Z1118,(R Z4807 u76 76),Z1118,Z1118⟩,⟨Z2030,(R Z5424 u93 93),Z2030,Z2030⟩,⟨(R u57 Z3020 57),Z6716,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z503,Z4363,(R Z7592 u28 28),Z503⟩,⟨Z1317,(R Z4923 u93 93),Z1317,Z1317⟩,⟨Z2247,(R Z5525 u93 93),Z2247,Z2247⟩,⟨Z3413,Z6833,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z710 7),Z4491,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1652,Z5030,Z1652,Z1652⟩,⟨Z2490,Z5632,Z2490,Z2490⟩,⟨Z3616,(R Z6949 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3998 u76 76),Z7181,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z947 84),Z4702,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1845,(R (R Z5339 u93 93) u127 127),Z1845,Z1845⟩,⟨Z2825,Z5800,Z2825,Z2825⟩⟩,⟨⟨Z334,(R Z4251 u127 127),(R Z7388 u108 108),Z334⟩,⟨(R u7 Z1145 7),(R Z4831 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2077 u102 102),Z5447,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3104,Z6745,Z3104,Z3104⟩⟩,⟨⟨Z551,(R Z4396 u93 93),(R Z7647 u28 28),Z551⟩,⟨Z1370,Z4958,Z1370,Z1370⟩,⟨Z2310,(R Z5556 u93 93),Z2310,Z2310⟩,⟨Z3446,Z6868,Z3446,Z3446⟩⟩,⟨⟨Z758,(R Z4531 u102 102),Z758,Z758⟩,⟨(R u65 Z1700 65),(R Z5050 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5656 u102 102),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3665,(R Z6982 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,Z7038,(R u1 Z15 1)⟩,⟨Z808,Z4604,Z808,Z808⟩,⟨Z1770,Z5235,Z1770,Z1770⟩,⟨Z2652,Z5693,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4046 u76 76) u127 127),(R Z7234 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4744 u76 76),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1928,(R Z5368 u102 102),Z1928,Z1928⟩,⟨(R u52 Z2885 52),(R Z5827 u127 127),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u71 Z370 71),Z4303,(R Z7470 u108 108),(R u71 Z370 71)⟩,⟨Z1210,(R (R (R Z4858 u76 76) u102 102) u127 127),Z1210,Z1210⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z5486,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3318,Z6776,Z3318,Z3318⟩⟩,⟨⟨Z647,Z4435,(R Z7747 u28 28),Z647⟩,⟨(R Z1443 u76 76),Z4984,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2411,(R (R Z5585 u93 93) u127 127),Z2411,Z2411⟩,⟨Z3524,Z6900,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,Z7070,(R u65 Z31 65)⟩,⟨(R u65 Z854 65),Z4644,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,(R Z5265 u102 102),Z1805,Z1805⟩,⟨(R u52 Z2672 52),(R Z5726 u102 102),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R Z296 u102 102),Z4103,Z7293,(R Z296 u102 102)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4786 u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z5406,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),Z5855,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z440,Z4342,Z7516,Z440⟩,⟨(R u57 Z1248 57),(R (R Z4888 u76 76) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2228,(R Z5508 u127 127),Z2228,Z2228⟩,⟨Z3373,(R Z6808 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z686,(R Z4466 u127 127),(R Z7819 u108 108),Z686⟩,⟨(R u31 Z1568 31),(R Z5005 u102 102),(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨(R Z2450 u127 127),(R (R Z5607 u102 102) u127 127),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3574,Z6927,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3974 u76 76),(R Z7132 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z903 84),(R Z4672 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1827,(R Z5313 u93 93),Z1827,Z1827⟩,⟨(R u117 Z2764 117),(R Z5750 u102 102),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4211 u102 102),(R Z7339 u108 108),(R u71 Z321 71)⟩,⟨Z1124,(R (R Z4813 u76 76) u93 93),Z1124,Z1124⟩,⟨Z2044,(R Z5429 u93 93),Z2044,Z2044⟩,⟨(R u57 Z3030 57),Z6724,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z519,(R Z4368 u127 127),(R Z7614 u108 108),Z519⟩,⟨Z1328,Z4939,Z1328,Z1328⟩,⟨Z2251,(R Z5530 u93 93),Z2251,Z2251⟩,⟨Z3422,(R Z6842 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4502,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R Z1656 u95 95),(R Z5035 u127 127),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z5637 u127 127),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3633,Z6959,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4006 u76 76) u102 102),Z7189,(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,(R Z4708 u127 127),Z958,Z958⟩,⟨(R (R Z1865 u108 108) u116 116),Z5345,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2843,Z5805,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z338 7),(R Z4259 u93 93),Z7396,(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),(R Z4836 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2081,Z5452,Z2081,Z2081⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z6751,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z559,(R Z4403 u93 93),Z7673,Z559⟩,⟨Z1381,Z4963,Z1381,Z1381⟩,⟨Z2339,(R Z5563 u93 93),Z2339,Z2339⟩,⟨Z3470,(R Z6878 u108 108),Z3470,Z3470⟩⟩,⟨⟨Z777,(R Z4536 u102 102),Z777,Z777⟩,⟨Z1706,(R Z5197 u102 102),Z1706,Z1706⟩,⟨(R u52 Z2576 52),(R (R Z5662 u102 102) u127 127),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3689,(R Z6988 u108 108),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3783,Z7047,(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z4616,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z5242,Z1788,Z1788⟩,⟨Z2658,Z5699,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4060,(R Z7250 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,(R Z4749 u76 76),Z1044,Z1044⟩,⟨Z1937,Z5385,Z1937,Z1937⟩,⟨Z2908,(R Z5837 u127 127),Z2908,Z2908⟩⟩,⟨⟨(R u1 Z392 1),(R Z4310 u127 127),(R Z7483 u108 108),(R u1 Z392 1)⟩,⟨(R u84 Z1220 84),(R Z4871 u76 76),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2189,Z5491,Z2189,Z2189⟩,⟨Z3323,Z6786,Z3323,Z3323⟩⟩,⟨⟨Z653,Z4443,(R Z7753 u28 28),Z653⟩,⟨(R u126 Z1541 126),Z4989,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2425,Z5592,Z2425,Z2425⟩,⟨Z3545,Z6905,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3861,(R Z7078 u108 108),Z35⟩,⟨Z869,Z4650,Z869,Z869⟩,⟨Z1815,(R Z5284 u127 127),Z1815,Z1815⟩,⟨(R u52 Z2680 52),(R Z5732 u102 102),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z305 7),Z4115,Z7300,(R u7 Z305 7)⟩,⟨Z1104,(R Z4793 u76 76),Z1104,Z1104⟩,⟨(R u71 Z2012 71),(R Z5411 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2956 121),(R Z5862 u127 127),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u106 Z473 106),Z4348,(R Z7548 u108 108),(R u106 Z473 106)⟩,⟨(R u121 Z1276 121),(R (R Z4893 u76 76) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2234,(R Z5513 u93 93),Z2234,Z2234⟩,⟨Z3380,Z6817,Z3380,Z3380⟩⟩,⟨⟨Z695,(R Z4472 u102 102),(R Z7829 u108 108),Z695⟩,⟨Z1606,(R Z5010 u102 102),Z1606,Z1606⟩,⟨Z2454,Z5622,Z2454,Z2454⟩,⟨Z3593,Z6934,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3986 u76 76),(R Z7154 u108 108),(R u65 Z68 65)⟩,⟨Z909,Z4683,Z909,Z909⟩,⟨Z1831,Z5319,Z1831,Z1831⟩,⟨(R (R u117 Z2770 117) u125 125),Z5790,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4224,Z7350,(R u71 Z326 71)⟩,⟨Z1128,(R (R Z4819 u76 76) u93 93),Z1128,Z1128⟩,⟨Z2055,Z5435,Z2055,Z2055⟩,⟨(R u121 Z3047 121),Z6731,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4374 u93 93),Z7631,(R Z540 u76 76)⟩,⟨(R Z1338 u122 122),Z4945,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2261,(R (R Z5536 u93 93) u102 102),Z2261,Z2261⟩,⟨Z3428,Z6856,Z3428,Z3428⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z4510 u127 127),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u1 Z1663 1),Z5040,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),(R Z5642 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,Z6970,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z163,(R Z4020 u76 76),Z7195,Z163⟩,⟨(R u84 Z999 84),(R Z4727 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5350,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2850,(R Z5810 u127 127),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z342 7),Z4266,Z7429,(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R Z4843 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2097 57),(R Z5458 u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3208 126),Z6757,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4414 u93 93),(R Z7692 u28 28),(R Z571 u28 28)⟩,⟨Z1391,(R Z4967 u93 93),Z1391,Z1391⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5567 u93 93),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3475,Z6886,Z3475,Z3475⟩⟩,⟨⟨Z783,(R Z4547 u102 102),Z783,Z783⟩,⟨Z1735,(R Z5208 u93 93),Z1735,Z1735⟩,⟨(R (R Z2607 u116 116) u122 122),Z5675,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3694,(R Z6996 u28 28),Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3727,(R Z7023 u108 108),(R u1 Z6 1)⟩,⟨Z798,Z4590,Z798,Z798⟩,⟨(R u106 Z1746 106),Z5215,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2613,Z5681,Z2613,Z2613⟩⟩,⟨⟨(R u84 Z183 84),(R Z4028 u76 76),Z7204,(R u84 Z183 84)⟩,⟨(R u84 Z1008 84),(R Z4734 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1894 u53 53),Z5358,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2857,Z5818,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z363 71),Z4284,Z7443,(R u71 Z363 71)⟩,⟨Z1191,(R (R Z4850 u76 76) u102 102),Z1191,Z1191⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5475,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3302 126),Z6764,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z621,(R (R Z4420 u93 93) u127 127),Z7724,Z621⟩,⟨Z1424,(R Z4976 u93 93),Z1424,Z1424⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5574 u93 93),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3501,(R Z6891 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3818,Z7057,(R u65 Z24 65)⟩,⟨(R u65 Z840 65),Z4624,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1793,Z5252,Z1793,Z1793⟩,⟨(R Z2663 u116 116),(R Z5707 u127 127),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z269,Z4071,(R Z7274 u108 108),Z269⟩,⟨(R u117 Z1062 117),(R Z4777 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1984 7),(R Z5396 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2924,Z5844,Z2924,Z2924⟩⟩,⟨⟨(R u65 Z422 65),Z4319,(R Z7502 u28 28),(R u65 Z422 65)⟩,⟨(R u84 Z1226 84),(R Z4877 u76 76),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2204,Z5497,Z2204,Z2204⟩,⟨Z3351,Z6794,Z3351,Z3351⟩⟩,⟨⟨(R u46 Z667 46),Z4452,(R (R Z7763 u28 28) u108 108),(R u46 Z667 46)⟩,⟨(R Z1547 u93 93),Z4996,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2431,(R Z5599 u102 102),Z2431,Z2431⟩,⟨Z3551,Z6918,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,Z7104,(R u1 Z40 1)⟩,⟨(R u84 Z891 84),Z4662,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1820,(R Z5297 u127 127),Z1820,Z1820⟩,⟨(R u117 Z2746 117),(R Z5738 u102 102),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z314 7),Z4195,Z7309,(R u7 Z314 7)⟩,⟨Z1113,(R Z4800 u76 76),Z1113,Z1113⟩,⟨(R u71 Z2021 71),(R (R Z5420 u93 93) u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6713,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z487 u76 76),Z4359,(R Z7589 u28 28),(R Z487 u76 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z4902 u76 76) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2239 u108 108),(R Z5519 u93 93),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3388,(R Z6825 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R Z704 u110 110),Z4485,Z7847,(R Z704 u110 110)⟩,⟨Z1646,Z5026,Z1646,Z1646⟩,⟨Z2472,Z5627,Z2472,Z2472⟩,⟨Z3611,Z6943,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3995 u76 76) u93 93),Z7173,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z942 u20 20),(R Z4691 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1836,(R Z5328 u93 93),Z1836,Z1836⟩,⟨(R u126 Z2809 126),Z5796,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4246,(R Z7379 u108 108),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z4825 u76 76) u93 93) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2074,Z5441,Z2074,Z2074⟩,⟨(R Z3069 u127 127),Z6742,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z547,(R Z4387 u93 93),Z7642,Z547⟩,⟨(R u31 Z1358 31),Z4953,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R Z2268 u42 42),(R Z5552 u93 93),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3441,Z6864,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z746 71),(R Z4527 u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),(R Z5046 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5651 u127 127),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3651,(R Z6978 u108 108),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3752,(R Z7033 u108 108),(R u1 Z12 1)⟩,⟨(R Z805 u76 76),Z4598,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u106 Z1758 106),(R Z5223 u93 93),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u52 Z2623 52),Z5690,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4039 u76 76),(R Z7223 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z4740 u76 76) u102 102),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u117 Z1914 117),(R Z5365 u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2876 u127 127),Z5823,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4294,(R (R Z7449 u28 28) u108 108),(R u71 Z367 71)⟩,⟨(R Z1207 u20 20),(R (R Z4854 u76 76) u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2126 121),Z5482,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3306 126),Z6772,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z632,(R Z4427 u102 102),(R Z7743 u28 28),Z632⟩,⟨(R u84 Z1431 84),(R Z4980 u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2402,(R Z5579 u93 93),Z2402,Z2402⟩,⟨Z3517,Z6896,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R Z7064 u108 108),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),Z4639,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1799,(R Z5261 u102 102),Z1799,Z1799⟩,⟨(R u52 Z2668 52),(R Z5723 u102 102),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z290,Z4092,Z7284,Z290⟩,⟨Z1079,(R (R Z4783 u76 76) u127 127),Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R Z5402 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2928,(R Z5851 u127 127),Z2928,Z2928⟩⟩,⟨⟨(R u65 Z430 65),(R Z4328 u102 102),Z7511,(R u65 Z430 65)⟩,⟨Z1235,(R Z4884 u76 76),Z1235,Z1235⟩,⟨Z2213,(R Z5502 u127 127),Z2213,Z2213⟩,⟨Z3357,Z6803,Z3357,Z3357⟩⟩,⟨⟨Z681,Z4462,(R Z7808 u108 108),Z681⟩,⟨(R u31 Z1560 31),(R Z5001 u127 127),(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨Z2440,(R Z5603 u102 102),Z2440,Z2440⟩,⟨Z3568,(R Z6922 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R Z7114 u108 108),(R u1 Z45 1)⟩,⟨Z899,Z4668,Z899,Z899⟩,⟨(R u52 Z1824 52),Z5310,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u117 Z2757 117),(R Z5744 u102 102),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z318 71),Z4208,Z7332,(R u71 Z318 71)⟩,⟨Z1119,(R Z4808 u76 76),Z1119,Z1119⟩,⟨Z2038,(R Z5425 u93 93),Z2038,Z2038⟩,⟨(R u57 Z3021 57),Z6717,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z514,Z4364,(R (R Z7593 u28 28) u108 108),Z514⟩,⟨Z1320,Z4924,Z1320,Z1320⟩,⟨Z2248,(R Z5526 u93 93),Z2248,Z2248⟩,⟨Z3415,(R Z6835 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4492,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R Z1653 u95 95),Z5031,(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨Z2500,Z5633,Z2500,Z2500⟩,⟨Z3619,Z6952,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3999 u76 76),(R Z7184 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z948 84),Z4704,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1848,Z5340,Z1848,Z1848⟩,⟨Z2830,(R Z5801 u127 127),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z335 7),(R Z4252 u127 127),Z7389,(R u7 Z335 7)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z4832 u76 76),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R Z2078 u102 102),Z5448,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),Z6748,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z553,(R Z4398 u93 93),(R (R Z7648 u28 28) u108 108),Z553⟩,⟨Z1375,Z4959,Z1375,Z1375⟩,⟨Z2332,(R (R Z5558 u93 93) u127 127),Z2332,Z2332⟩,⟨Z3447,(R Z6870 u108 108),Z3447,Z3447⟩⟩,⟨⟨Z770,(R Z4532 u102 102),Z770,Z770⟩,⟨(R u65 Z1701 65),Z5054,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5658 u102 102),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3666,Z6984,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3757,Z7041,(R u1 Z16 1)⟩,⟨(R Z809 u76 76),Z4610,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1771,(R Z5236 u102 102),Z1771,Z1771⟩,⟨Z2655,Z5695,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4047 u76 76) u127 127),Z7235,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4745 u76 76),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u46 Z1929 46),(R Z5370 u102 102),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2888,(R Z5831 u127 127),Z2888,Z2888⟩⟩,⟨⟨Z386,Z4304,Z7471,Z386⟩,⟨(R u84 Z1213 84),(R Z4868 u76 76),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z5487 u127 127),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3319,Z6780,Z3319,Z3319⟩⟩,⟨⟨(R Z650 u93 93),Z4438,(R Z7749 u28 28),(R Z650 u93 93)⟩,⟨(R u31 Z1461 31),Z4985,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2412,(R (R Z5586 u93 93) u127 127),Z2412,Z2412⟩,⟨Z3528,Z6901,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R Z7072 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R Z4646 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1808,(R Z5266 u102 102),Z1808,Z1808⟩,⟨(R u52 Z2674 52),(R Z5729 u102 102),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R Z297 u102 102),Z4104,Z7295,(R Z297 u102 102)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4787 u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R Z5407 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),(R Z5856 u127 127),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z452,Z4344,(R Z7518 u108 108),Z452⟩,⟨(R u121 Z1265 121),(R Z4889 u76 76),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2230,(R Z5509 u93 93),Z2230,Z2230⟩,⟨Z3375,Z6811,Z3375,Z3375⟩⟩,⟨⟨Z689,(R Z4467 u127 127),Z7820,Z689⟩,⟨(R u31 Z1574 31),(R Z5006 u102 102),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R Z2451 u127 127),Z5618,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3575,(R Z6928 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3976 u76 76),(R (R Z7133 u28 28) u108 108),(R u65 Z65 65)⟩,⟨(R u84 Z904 84),Z4674,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u52 Z1828 52),Z5314,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z5751 u102 102) u127 127),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4212 u102 102),Z7340,(R u71 Z322 71)⟩,⟨Z1125,(R (R Z4814 u76 76) u93 93),Z1125,Z1125⟩,⟨Z2047,Z5431,Z2047,Z2047⟩,⟨(R u57 Z3033 57),Z6725,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z531,(R Z4370 u93 93),Z7615,Z531⟩,⟨Z1331,Z4940,Z1331,Z1331⟩,⟨Z2252,(R (R Z5531 u93 93) u127 127),Z2252,Z2252⟩,⟨Z3424,(R Z6843 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z720 7),Z4504,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1657 u95 95),Z5036,(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R Z2504 u110 110),Z5638,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3635,(R Z6961 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4008 u76 76) u102 102),Z7190,Z141⟩,⟨Z969,Z4722,Z969,Z969⟩,⟨(R Z1866 u108 108),Z5346,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2847 u53 53),(R Z5806 u127 127),(R Z2847 u53 53),(R Z2847 u53 53)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4260 u93 93),(R Z7413 u28 28),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),(R (R Z4837 u76 76) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2082 u102 102),(R Z5453 u127 127),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),Z6752,(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z561,(R Z4410 u93 93),Z7679,Z561⟩,⟨(R Z1388 u95 95),Z4964,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5564 u93 93),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3471,(R Z6880 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z779,(R Z4543 u102 102),Z779,Z779⟩,⟨Z1712,Z5201,Z1712,Z1712⟩,⟨(R (R Z2585 u54 54) u58 58),Z5672,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3690,Z6989,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R Z7049 u108 108),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R Z4618 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1789,Z5245,Z1789,Z1789⟩,⟨Z2659,Z5700,Z2659,Z2659⟩⟩,⟨⟨Z247,Z4062,(R Z7252 u28 28),Z247⟩,⟨(R Z1046 u53 53),(R (R Z4750 u76 76) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u46 Z1939 46),Z5387,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2912,Z5838,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z398 1),(R Z4311 u127 127),(R Z7485 u108 108),(R u1 Z398 1)⟩,⟨(R u84 Z1221 84),(R Z4873 u76 76),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2191,Z5492,Z2191,Z2191⟩,⟨Z3326,Z6788,Z3326,Z3326⟩⟩,⟨⟨Z654,Z4446,(R (R Z7755 u28 28) u108 108),Z654⟩,⟨(R u126 Z1542 126),(R Z4990 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2426,Z5593,Z2426,Z2426⟩,⟨Z3546,Z6906,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,Z7083,(R u1 Z36 1)⟩,⟨Z873,Z4651,Z873,Z873⟩,⟨Z1816,Z5286,Z1816,Z1816⟩,⟨(R u52 Z2683 52),(R Z5733 u102 102),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u7 Z306 7),Z4116,Z7301,(R u7 Z306 7)⟩,⟨Z1105,(R Z4796 u76 76),Z1105,Z1105⟩,⟨(R u71 Z2013 71),Z5415,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2957 121),Z5866,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4350,Z7567,(R u106 Z476 106)⟩,⟨(R u121 Z1277 121),(R Z4895 u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2235,(R Z5514 u93 93),Z2235,Z2235⟩,⟨Z3382,Z6818,Z3382,Z3382⟩⟩,⟨⟨(R Z700 u110 110),Z4478,Z7831,(R Z700 u110 110)⟩,⟨(R u31 Z1614 31),(R (R Z5011 u102 102) u127 127),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u46 Z2458 46),Z5623,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3594,(R Z6936 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3988 u76 76),Z7155,(R u65 Z69 65)⟩,⟨Z915,Z4686,Z915,Z915⟩,⟨(R u52 Z1832 52),Z5320,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R (R u117 Z2771 117) u125 125),Z5791,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z4228,(R Z7356 u28 28),(R u71 Z327 71)⟩,⟨Z1129,(R (R Z4820 u76 76) u93 93),Z1129,Z1129⟩,⟨Z2056,Z5436,Z2056,Z2056⟩,⟨(R u121 Z3048 121),Z6732,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4375 u93 93),(R Z7633 u28 28),(R Z541 u76 76)⟩,⟨(R Z1339 u122 122),Z4946,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2262,(R (R Z5537 u93 93) u102 102),Z2262,Z2262⟩,⟨Z3430,Z6858,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z733 71),(R Z4518 u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R Z5041 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z5644,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,Z6971,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4022 u76 76),(R Z7198 u108 108),(R Z164 u20 20)⟩,⟨(R u84 Z1001 84),(R Z4728 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1871,(R Z5351 u127 127),Z1871,Z1871⟩,⟨(R Z2851 u53 53),Z5814,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z343 7),Z4267,(R Z7430 u108 108),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),(R Z4844 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2099 57),(R Z5459 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z6758,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4415 u93 93),(R (R Z7693 u28 28) u108 108),(R Z572 u28 28)⟩,⟨(R Z1392 u95 95),(R (R Z4968 u93 93) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2347 u125 125),(R Z5569 u93 93),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3489,Z6887,Z3489,Z3489⟩⟩,⟨⟨Z784,(R Z4548 u102 102),Z784,Z784⟩,⟨(R Z1736 u42 42),Z5209,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2608 u116 116) u122 122),Z5677,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3696,(R (R Z6997 u28 28) u108 108),Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40599 ok40599)
